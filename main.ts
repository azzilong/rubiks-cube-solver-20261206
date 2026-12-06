// Rubik's Cube solver: Kociemba two-phase search with a G1 sandwich
// meet-in-the-middle table.
//
// Design
// ------
// Phase 1 drives the cube into the subgroup G1 = <U, D, R2, L2, F2, B2> (corners and
// edges oriented, middle-slice edges in the middle slice), tracked by the twist
// (2187), flip (2048) and slice (495) coordinates with exact pruning tables.
// Phase 2 works inside G1, tracked by the corner permutation (40320), the U/D edge
// permutation (40320) and the middle edge permutation (24), with exact pruning
// tables. A meet-in-the-middle table holds every G1 position within 8 moves of
// solved, keyed by its full G1 state in a compact open-addressing hash table; a
// phase-2 search node that lands in the table is finished at once, which lets the
// phase-2 search reach 8 moves past its own depth for free.
// Move generation never repeats a face and never follows D with U, L with R or B
// with F: those pairs commute, so every position keeps a shortest word without
// them, and the search tree shrinks.
// Everything is budgeted by work counts, never by the clock, so two runs agree
// byte for byte. Plain JavaScript in a .ts file: no imports beyond node:fs and
// node:path, no network, no subprocesses, nothing read outside the input
// directory.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

// ---------- small constants ----------
const FACES = 'URFDLB';
const MOVE_NAMES = ['U', 'U2', "U'", 'R', 'R2', "R'", 'F', 'F2', "F'", 'D', 'D2', "D'", 'L', 'L2', "L'", 'B', 'B2', "B'"];
// Inverse of move m: same face, quarter turns swap, half turns stay.
const INV_MOVE = [2, 1, 0, 5, 4, 3, 8, 7, 6, 11, 10, 9, 14, 13, 12, 17, 16, 15];
const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];
// Binomial coefficients C[n][k] for n <= 12, k <= 4.
const CNK = [];
for (let n = 0; n <= 12; n++) {
  CNK.push([1, 0, 0, 0, 0]);
  for (let k = 1; k <= 4; k++) CNK[n][k] = k > n ? 0 : CNK[n - 1][k - 1] + CNK[n - 1][k];
}
const SLICE_SOLVED = 494; // positions {8,9,10,11} under the combinadic rank below
// The ten G1 moves, as 18-move indices, and their faces.
const G1_MOVES = [0, 1, 2, 9, 10, 11, 4, 13, 7, 16];
const G1_FACE = [0, 0, 0, 3, 3, 3, 1, 4, 2, 5];
// Faces to skip after a move on face f (bit mask): the same face, and the
// opposite face when f is D, L or B (the other direction of each commuting pair).
const SKIP_MASK = [1, 2, 4, 9, 18, 36];
// Work budgets (node counts, so runs stay identical).
const P1_MAX_DEPTH = 11;
const P1_NODE_CAP = 15000000;
const P1_NODE_CAP_DEEP = 6000000;
const P2_NODE_CAP = 120000;
const P2_FIRST_MAXB = 16;
const P2_FALLBACK_MAXB = 20;
// Meet-in-the-middle table: 2^23 open-addressing slots.
const BM_BITS = 23;
const BM_SIZE = 1 << BM_BITS;
const BM_MASK = BM_SIZE - 1;
const BM_DEPTH = 8;
const BM_PACK = 100000000; // 10^8: one decimal digit per G1 move, up to depth 8

// ---------- the six face turns (cubie tables) ----------
// Corners URF UFL ULB UBR DFR DLF DBL DRB; edges UR UF UL UB DR DF DL DB FR FL BL BR.
const B_CP = [
  3, 0, 1, 2, 4, 5, 6, 7,
  4, 1, 2, 0, 7, 5, 6, 3,
  1, 5, 2, 3, 0, 4, 6, 7,
  0, 1, 2, 3, 5, 6, 7, 4,
  0, 2, 6, 3, 4, 1, 5, 7,
  0, 1, 3, 7, 4, 5, 2, 6,
];
const B_CO = [
  0, 0, 0, 0, 0, 0, 0, 0,
  2, 0, 0, 1, 1, 0, 0, 2,
  1, 2, 0, 0, 2, 1, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 1, 2, 0, 0, 2, 1, 0,
  0, 0, 1, 2, 0, 0, 2, 1,
];
const B_EP = [
  3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11,
  8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0,
  0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11,
  0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11,
  0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11,
  0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7,
];
const B_EO = [
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1,
];

// ---------- the 18 moves, composed from the six face turns ----------
// M_CP[m*8+to] etc: applying move m to a cubie state sends position `to` to the
// cubie the table names. Move m = face*3 + power (0 quarter, 1 half, 2 counter).
const M_CP = new Int32Array(18 * 8);
const M_CO = new Int32Array(18 * 8);
const M_EP = new Int32Array(18 * 12);
const M_EO = new Int32Array(18 * 12);
{
  let cp = [0, 1, 2, 3, 4, 5, 6, 7];
  let co = [0, 0, 0, 0, 0, 0, 0, 0];
  let ep = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11];
  let eo = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
  for (let f = 0; f < 6; f++) {
    cp = [0, 1, 2, 3, 4, 5, 6, 7];
    co = [0, 0, 0, 0, 0, 0, 0, 0];
    ep = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11];
    eo = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
    for (let p = 0; p < 3; p++) {
      const ncp = new Array(8);
      const nco = new Array(8);
      const nep = new Array(12);
      const neo = new Array(12);
      for (let to = 0; to < 8; to++) {
        ncp[to] = cp[B_CP[f * 8 + to]];
        nco[to] = (co[B_CP[f * 8 + to]] + B_CO[f * 8 + to]) % 3;
      }
      for (let to = 0; to < 12; to++) {
        nep[to] = ep[B_EP[f * 12 + to]];
        neo[to] = (eo[B_EP[f * 12 + to]] + B_EO[f * 12 + to]) % 2;
      }
      cp = ncp; co = nco; ep = nep; eo = neo;
      const m = f * 3 + p;
      for (let i = 0; i < 8; i++) { M_CP[m * 8 + i] = cp[i]; M_CO[m * 8 + i] = co[i]; }
      for (let i = 0; i < 12; i++) { M_EP[m * 12 + i] = ep[i]; M_EO[m * 12 + i] = eo[i]; }
    }
  }
}

// ---------- coordinate encode / decode ----------
// Twist: sum co[i]*3^i over the first seven corners (the eighth is forced).
function twistToIndex(co) {
  let t = 0;
  for (let i = 6; i >= 0; i--) t = t * 3 + co[i];
  return t;
}
function twistFromIndex(t, co) {
  let s = 0;
  for (let i = 0; i < 7; i++) { co[i] = t % 3; s += co[i]; t = (t / 3) | 0; }
  co[7] = (3 - (s % 3)) % 3;
}
// Flip: sum eo[i]*2^i over the first eleven edges (the twelfth is forced).
function flipToIndex(eo) {
  let t = 0;
  for (let i = 10; i >= 0; i--) t = t * 2 + eo[i];
  return t;
}
function flipFromIndex(t, eo) {
  let s = 0;
  for (let i = 0; i < 11; i++) { eo[i] = t % 2; s += eo[i]; t = (t / 2) | 0; }
  eo[11] = s % 2;
}
// Slice: combinadic rank of the four positions holding middle edges (FR FL BL BR).
function sliceToIndexPos(p) { // p: four ascending positions
  return CNK[p[0]][1] + CNK[p[1]][2] + CNK[p[2]][3] + CNK[p[3]][4];
}
function sliceFromIndex(r, p) {
  let rem = r;
  for (let k = 4; k >= 1; k--) {
    let pos = k - 1;
    while (pos + 1 <= 11 && CNK[pos + 1][k] <= rem) pos++;
    p[k - 1] = pos;
    rem -= CNK[pos][k];
  }
}
function sliceToIndexEp(ep) {
  const p = [];
  for (let i = 0; i < 12; i++) if (ep[i] >= 8) p.push(i);
  return sliceToIndexPos(p);
}
// Permutation index (factorial number system) for an array holding a permutation.
function permToIndex(a, n) {
  let idx = 0;
  for (let i = 0; i < n; i++) {
    let c = 0;
    for (let j = i + 1; j < n; j++) if (a[j] < a[i]) c++;
    idx += c * FACT[n - 1 - i];
  }
  return idx;
}
function permFromIndex(idx, n, a) {
  const rest = [];
  for (let i = 0; i < n; i++) rest.push(i);
  for (let i = 0; i < n; i++) {
    const f = FACT[n - 1 - i];
    const d = (idx / f) | 0;
    idx -= d * f;
    a[i] = rest[d];
    rest.splice(d, 1);
  }
}
function cpToIndex(cp) { return permToIndex(cp, 8); }
function epUDToIndex(ep) { // U/D edges at positions 0..7, in G1
  let idx = 0;
  for (let i = 0; i < 8; i++) {
    let c = 0;
    for (let j = i + 1; j < 8; j++) if (ep[j] < ep[i]) c++;
    idx += c * FACT[7 - i];
  }
  return idx;
}
function epMToIndex(ep) { // middle edges at positions 8..11, minus 8
  let idx = 0;
  for (let i = 0; i < 4; i++) {
    let c = 0;
    for (let j = i + 1; j < 4; j++) if (ep[8 + j] < ep[8 + i]) c++;
    idx += c * FACT[3 - i];
  }
  return idx;
}

// ---------- coordinate move tables ----------
// Phase 1 (all 18 moves).
const twistMove = new Uint16Array(2187 * 18);
const flipMove = new Uint16Array(2048 * 18);
const sliceMove = new Uint16Array(495 * 18);
{
  const co = new Array(8);
  const co2 = new Array(8);
  for (let t = 0; t < 2187; t++) {
    twistFromIndex(t, co);
    for (let m = 0; m < 18; m++) {
      for (let to = 0; to < 8; to++) co2[to] = (co[M_CP[m * 8 + to]] + M_CO[m * 8 + to]) % 3;
      twistMove[t * 18 + m] = twistToIndex(co2);
    }
  }
  const eo = new Array(12);
  const eo2 = new Array(12);
  for (let t = 0; t < 2048; t++) {
    flipFromIndex(t, eo);
    for (let m = 0; m < 18; m++) {
      for (let to = 0; to < 12; to++) eo2[to] = (eo[M_EP[m * 12 + to]] + M_EO[m * 12 + to]) % 2;
      flipMove[t * 18 + m] = flipToIndex(eo2);
    }
  }
  const pos = new Array(4);
  const isMid = new Array(12);
  for (let s = 0; s < 495; s++) {
    sliceFromIndex(s, pos);
    for (let i = 0; i < 12; i++) isMid[i] = false;
    for (let i = 0; i < 4; i++) isMid[pos[i]] = true;
    for (let m = 0; m < 18; m++) {
      const np = [];
      for (let to = 0; to < 12; to++) if (isMid[M_EP[m * 12 + to]]) np.push(to);
      sliceMove[s * 18 + m] = sliceToIndexPos(np);
    }
  }
}
// Phase 2 (the ten G1 moves).
const cpMove10 = new Uint16Array(40320 * 10);
const epUDMove10 = new Uint16Array(40320 * 10);
const epMMove10 = new Uint8Array(24 * 10);
{
  const cp = new Array(8);
  const cp2 = new Array(8);
  for (let t = 0; t < 40320; t++) {
    permFromIndex(t, 8, cp);
    for (let g = 0; g < 10; g++) {
      const m = G1_MOVES[g];
      for (let to = 0; to < 8; to++) cp2[to] = cp[M_CP[m * 8 + to]];
      cpMove10[t * 10 + g] = cpToIndex(cp2);
    }
  }
  const a = new Array(8);
  const a2 = new Array(8);
  for (let t = 0; t < 40320; t++) {
    permFromIndex(t, 8, a);
    for (let g = 0; g < 10; g++) {
      const m = G1_MOVES[g];
      for (let to = 0; to < 8; to++) a2[to] = a[M_EP[m * 12 + to]];
      epUDMove10[t * 10 + g] = permToIndex(a2, 8);
    }
  }
  const b = new Array(4);
  const b2 = new Array(4);
  for (let t = 0; t < 24; t++) {
    permFromIndex(t, 4, b);
    for (let g = 0; g < 10; g++) {
      const m = G1_MOVES[g];
      for (let to = 0; to < 4; to++) b2[to] = b[M_EP[m * 12 + 8 + to] - 8];
      epMMove10[t * 10 + g] = permToIndex(b2, 4);
    }
  }
}

// ---------- pruning tables (breadth-first from solved) ----------
const twistPrune = new Int8Array(2187).fill(-1);
{
  const q = new Int32Array(2187);
  let qh = 0;
  let qt = 0;
  q[qt++] = 0;
  twistPrune[0] = 0;
  while (qh < qt) {
    const t = q[qh++];
    const d = twistPrune[t] + 1;
    for (let m = 0; m < 18; m++) {
      const nt = twistMove[t * 18 + m];
      if (twistPrune[nt] < 0) { twistPrune[nt] = d; q[qt++] = nt; }
    }
  }
}
const flipSlicePrune = new Int8Array(2048 * 495).fill(-1);
{
  const q = new Int32Array(2048 * 495);
  let qh = 0;
  let qt = 0;
  q[qt++] = SLICE_SOLVED;
  flipSlicePrune[SLICE_SOLVED] = 0;
  while (qh < qt) {
    const cur = q[qh++];
    const fl = (cur / 495) | 0;
    const sl = cur % 495;
    const d = flipSlicePrune[cur] + 1;
    for (let m = 0; m < 18; m++) {
      const ni = flipMove[fl * 18 + m] * 495 + sliceMove[sl * 18 + m];
      if (flipSlicePrune[ni] < 0) { flipSlicePrune[ni] = d; q[qt++] = ni; }
    }
  }
}
const cpPrune = new Int8Array(40320).fill(-1);
{
  const q = new Int32Array(40320);
  let qh = 0;
  let qt = 0;
  q[qt++] = 0;
  cpPrune[0] = 0;
  while (qh < qt) {
    const t = q[qh++];
    const d = cpPrune[t] + 1;
    for (let g = 0; g < 10; g++) {
      const nt = cpMove10[t * 10 + g];
      if (cpPrune[nt] < 0) { cpPrune[nt] = d; q[qt++] = nt; }
    }
  }
}
const epPrune = new Int8Array(40320 * 24).fill(-1);
{
  const q = new Int32Array(40320 * 24);
  let qh = 0;
  let qt = 0;
  q[qt++] = 0;
  epPrune[0] = 0;
  while (qh < qt) {
    const cur = q[qh++];
    const eu = (cur / 24) | 0;
    const em = cur % 24;
    const d = epPrune[cur] + 1;
    for (let g = 0; g < 10; g++) {
      const ni = epUDMove10[eu * 10 + g] * 24 + epMMove10[em * 10 + g];
      if (epPrune[ni] < 0) { epPrune[ni] = d; q[qt++] = ni; }
    }
  }
}

// ---------- meet-in-the-middle table: every G1 position within 8 of solved ----------
// Key: (cp * 40320 + epUD) * 24 + epM. Value: depth * 10^8 + the move sequence
// packed one decimal digit per G1 move (digits 0..9, depth digits, leading zeroes
// kept because the depth is stored beside them).
const bmKeys = new Float64Array(BM_SIZE).fill(-1);
const bmVals = new Int32Array(BM_SIZE);
function bmHash(key) {
  const lo = key % 4294967296;
  const hi = (key / 4294967296) | 0;
  const h = Math.imul((lo ^ (lo >>> 16) ^ Math.imul(hi + 1, 2246822519)) | 0, 2654435761);
  return (h >>> 9) & BM_MASK;
}
function bmLookup(key) {
  let h = bmHash(key);
  while (bmKeys[h] !== -1) {
    if (bmKeys[h] === key) return bmVals[h];
    h = (h + 1) & BM_MASK;
  }
  return -1;
}
function bmInsert(key, val) {
  let h = bmHash(key);
  while (bmKeys[h] !== -1) {
    if (bmKeys[h] === key) return false;
    h = (h + 1) & BM_MASK;
  }
  bmKeys[h] = key;
  bmVals[h] = val;
  return true;
}
let bmCount = 0;
{
  // Breadth-first over G1 words, one layer at a time. The queue holds the
  // state keys only; a parent's stored word is read back from the table when
  // it is expanded, which keeps the queue to one array.
  let qk = new Float64Array(1 << 20);
  let qh = 0;
  let qt = 0;
  qk[qt] = 0;
  qt++;
  bmInsert(0, 0);
  bmCount = 1;
  let depth = 0;
  while (qh < qt && depth < BM_DEPTH) {
    const layerEnd = qt;
    while (qh < layerEnd) {
      const key = qk[qh];
      qh++;
      const seq = bmLookup(key) % BM_PACK;
      const em = key % 24;
      const t = (key / 24) | 0;
      const eu = t % 40320;
      const cp = (t / 40320) | 0;
      const lastFace = depth === 0 ? -1 : G1_FACE[seq % 10];
      for (let g = 0; g < 10; g++) {
        const gf = G1_FACE[g];
        if (lastFace >= 0 && ((SKIP_MASK[lastFace] >> gf) & 1)) continue;
        const ncp = cpMove10[cp * 10 + g];
        const neu = epUDMove10[eu * 10 + g];
        const nem = epMMove10[em * 10 + g];
        const nk = (ncp * 40320 + neu) * 24 + nem;
        if (bmLookup(nk) < 0) {
          bmInsert(nk, (depth + 1) * BM_PACK + seq * 10 + g);
          bmCount++;
          if (qt === qk.length) {
            const nk2 = new Float64Array(qk.length * 2);
            nk2.set(qk);
            qk = nk2;
          }
          qk[qt] = nk;
          qt++;
        }
      }
    }
    depth++;
  }
}

// ---------- facelet string to cubie state ----------
const CORNER_FACELET = [[8, 9, 20], [6, 18, 38], [0, 36, 47], [2, 45, 11], [29, 26, 15], [27, 44, 24], [33, 53, 42], [35, 17, 51]];
const EDGE_FACELET = [[5, 10], [7, 19], [3, 37], [1, 46], [32, 16], [28, 25], [30, 43], [34, 52], [23, 12], [21, 41], [50, 39], [48, 14]];
const CORNER_COLOR = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_COLOR = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];
function parseFacelets(s) {
  if (typeof s !== 'string' || !/^[URFDLB]{54}$/.test(s)) return null;
  for (let i = 0; i < 6; i++) if (s[9 * i + 4] !== FACES[i]) return null;
  const cp = new Array(8);
  const co = new Array(8);
  const ep = new Array(12);
  const eo = new Array(12);
  const seenC = new Array(8).fill(false);
  for (let i = 0; i < 8; i++) {
    let ori = 0;
    while (ori < 3 && s[CORNER_FACELET[i][ori]] !== 'U' && s[CORNER_FACELET[i][ori]] !== 'D') ori++;
    if (ori === 3) return null;
    const c1 = s[CORNER_FACELET[i][(ori + 1) % 3]];
    const c2 = s[CORNER_FACELET[i][(ori + 2) % 3]];
    let j = -1;
    for (let k = 0; k < 8; k++) {
      if (CORNER_COLOR[k][0] === s[CORNER_FACELET[i][ori]] && CORNER_COLOR[k][1] === c1 && CORNER_COLOR[k][2] === c2) { j = k; break; }
    }
    if (j < 0 || seenC[j]) return null;
    seenC[j] = true;
    cp[i] = j;
    co[i] = ori;
  }
  const seenE = new Array(12).fill(false);
  for (let i = 0; i < 12; i++) {
    const a = s[EDGE_FACELET[i][0]];
    const b = s[EDGE_FACELET[i][1]];
    let j = -1;
    let o = 0;
    for (let k = 0; k < 12; k++) {
      if (EDGE_COLOR[k][0] === a && EDGE_COLOR[k][1] === b) { j = k; break; }
    }
    if (j < 0) {
      for (let k = 0; k < 12; k++) {
        if (EDGE_COLOR[k][0] === b && EDGE_COLOR[k][1] === a) { j = k; o = 1; break; }
      }
    }
    if (j < 0 || seenE[j]) return null;
    seenE[j] = true;
    ep[i] = j;
    eo[i] = o;
  }
  return { cp, co, ep, eo };
}

// ---------- apply one 18-move to cubie arrays (scratch kept module-wide) ----------
const _cp = new Array(8);
const _co = new Array(8);
const _ep = new Array(12);
const _eo = new Array(12);
function applyMove(cp, co, ep, eo, m) {
  for (let to = 0; to < 8; to++) {
    _cp[to] = cp[M_CP[m * 8 + to]];
    _co[to] = (co[M_CP[m * 8 + to]] + M_CO[m * 8 + to]) % 3;
  }
  for (let to = 0; to < 12; to++) {
    _ep[to] = ep[M_EP[m * 12 + to]];
    _eo[to] = (eo[M_EP[m * 12 + to]] + M_EO[m * 12 + to]) % 2;
  }
  for (let i = 0; i < 8; i++) { cp[i] = _cp[i]; co[i] = _co[i]; }
  for (let i = 0; i < 12; i++) { ep[i] = _ep[i]; eo[i] = _eo[i]; }
}

// ---------- phase 1: collect G1 states ----------
// Returns a Map from the G1 key to {p1, seq, cp, epUD, epM} (shortest p1 kept).
// The sequence is replayed from the input cube's own cubie state: the search
// tracks the input cube, so the G1 state reached is the input cube times the
// sequence, not the solved cube times it.
function collectPhase1(tw0, fl0, sl0, cp0, co0, ep0, eo0, maxDepth, nodeCap) {
  const found = new Map();
  let nodes = 0;
  let aborted = false;
  const seq = [];
  const rcp = new Array(8);
  const rco = new Array(8);
  const rep = new Array(12);
  const reo = new Array(12);
  function record(d) {
    for (let i = 0; i < 8; i++) { rcp[i] = cp0[i]; rco[i] = co0[i]; }
    for (let i = 0; i < 12; i++) { rep[i] = ep0[i]; reo[i] = eo0[i]; }
    for (let k = 0; k < seq.length; k++) applyMove(rcp, rco, rep, reo, seq[k]);
    const cp = cpToIndex(rcp);
    const eu = epUDToIndex(rep);
    const em = epMToIndex(rep);
    const key = (cp * 40320 + eu) * 24 + em;
    const prev = found.get(key);
    if (prev === undefined || d < prev.p1) {
      found.set(key, { p1: d, seq: seq.slice(), cp, epUD: eu, epM: em });
    }
  }
  function dfs(tw, fl, sl, d, lastFace) {
    if (aborted) return;
    if (++nodes > nodeCap) { aborted = true; return; }
    if (tw === 0 && fl === 0 && sl === SLICE_SOLVED) record(d);
    if (d === maxDepth) return;
    const rem = maxDepth - d;
    const h = Math.max(twistPrune[tw], flipSlicePrune[fl * 495 + sl]);
    if (h > rem) return;
    for (let m = 0; m < 18; m++) {
      const f = (m / 3) | 0;
      if (lastFace >= 0 && ((SKIP_MASK[lastFace] >> f) & 1)) continue;
      seq.push(m);
      dfs(twistMove[tw * 18 + m], flipMove[fl * 18 + m], sliceMove[sl * 18 + m], d + 1, f);
      seq.pop();
      if (aborted) return;
    }
  }
  if (tw0 === 0 && fl0 === 0 && sl0 === SLICE_SOLVED) record(0);
  dfs(tw0, fl0, sl0, 0, -1);
  return found;
}

// ---------- phase 2: search inside G1 with the meet-in-the-middle table ----------
// Returns {len, moves} (moves are 18-move indices) or null. Iterative deepening
// over the phase-2 budget B from the pruning lower bound upward: at each B the
// search walks forward from the G1 state, and any node the table holds is
// finished at once with the inverse of the table's stored word, while a node
// the table does not hold is at least 9 from solved, which prunes the tree
// hard. The first B with a solution is the shortest phase-2 length for this
// state (a smaller budget was searched whole and found none).
const p2seq = new Int32Array(24);
function phase2(cp0, eu0, em0, maxB, nodeCap) {
  let nodes = 0;
  let aborted = false;
  let result = null;
  function dfs(cp, eu, em, d, B, lastFace) {
    if (aborted || result !== null) return;
    if (++nodes > nodeCap) { aborted = true; return; }
    const key = (cp * 40320 + eu) * 24 + em;
    const v = bmLookup(key);
    if (v >= 0) {
      const m = (v / BM_PACK) | 0;
      if (d + m <= B) {
        const moves = [];
        for (let i = 0; i < d; i++) moves.push(G1_MOVES[p2seq[i]]);
        let s = v % BM_PACK;
        for (let i = 0; i < m; i++) {
          const digit = s % 10;
          s = (s / 10) | 0;
          moves.push(INV_MOVE[G1_MOVES[digit]]);
        }
        result = { len: d + m, moves };
      }
      return;
    }
    if (d >= B) return;
    const h = Math.max(cpPrune[cp], epPrune[eu * 24 + em], 9);
    if (d + h > B) return;
    for (let g = 0; g < 10; g++) {
      const gf = G1_FACE[g];
      if (lastFace >= 0 && ((SKIP_MASK[lastFace] >> gf) & 1)) continue;
      p2seq[d] = g;
      dfs(cpMove10[cp * 10 + g], epUDMove10[eu * 10 + g], epMMove10[em * 10 + g], d + 1, B, gf);
      if (aborted || result !== null) return;
    }
  }
  const lb = Math.max(cpPrune[cp0], epPrune[eu0 * 24 + em0]);
  for (let B = lb; B <= maxB; B++) {
    result = null;
    dfs(cp0, eu0, em0, 0, B, -1);
    if (result !== null) return result;
    if (aborted) return null;
  }
  return null;
}

// ---------- solve one cube ----------
// Returns the move string, or '' when the input names no cube.
function solveCube(facelets) {
  const st = parseFacelets(facelets);
  if (!st) return '';
  let solved = true;
  for (let i = 0; i < 8; i++) if (st.cp[i] !== i || st.co[i] !== 0) solved = false;
  for (let i = 0; i < 12; i++) if (st.ep[i] !== i || st.eo[i] !== 0) solved = false;
  if (solved) return '';
  const tw = twistToIndex(st.co);
  const fl = flipToIndex(st.eo);
  const sl = sliceToIndexEp(st.ep);
  let found = collectPhase1(tw, fl, sl, st.cp, st.co, st.ep, st.eo, P1_MAX_DEPTH, P1_NODE_CAP);
  if (found.size === 0) found = collectPhase1(tw, fl, sl, st.cp, st.co, st.ep, st.eo, P1_MAX_DEPTH + 1, P1_NODE_CAP_DEEP);
  if (found.size === 0) return '';
  const arr = [];
  for (const s of found.values()) {
    s.lb2 = Math.max(cpPrune[s.cp], epPrune[s.epUD * 24 + s.epM]);
    arr.push(s);
  }
  arr.sort((a, b) => (a.p1 + a.lb2) - (b.p1 + b.lb2) || a.p1 - b.p1 || ((a.cp * 40320 + a.epUD) * 24 + a.epM) - ((b.cp * 40320 + b.epUD) * 24 + b.epM));
  let bestTotal = Infinity;
  let bestMoves = null;
  for (const s of arr) {
    if (s.p1 + s.lb2 >= bestTotal) break;
    const maxB = bestTotal === Infinity ? P2_FIRST_MAXB : Math.min(P2_FALLBACK_MAXB, bestTotal - s.p1 - 1);
    if (maxB < s.lb2) continue;
    const r = phase2(s.cp, s.epUD, s.epM, maxB, P2_NODE_CAP);
    if (r && s.p1 + r.len < bestTotal) {
      bestTotal = s.p1 + r.len;
      bestMoves = s.seq.concat(r.moves);
    }
  }
  if (bestMoves === null) {
    // Last resort: the most promising states, searched to the full phase-2 depth.
    for (let i = 0; i < Math.min(200, arr.length); i++) {
      const s = arr[i];
      const r = phase2(s.cp, s.epUD, s.epM, P2_FALLBACK_MAXB, P2_NODE_CAP * 4);
      if (r) {
        if (bestMoves === null || s.p1 + r.len < bestTotal) {
          bestTotal = s.p1 + r.len;
          bestMoves = s.seq.concat(r.moves);
        }
        if (bestTotal <= s.p1 + s.lb2 + 2) break;
      }
    }
  }
  if (bestMoves === null) return '';
  return bestMoves.map((m) => MOVE_NAMES[m]).join(' ');
}

// ---------- main ----------
const IN_DIR = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUT_DIR = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
for (const id of readdirSync(IN_DIR).sort()) {
  let facelets;
  try {
    facelets = readFileSync(join(IN_DIR, id, 'cube.txt'), 'utf8');
  } catch {
    continue;
  }
  const sol = solveCube(facelets.trim());
  mkdirSync(join(OUT_DIR, id), { recursive: true });
  writeFileSync(join(OUT_DIR, id, 'solution.txt'), sol + '\n');
}
