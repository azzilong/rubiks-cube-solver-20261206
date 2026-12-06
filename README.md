# Rubik's Cube Solver

[![make.fun · rubiks-cube-solver-01-run-20261206](https://make.fun/badge/rubiks-cube-solver-01-run-20261206.svg)](https://make.fun/bounty/rubiks-cube-solver-01-run-20261206?utm_source=github&utm_medium=readme&utm_campaign=rubiks-cube-solver-01-run-20261206)
[![rank](https://make.fun/badge/rubiks-cube-solver-01-run-20261206/azzilong/rubiks-cube-solver-20261206/rank.svg)](https://make.fun/bounty/rubiks-cube-solver-01-run-20261206/leaderboard?utm_source=github&utm_medium=readme&utm_campaign=rubiks-cube-solver-01-run-20261206)
[![reward](https://make.fun/badge/rubiks-cube-solver-01-run-20261206/azzilong/rubiks-cube-solver-20261206/reward.svg)](https://make.fun/bounty/rubiks-cube-solver-01-run-20261206?utm_source=github&utm_medium=readme&utm_campaign=rubiks-cube-solver-01-run-20261206)

Entry for make.fun `rubiks-cube-solver-01-run-20261206` ($150, deadline 8 Dec 2026).

A from-scratch Kociemba two-phase solver with a depth-8 G1 meet-in-the-middle
table: phase 1 reaches the G1 subgroup `<U, D, R2, L2, F2, B2>` via twist
(2187) / flip (2048) / slice (495) coordinates with exact pruning tables and
full DFS enumeration to depth 11, work-budgeted at 15,000,000 nodes per cube;
phase 2 solves inside G1 via corner perm (40320) / U-D edge perm (40320) /
middle edge perm (24) with exact pruning tables and iterative deepening. A
meet-in-the-middle table holds every G1 position within 8 moves of solved
(5,068,603 states) in a compact open-addressing hash table, so a phase-2
node in the table finishes at once with the inverse of the stored word.

Pure JavaScript in a single `main.ts`, no clock reads, no network, no WASM,
no secrets. All search budgets are node counts, so two runs write identical
bytes. Move generation never repeats a face and never follows D with U, L
with R, or B with F.

## Measured

- Kit grade-local (`--driver process`), practice set: **score 632,291**,
  lengths 21, 20, 21, 21, 19, 21, 22, 19, 20, 21 (mean 20.5), 10/10 solved,
  wall 8.6 s of the 60 s budget, peak RSS ~268 MB of 512 MB, L1 regrade
  reproduced byte for byte.
- Fresh scramble sets (kit generator, new seeds): 640,412 (mean 20.7) and
  638,958 (mean 20.8), both 10/10 solved.
- House baseline (make.fun's own two-phase 1.0.0) on the same practice set:
  585,405 — this entry beats it by 46,886, qualifying for a place.
- Determinism: two direct runs on the practice set produce byte-identical
  outputs.

## Run

```
node main.ts
```

Reads `$MAKEFUN_INPUT_DIR/<id>/cube.txt` (or `/input`), writes
`$MAKEFUN_OUTPUT_DIR/<id>/solution.txt` (or `/output`), one line of
space-separated face turns (`U`, `U2`, `U'`).
