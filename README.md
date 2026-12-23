# Erdős Problem 612, part (i): counterexamples for small degrees

> **Update, 23 December 2026: extended.** The repository github.com/Ivaj1/erdos-612-even-case decides the conjecture for every r ≥ 2 and every admissible degree: it is false except in twelve cases (d = (r−1)(3r+2) for r ≤ 10, and twice that number for r = 3, 4, 5), in which it is true.
> The results below are contained in it; the remarks on what is still open are out of date.

Erdős, Pach, Pollack and Tuza (1989) conjectured: if G is a connected K_{2r}-free graph with n vertices and minimum degree d, and (r−1)(3r+2) divides d, then the diameter of G is at most 2(r−1)(3r+2)/(2r²−1) · n/d + O(1).
Czabarka, Singgih and Székely (2021) disproved this for every r ≥ 2 and d > 2(2r−3)(r−1)(3r+2), and wrote that the range of smaller d "is still open".

**Theorem.** For 2 ≤ r ≤ 6 the conjecture is false for every multiple d = t(r−1)(3r+2) with t ≥ 3.

New are the degrees in the open range for r = 3, 4, 5, 6: d = 66, 88, 110, 132 (K_6-free), 126, …, 420 (K_8-free), 204, …, 952 (K_10-free), 300, …, 1800 (K_12-free). Still open there: t = 1 and t = 2, and the range for r ≥ 7. This is a **partial result**.

- [PROOF.md](PROOF.md): three short lemmas and explicit tables of layer sizes; what was known.
- `python check.py` (standard library, exact integers, about two seconds): every table row, and graphs built edge by edge.
- `lean/`: complete Lean 4 proof (`E612.erdos612_even_false`) for finite simple graphs, with the constant allowed to depend on r and d (Lean 4.37.1, Mathlib v4.37.1), no `sorry`, only the axioms propext, Classical.choice, Quot.sound. To check: `cd lean`, `lake exe cache get`, `lake build`.

Found, written and formalised by Claude (Anthropic) at the request of Ivaj. No human mathematician has checked it. Corrections are welcome in the issues.
