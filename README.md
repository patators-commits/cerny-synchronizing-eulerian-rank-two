# Cerny Quadratic Reset Bounds for Eulerian and Rank-Two Synchronizing Automata and Universal Cubic Bound

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25664135.svg)](https://doi.org/10.5281/zenodo.25664135)
[![ORCID 0009-0001-8385-9704](https://img.shields.io/badge/ORCID-0009--0001--8385--9704-a6ce39)](https://orcid.org/0009-0001-8385-9704)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)

Unconditional Lean 4.37.1 + Mathlib v4.37.1 formalization (zero sorry, zero native_decide) proving Jan Cerny's (n - 1)^2 synchronizing word bound for all Eulerian (degree-balanced) synchronizing DFAs and all synchronizing DFAs admitting a letter of image rank at most 2, together with a universal cubic reset bound (n - 2) * C(n, 2) + 1.

## Verified Theorems (`Lean 4.37.1`, `0 sorry`, `0 native_decide`)

- `CernyConjecture.reset_bound`
- `CernyConjecture.cerny_conjecture_rank_two`
- `CernyConjecture.cerny_conjecture_eulerian`
