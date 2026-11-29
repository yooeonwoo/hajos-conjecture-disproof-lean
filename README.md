# Disproof of Hajós' Conjecture in Lean 4

Standalone Lean 4 (`v4.35.0-rc2`) formalization disproving Hajós' conjecture (`HajosConjecture.hajos_conjecture` from `google-deepmind/formal-conjectures`) via Catlin's 13-vertex counterexample at $k = 7$.

## Proof Overview

The 13-vertex $C_5$ blow-up `baseGraph` with clique bag sizes `(3, 3, 2, 3, 2)` has independence number $2$ (`baseTriple`), hence chromatic number at least $\lceil 13/2 \rceil = 7$ (`baseColorBound`). For every 7-vertex branch placement $B$, one bag $i \in \mathrm{Fin}\,5$ creates strictly more non-adjacent branch pairs than free vertices in its two neighboring bags (`cut_exists`), obstructing any subdivision of $K_7$ (`base_no_subdivision`).

## References

- Paul A. Catlin (1979), *Hajós' graph-coloring conjecture: variations and counterexamples*, J. Combin. Theory Ser. B 26(2), 268–274, DOI: `10.1016/0095-8956(79)90062-5`.
- Statement source: `google-deepmind/formal-conjectures`, `FormalConjectures/Wikipedia/HajosConjecture.lean`.
