/-
Copyright 2026 Eonwoo Yoo.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import HajosDisproof.Defs
public import HajosDisproof.Proof

@[expose] public section

open SimpleGraph CatlinBaseProof

namespace HajosConjecture

/--
**Hajós' conjecture (1961) — disproved.**

Hajós conjectured that every graph with chromatic number at least $k$ contains a subdivision of
$K_k$ (a strengthening of Hadwiger's conjecture). This is **false**: Catlin (1979) gave
counterexamples for every $k \ge 7$.
-/
theorem hajos_conjecture : ¬
    ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ),
      (k : ℕ∞) ≤ G.chromaticNumber → ContainsSubdivision (completeGraph (Fin k)) G := by
  intro h
  exact base_no_subdivision (h baseGraph 7 (baseColorBound _ baseTriple))

end HajosConjecture
