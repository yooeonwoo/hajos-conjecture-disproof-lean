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
public import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

open SimpleGraph HajosConjecture

namespace CatlinBaseProof

private theorem internal_of_mem {X : Type*} {H : SimpleGraph X} {a b x : X}
    (p : H.Walk a b) (hx : x ∈ p.support) (ha : x ≠ a) (hb : x ≠ b) :
    x ∈ p.support.tail.dropLast := by
  cases p with
  | nil => simp_all
  | cons e q =>
    simp only [Walk.support_cons, List.mem_cons] at hx
    have hq := hx.resolve_left ha
    rw [← q.dropLast_support_concat] at hq
    exact (List.mem_append.mp hq).resolve_right (by simpa only [List.mem_singleton] using hb)

theorem baseColorBound (G : SimpleGraph (Fin 13))
    (ht : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → G.Adj a b ∨ G.Adj a c ∨ G.Adj b c) :
    (7 : ℕ∞) ≤ G.chromaticNumber := by
  apply le_chromaticNumber_iff_coloring.mpr
  intro m C
  by_contra! hm
  have hsize : Fintype.card (Fin m) * 2 < Fintype.card (Fin 13) := by
    simp only [Fintype.card_fin]
    omega
  obtain ⟨i, hi⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card (fun v => C v) hsize
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := Finset.two_lt_card_iff.mp hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb hc
  rcases ht a b c hab hac hbc with h | h | h
  · exact C.valid h (ha.trans hb.symm)
  · exact C.valid h (ha.trans hc.symm)
  · exact C.valid h (hb.trans hc.symm)

-- Choose one internal cut vertex per edge. Internal disjointness makes the choice injective.
private theorem cut_bound {n : ℕ} {V : Type*}
    {G : SimpleGraph V} {f : Fin n → V}
    {P : ∀ a b, (completeGraph (Fin n)).Adj a b → G.Walk (f a) (f b)}
    (M : IsSubdivisionModel (completeGraph (Fin n)) G f P)
    (E : Finset (V × V)) (C : Finset V)
    (branch : ∀ e ∈ E, e.1 ∈ Set.range f ∧ e.2 ∈ Set.range f)
    (norev : ∀ e ∈ E, (e.2,e.1) ∉ E)
    (hit : ∀ a b (h : (completeGraph (Fin n)).Adj a b), (f a, f b) ∈ E →
      ∃ x ∈ C, x ∈ (P a b h).support.tail.dropLast) : E.card ≤ C.card := by
  classical
  choose a ha using fun e : E => (branch e e.property).1
  choose b hb using fun e : E => (branch e e.property).2
  have edge (e : E) : (completeGraph (Fin n)).Adj (a e) (b e) := by
    intro eq
    have h := (ha e).symm.trans ((congrArg f eq).trans (hb e))
    apply norev e e.property
    simpa only [← h] using (show (e.val.1, e.val.2) ∈ E from e.property)
  have endpoints (e : E) : (f (a e), f (b e)) ∈ E := by
    rw [ha e, hb e]
    exact e.property
  choose x hx hx' using fun e : E => hit _ _ (edge e) (endpoints e)
  apply Finset.card_le_card_of_injective (f := fun e : E => (⟨x e, hx e⟩ : C))
  intro u v eq
  have huv : s(a u, b u) = s(a v, b v) := by
    by_contra h
    have hxuv := M.internal_disjoint _ _ (edge u) _ _ (edge v) h _ (hx' u)
    have hxu : x u = x v := congrArg Subtype.val eq
    exact hxuv (hxu.symm ▸ hx' v)
  apply Subtype.ext
  rcases Sym2.eq_iff.mp huv with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · exact Prod.ext ((ha u).symm.trans ((congrArg f h₁).trans (ha v)))
      ((hb u).symm.trans ((congrArg f h₂).trans (hb v)))
  · have h₃ := (ha u).symm.trans ((congrArg f h₁).trans (hb v))
    have h₄ := (hb u).symm.trans ((congrArg f h₂).trans (ha v))
    apply (norev u u.property _).elim
    simpa only [h₃, h₄] using (show (v.val.1, v.val.2) ∈ E from v.property)

def bag (v : Fin 13) : Fin 5 :=
  if v < 3 then 0 else if v < 6 then 1 else if v < 8 then 2 else if v < 11 then 3 else 4

def near (i j : Fin 5) : Bool := decide (i + 1 = j ∨ j + 1 = i)

def baseGraph : SimpleGraph (Fin 13) where
  Adj u v := u ≠ v ∧ (bag u = bag v ∨ near (bag u) (bag v))
  symm := ⟨by
    rintro u v ⟨huv, h | h⟩
    · exact ⟨huv.symm, Or.inl h.symm⟩
    · exact ⟨huv.symm, Or.inr (by simpa [near, or_comm] using h)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private lemma fin5_triple : ∀ i j k : Fin 5,
    (i = j ∨ near i j = true) ∨ (i = k ∨ near i k = true) ∨ (j = k ∨ near j k = true) := by
  decide

theorem baseTriple : ∀ a b c : Fin 13, a ≠ b → a ≠ c → b ≠ c →
    baseGraph.Adj a b ∨ baseGraph.Adj a c ∨ baseGraph.Adj b c := by
  intro a b c hab hac hbc
  rcases fin5_triple (bag a) (bag b) (bag c) with h | h | h
  · exact Or.inl ⟨hab, h⟩
  · exact Or.inr (Or.inl ⟨hac, h⟩)
  · exact Or.inr (Or.inr ⟨hbc, h⟩)

def leftSide (B : Finset (Fin 13)) (i : Fin 5) := B.filter (fun v => bag v = i)

def rightSide (B : Finset (Fin 13)) (i : Fin 5) :=
  B.filter (fun v => bag v ≠ i ∧ near i (bag v) = false)

def boundary (B : Finset (Fin 13)) (i : Fin 5) :=
  (Finset.univ \ B).filter (fun v => near i (bag v) = true)

-- Any walk from a bag to a non-neighboring bag must enter a neighboring bag.
private theorem walk_exit {a b : Fin 13} (p : baseGraph.Walk a b) (i : Fin 5)
    (ha : bag a = i) (hb : bag b ≠ i) :
    ∃ x ∈ p.support, near i (bag x) = true := by
  induction p with
  | nil => exact (hb ha).elim
  | @cons a v b h p ih =>
    by_cases hv : bag v = i
    · obtain ⟨x, hx, hn⟩ := ih hv hb
      exact ⟨x, List.mem_cons_of_mem _ hx, hn⟩
    · refine ⟨v, List.mem_cons_of_mem _ p.start_mem_support, ?_⟩
      exact ha ▸ (h.2.resolve_left (fun he => hv (he.symm.trans ha)))

private def bagCap : Fin 5 → ℕ
  | 0 => 3 | 1 => 3 | 2 => 2 | 3 => 3 | 4 => 2

private lemma card_bag (i : Fin 5) :
    (Finset.univ.filter (fun v : Fin 13 => bag v = i)).card = bagCap i := by
  fin_cases i <;> decide

private lemma fin5_add2_ne_add3 : ∀ i : Fin 5, i + 2 ≠ i + 3 := by decide
private lemma fin5_add1_ne_add4 : ∀ i : Fin 5, i + 1 ≠ i + 4 := by decide
private lemma fin5_far_iff : ∀ i j : Fin 5,
    (j ≠ i ∧ near i j = false) ↔ (j = i + 2 ∨ j = i + 3) := by decide
private lemma fin5_near_self : ∀ j : Fin 5, near j j = false := by decide
private lemma fin5_near_iff : ∀ i j : Fin 5,
    near i j = true ↔ (j = i + 1 ∨ j = i + 4) := by decide

private def checkCut4 (b0 : Fin 4) (b1 : Fin 4) (b2 : Fin 3) (b3 : Fin 4) : Bool :=
  let s := b0.1 + b1.1 + b2.1 + b3.1
  if s ≤ 7 ∧ 7 - s ≤ 2 then
    let b4 := 7 - s
    ((3 - b1.1) + (2 - b4) < b0.1 * (b2.1 + b3.1)) ||
    ((2 - b2.1) + (3 - b0.1) < b1.1 * (b3.1 + b4)) ||
    ((3 - b3.1) + (3 - b1.1) < b2.1 * (b4 + b0.1)) ||
    ((2 - b4) + (2 - b2.1) < b3.1 * (b0.1 + b1.1)) ||
    ((3 - b0.1) + (3 - b3.1) < b4 * (b1.1 + b2.1))
  else true

private lemma checkCut4_true :
    ∀ (b0 : Fin 4) (b1 : Fin 4) (b2 : Fin 3) (b3 : Fin 4), checkCut4 b0 b1 b2 b3 = true := by
  decide

private lemma bag_counts_cut (b0 b1 b2 b3 b4 : ℕ)
    (h0 : b0 ≤ 3) (h1 : b1 ≤ 3) (h2 : b2 ≤ 2) (h3 : b3 ≤ 3) (h4 : b4 ≤ 2)
    (hs : b0 + b1 + b2 + b3 + b4 = 7) :
    (3 - b1) + (2 - b4) < b0 * (b2 + b3) ∨
    (2 - b2) + (3 - b0) < b1 * (b3 + b4) ∨
    (3 - b3) + (3 - b1) < b2 * (b4 + b0) ∨
    (2 - b4) + (2 - b2) < b3 * (b0 + b1) ∨
    (3 - b0) + (3 - b3) < b4 * (b1 + b2) := by
  have h := checkCut4_true ⟨b0, by omega⟩ ⟨b1, by omega⟩ ⟨b2, by omega⟩ ⟨b3, by omega⟩
  have hb4 : 7 - (b0 + b1 + b2 + b3) = b4 := by omega
  simp only [checkCut4, show b0 + b1 + b2 + b3 ≤ 7 by omega, hb4, h4, and_self, ↓reduceIte,
    Bool.or_eq_true, decide_eq_true_eq] at h
  tauto

theorem cut_exists (B : Finset (Fin 13)) (hcard : B.card = 7) :
    ∃ i : Fin 5, (boundary B i).card < (leftSide B i).card * (rightSide B i).card := by
  let cnt (i : Fin 5) : ℕ := (B.filter (fun v => bag v = i)).card
  have hle (i : Fin 5) : cnt i ≤ bagCap i := by
    rw [← card_bag i]
    exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ B))
  have hsum : cnt 0 + cnt 1 + cnt 2 + cnt 3 + cnt 4 = 7 := by
    have h1 : ∑ i : Fin 5, cnt i = B.card := by
      simpa [cnt] using (Finset.card_eq_sum_card_fiberwise (f := bag) (s := B) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)).symm
    rw [Fin.sum_univ_five] at h1
    omega
  have hright (i : Fin 5) : (rightSide B i).card = cnt (i + 2) + cnt (i + 3) := by
    have hdisj : Disjoint (B.filter (fun v => bag v = i + 2)) (B.filter (fun v => bag v = i + 3)) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => fin5_add2_ne_add3 i (h1.symm.trans h2)
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1; ext v
    simp only [rightSide, Finset.mem_filter, Finset.mem_union, fin5_far_iff]
    tauto
  have hfree (j : Fin 5) : ((Finset.univ \ B).filter (fun v => bag v = j)).card = bagCap j - cnt j := by
    have hsub : B.filter (fun v => bag v = j) ⊆ Finset.univ.filter (fun v => bag v = j) :=
      Finset.filter_subset_filter _ (Finset.subset_univ B)
    have heq : (Finset.univ \ B).filter (fun v => bag v = j) =
        Finset.univ.filter (fun v => bag v = j) \ B.filter (fun v => bag v = j) := by
      ext v; simp; tauto
    rw [heq, Finset.card_sdiff_of_subset hsub, card_bag j]
  have hbd (i : Fin 5) :
      (boundary B i).card = (bagCap (i + 1) - cnt (i + 1)) + (bagCap (i + 4) - cnt (i + 4)) := by
    have hdisj : Disjoint ((Finset.univ \ B).filter (fun v => bag v = i + 1))
        ((Finset.univ \ B).filter (fun v => bag v = i + 4)) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => fin5_add1_ne_add4 i (h1.symm.trans h2)
    rw [← hfree (i + 1), ← hfree (i + 4), ← Finset.card_union_of_disjoint hdisj]
    congr 1; ext v
    simp only [boundary, Finset.mem_filter, Finset.mem_union, fin5_near_iff]
    tauto
  have hcut := bag_counts_cut (cnt 0) (cnt 1) (cnt 2) (cnt 3) (cnt 4)
    (hle 0) (hle 1) (hle 2) (hle 3) (hle 4) hsum
  rcases hcut with h | h | h | h | h
  · exact ⟨0, by simpa [leftSide, cnt, hright, hbd, bagCap] using h⟩
  · exact ⟨1, by simpa [leftSide, cnt, hright, hbd, bagCap] using h⟩
  · exact ⟨2, by simpa [leftSide, cnt, hright, hbd, bagCap] using h⟩
  · exact ⟨3, by simpa [leftSide, cnt, hright, hbd, bagCap] using h⟩
  · exact ⟨4, by simpa [leftSide, cnt, hright, hbd, bagCap] using h⟩

set_option maxHeartbeats 800000 in
theorem base_no_subdivision : ¬ ContainsSubdivision (completeGraph (Fin 7)) baseGraph := by
  rintro ⟨f, P, M⟩
  let B := Finset.univ.image f
  have hcard : B.card = 7 := by
    dsimp only [B]
    rw [Finset.card_image_of_injective _ M.injective, Finset.card_fin]
  have hB (x) : x ∈ B ↔ x ∈ Set.range f := by
    dsimp only [B]
    constructor
    · intro hx; obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx; exact ⟨a, rfl⟩
    · rintro ⟨a, rfl⟩; exact Finset.mem_image_of_mem f (Finset.mem_univ a)
  obtain ⟨i, hi⟩ := cut_exists B hcard
  let E := (leftSide B i) ×ˢ (rightSide B i)
  have bound := cut_bound M E (boundary B i) (by
    rintro ⟨a,b⟩ he
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp he
    exact ⟨(hB a).mp (Finset.mem_filter.mp ha).1, (hB b).mp (Finset.mem_filter.mp hb).1⟩)
    (by
      rintro ⟨a,b⟩ he hr
      have ha := (Finset.mem_filter.mp (Finset.mem_product.mp he).1).2
      exact (Finset.mem_filter.mp (Finset.mem_product.mp hr).2).2.1 ha)
    (by
      intro a b h he
      obtain ⟨hl,hr⟩ := Finset.mem_product.mp he
      have ha := (Finset.mem_filter.mp hl).2
      obtain ⟨hb,hfar⟩ := (Finset.mem_filter.mp hr).2
      obtain ⟨x,hx,hn⟩ := walk_exit (P a b h) i ha hb
      have hself : ∀ j : Fin 5, near j j = false := fin5_near_self
      have hint := internal_of_mem (P a b h) hx (by
        rintro rfl
        simp [ha, hself] at hn) (by rintro rfl; simp [hfar] at hn)
      have hfree := M.internal_avoid _ _ _ _ hint
      exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
        ⟨Finset.mem_univ _, fun hmem => hfree ((hB x).mp hmem)⟩, hn⟩, hint⟩)
  rw [Finset.card_product] at bound
  exact (Nat.not_lt_of_ge bound) hi


end CatlinBaseProof
