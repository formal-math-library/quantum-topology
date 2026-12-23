/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.StateSum.Graded.FaceSum
import Canon.Lemmas.StateSum.Graded.Moves

/-!
# The identities of the moves for degrees on five vertices

For degrees `H i j` of the pairs of five vertices that multiply along increasing triples, the
weights of a finite family of graded labels satisfy the identities of the two elementary moves,
when the weight of an outer edge vanishes off its degree and that of an inner edge is the
dimension on its degree.

* `StateSum.Graded.isTwoThreeOn`, `StateSum.Graded.isOneFourOn`: the two identities.
-/

open CategoryTheory MonoidalCategory TensorCat TensorNetwork

universe u v w w' z z₀

namespace StateSum.Graded

variable {k : Type w} [Field k] {G : Type w'} [Group G] [DecidableEq G] {J : Type z} [Fintype J]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
  {γ : Grading G C} {deg : J → G} {S : J → C} (hS : IsLabelFamily k γ deg S)
  {I₀ : Type z₀} [Fintype I₀]
  (B : ∀ a b c : J, I₀ → (S b ⟶ S a ⊗ S c)) (B' : ∀ a b c : J, I₀ → (S a ⊗ S c ⟶ S b))
  (hB : ∀ a b c : J,
    IsDualPair (tracePairing (scalarTraceForm k) (S b) (S a ⊗ S c)) (B a b c) (B' a b c))
  {de : Fin 5 → Fin 5 → J → k} {H : Fin 5 → Fin 5 → G}

include hS

/-- The identity of the two-to-three move for flat degrees. -/
theorem isTwoThreeOn (hflat : ∀ i j l, i < j → j < l → H i l = H j l * H i j)
    (hcov : Covers γ deg S (H 1 3)) (hold : ∀ i j a, i < j → de i j a ≠ 0 → deg a = H i j)
    (hnew : ∀ a, de 1 3 a =
      if deg a = H 1 3 then (categoryLabelModel (scalarTraceForm k) S B B' hB).d a else 0) :
    IsTwoThreeOn de (categoryLabelModel (scalarTraceForm k) S B B' hB).gp := by
  intro e01 e02 e03 e04 e12 e14 e23 e24 e34 s012 s014 s023 s034 s124 s234 _ _ _ _ h12 _ h23 _ _
  have hg : H 1 3 = deg e23 * deg e12 := by
    rw [hold 1 2 e12 (by decide) h12, hold 2 3 e23 (by decide) h23]
    exact hflat 1 2 3 (by decide) (by decide)
  rw [twoThree hS B B' hB hg hcov s012 s014 s023 s034 s124 s234, fibre, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hnew]
  split_ifs <;> simp

/-- The identity of the one-to-four move for flat degrees; the factor is the dimension of the
neutral component. -/
theorem isOneFourOn [IsAdditiveSpherical k C] (hγ : γ.IsGFusion k)
    (hflat : ∀ i j l, i < j → j < l → H i l = H j l * H i j)
    (c01 : Covers γ deg S (H 0 1)) (c1 : Covers γ deg S 1)
    (c : ∀ j, 1 < j → Covers γ deg S (H 1 j))
    (hold : ∀ i j a, i < j → de i j a ≠ 0 → deg a = H i j)
    (hnew : ∀ i j a, i < j → i = 1 ∨ j = 1 → de i j a =
      if deg a = H i j then (categoryLabelModel (scalarTraceForm k) S B B' hB).d a else 0) :
    IsOneFourOn de (categoryLabelModel (scalarTraceForm k) S B B' hB).gp
      (categoryLabelModel (scalarTraceForm k) S B B' hB).gn
      (∑ j ∈ fibre deg 1, (categoryLabelModel (scalarTraceForm k) S B B' hB).d j ^ 2) := by
  intro e02 e03 e04 e23 e24 e34 s023 s024 s034 s234 h02 _ _ h23 h24 _
  rw [← oneFour hS B B' hγ hB (g12 := H 1 2) (g13 := H 1 3) (g14 := H 1 4) (h := H 0 1)
    (by rw [hold 0 2 e02 (by decide) h02, hflat 0 1 2 (by decide) (by decide)])
    (by rw [hold 2 3 e23 (by decide) h23]; exact hflat 1 2 3 (by decide) (by decide))
    (by rw [hold 2 4 e24 (by decide) h24]; exact hflat 1 2 4 (by decide) (by decide))
    c01 (c 2 (by decide)) (c 3 (by decide)) (c 4 (by decide)) c1 s023 s024 s034 s234]
  simp only [fibre, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hnew 0 1 a (by decide) (Or.inr rfl)]
  by_cases ha : deg a = H 0 1
  swap
  · simp [ha]
  simp only [if_pos ha]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [hnew 1 2 b (by decide) (Or.inl rfl)]
  by_cases hb : deg b = H 1 2
  swap
  · simp [hb]
  simp only [if_pos hb]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [hnew 1 3 f (by decide) (Or.inl rfl)]
  by_cases hf : deg f = H 1 3
  swap
  · simp [hf]
  simp only [if_pos hf]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [hnew 1 4 g (by decide) (Or.inl rfl)]
  by_cases hg : deg g = H 1 4 <;> simp [hg]

end StateSum.Graded
