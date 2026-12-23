/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.EndCount

/-!
# End counts against state sums

For a stated tangle with states `±1` the state sum over a set is at most the end count over it,
with equality exactly when no end with the state `-` lies over the set; both are additive for
stacks and for finite unions of pairwise disjoint sets.

## Main statements

* `Skein.StatedTangle.stateSum_le_endCount`: the state sum is at most the end count.
* `Skein.StatedTangle.exists_mem_neg_of_stateSum_lt_endCount`: if it is smaller, an end with the
  state `-` lies over the set.
* `Skein.StatedTangle.endCount_stack`: the end counts of a stack.
* `Skein.StatedTangle.stateSum_univ_eq_sum`: additivity of the state sum.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {X : Set S}

/-- The number of ends of two systems of rectangles put side by side is the sum of the two
numbers. -/
theorem paramEndCount_append {M : Type*} {m m' : ℕ} (a : Fin m → ℝ × ℝ → M × ℝ)
    (a' : Fin m' → ℝ × ℝ → M × ℝ) (C : Set M) :
    paramEndCount (Fin.append a a') C = paramEndCount a C + paramEndCount a' C := by
  classical
  unfold paramEndCount
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type, Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]

/-- The sum of the labels over a union of finitely many pairwise disjoint sets is the sum of
the sums over these sets. -/
theorem paramStateSum_iUnion {M ι : Type*} [Fintype ι] {m : ℕ} (a : Fin m → ℝ × ℝ → M × ℝ)
    (σ : Fin m → Bool → ℤˣ) {C : ι → Set M} (hC : Pairwise (Disjoint on C)) :
    paramStateSum a σ (⋃ i, C i) = ∑ i, paramStateSum a σ (C i) := by
  classical
  unfold paramStateSum
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases he : (a e.1 (endParam e.2, 0)).1 ∈ ⋃ i, C i
  · obtain ⟨i₀, hi₀⟩ := mem_iUnion.1 he
    rw [if_pos he, Finset.sum_eq_single i₀ (fun i _ hi => if_neg fun hi' =>
      disjoint_left.1 (hC hi) hi' hi₀) fun h => absurd (Finset.mem_univ _) h, if_pos hi₀]
  · rw [if_neg he]
    exact (Finset.sum_eq_zero fun i _ => if_neg fun hi => he (mem_iUnion.2 ⟨i, hi⟩)).symm

variable [T2Space S]

/-- **The state sum is at most the end count**: every end has the state `+` or `-`. -/
theorem StatedTangle.stateSum_le_endCount (T : StatedTangle I X ℤˣ) (C : Set S) :
    T.stateSum C ≤ T.endCount C := by
  classical
  obtain ⟨n, m, c, a, σ, hpar, hB, he⟩ := T.2
  rw [T.stateSum_eq hpar he, T.endCount_eq hpar hB]
  unfold paramStateSum paramEndCount
  rw [Nat.cast_sum]
  refine Finset.sum_le_sum fun e _ => ?_
  rcases Int.units_eq_one_or (σ e.1 e.2) with h1 | h1 <;> rw [h1] <;> split_ifs <;> simp

/-- **A state sum smaller than the end count shows an end with the state `-`** over the set. -/
theorem StatedTangle.exists_mem_neg_of_stateSum_lt_endCount (T : StatedTangle I X ℤˣ)
    {C : Set S} (h : T.stateSum C < T.endCount C) : ∃ q ∈ T.1.2 (-1), q.1 ∈ C := by
  classical
  obtain ⟨n, m, c, a, σ, hpar, hB, he⟩ := T.2
  rw [T.stateSum_eq hpar he, T.endCount_eq hpar hB] at h
  by_contra hne
  have hne : ∀ q ∈ T.1.2 (-1), q.1 ∉ C := fun q hq hqC => hne ⟨q, hq, hqC⟩
  refine absurd h (not_lt.2 (le_of_eq ?_))
  unfold paramStateSum paramEndCount
  rw [Nat.cast_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases hC : (a e.1 (endParam e.2, 0)).1 ∈ C
  · have hσ : σ e.1 e.2 = 1 := by
      rcases Int.units_eq_one_or (σ e.1 e.2) with h1 | h1
      · exact h1
      · refine absurd hC (hne _ ?_)
        rw [he]
        exact mem_bandEnds_iff.2 ⟨e, h1, 0, ⟨by norm_num, by norm_num⟩, rfl⟩
    rw [if_pos hC, if_pos hC, hσ]
    simp
  · rw [if_neg hC, if_neg hC]
    simp

/-- **The end counts of a stack are the sums of the end counts of the two tangles.** -/
theorem StatedTangle.endCount_stack {L : Type*} (T₁ T₂ : StatedTangle I X L) (C : Set S) :
    (T₁.stack T₂).endCount C = T₁.endCount C + T₂.endCount C := by
  obtain ⟨n₁, m₁, c₁, a₁, σ₁, ht₁, hB₁, -⟩ := T₁.2
  obtain ⟨n₂, m₂, c₂, a₂, σ₂, ht₂, hB₂, -⟩ := T₂.2
  have hpar := TangleStack.isTangleParam_layers ht₁ ht₂ Height.contDiff_up Height.deriv_up_pos
    Height.contDiff_down Height.deriv_down_pos fun p _ q _ => Height.up_ne_down p.2 q.2
  have hB : (T₁.stack T₂).1.1 =
      bandSystemSet (Fin.append (fun i => Prod.map (id : S → S) Height.up ∘ c₁ i)
          (fun i => Prod.map (id : S → S) Height.down ∘ c₂ i))
        (Fin.append (fun j => Prod.map (id : S → S) Height.up ∘ a₁ j)
          (fun j => Prod.map (id : S → S) Height.down ∘ a₂ j)) := by
    rw [TangleStack.bandSystemSet_append, TangleStack.bandSystemSet_comp,
      TangleStack.bandSystemSet_comp, ← hB₁, ← hB₂]
    rfl
  rw [StatedTangle.endCount_eq _ hpar hB, paramEndCount_append, T₁.endCount_eq ht₁ hB₁,
    T₂.endCount_eq ht₂ hB₂]
  rfl

/-- **Additivity of the state sum**: for finitely many pairwise disjoint sets that cover the
end locus, the sum of the states of all the ends of a stated tangle is the sum of its state
sums over these sets. -/
theorem StatedTangle.stateSum_univ_eq_sum {ι : Type*} [Fintype ι] (T : StatedTangle I X ℤˣ)
    {C : ι → Set S} (hC : Pairwise (Disjoint on C)) (hX : X ⊆ ⋃ i, C i) :
    T.stateSum univ = ∑ i, T.stateSum (C i) := by
  classical
  obtain ⟨n, m, c, a, σ, hpar, hB, he⟩ := T.2
  simp only [T.stateSum_eq hpar he]
  rw [← paramStateSum_iUnion a σ hC]
  unfold paramStateSum
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [if_pos (mem_univ _), if_pos (hX (hpar.end_mem e))]

end Skein
