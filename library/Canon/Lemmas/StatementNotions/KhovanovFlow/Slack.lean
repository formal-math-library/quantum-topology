/-
The half-spaces of a permutohedron.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The half-spaces of a permutohedron

The permutohedron on a finite set `S` of coordinates is the set of the points for which the
coordinates in every subset `T` of `S` add up to at least `1 + ⋯ + |T|`, with equality for `S`. This
file is about the differences of the two sides, the slacks: where the slack of `B` is zero, the
coordinates in `B` make up a point of the permutohedron on `B`, and the others, lowered by the
number of elements of `B`, a point of the permutohedron on the rest of `S`.

## Main definitions

* `StatementNotions.KhovanovFlow.slack p T`: the slack of `T` at the point `p`.
* `StatementNotions.KhovanovFlow.IsPermutohedral p S`: the coordinates of `p` in `S` are those of a
  point of the permutohedron on `S`.

## Main results

* `StatementNotions.KhovanovFlow.IsPermutohedral.one_le_slack`: where the slack of `B` is zero, a set
  that is not comparable with `B` has slack at least one.
* `StatementNotions.KhovanovFlow.IsPermutohedral.upper`, `IsPermutohedral.lower`: a point with a slack
  equal to zero is made up of two points of smaller permutohedra.
-/

open Finset

namespace StatementNotions.KhovanovFlow

variable {ι : Type*} {p q : ι → ℝ} {B S T U : Finset ι}

/-- The amount by which the coordinates of `p` in `T` exceed `1 + 2 + ⋯ + |T|`. -/
noncomputable def slack (p : ι → ℝ) (T : Finset ι) : ℝ :=
  ∑ i ∈ T, p i - T.card * (T.card + 1) / 2

/-- The coordinates of `p` in `S` are those of a point of the permutohedron on `S`. -/
structure IsPermutohedral (p : ι → ℝ) (S : Finset ι) : Prop where
  slack_self : slack p S = 0
  slack_nonneg : ∀ T ⊆ S, 0 ≤ slack p T

/-- The point `p` is near the face of the permutohedron on `S` where the slack of `B` is zero: the
coordinates outside `B` are larger than those in `B`, and the sets that are not comparable with `B`
have a large slack. -/
structure IsNearFace (p : ι → ℝ) (S B : Finset ι) : Prop where
  half_le_sub : ∀ c ∈ S, c ∉ B → ∀ t ∈ B, 1 / 2 ≤ p c - p t
  half_le_slack : ∀ T ⊆ S, ¬ T ⊆ B → ¬ B ⊆ T → 1 / 2 ≤ slack p T

theorem slack_empty (p : ι → ℝ) : slack p ∅ = 0 := by
  simp [slack]

theorem slack_congr (h : ∀ i ∈ T, p i = q i) : slack p T = slack q T := by
  rw [slack, slack, sum_congr rfl h]

namespace IsPermutohedral

theorem congr (hp : IsPermutohedral p S) (h : ∀ i ∈ S, p i = q i) : IsPermutohedral q S where
  slack_self := (slack_congr h).symm.trans hp.slack_self
  slack_nonneg T hT := (hp.slack_nonneg T hT).trans_eq (slack_congr fun i hi => h i (hT hi))

/-- Where the slack of `B` is zero, the coordinates in `B` are those of a point of the permutohedron
on `B`. -/
theorem lower (hp : IsPermutohedral p S) (hB : B ⊆ S) (h : slack p B = 0) : IsPermutohedral p B :=
  ⟨h, fun T hT => hp.slack_nonneg T (hT.trans hB)⟩

end IsPermutohedral

variable [DecidableEq ι]

theorem slack_union_add_slack_inter (p : ι → ℝ) (T U : Finset ι) :
    slack p (T ∪ U) + slack p (T ∩ U) + (T \ U).card * (U \ T).card = slack p T + slack p U := by
  have h₁ : ((T \ U).card + (T ∩ U).card : ℝ) = T.card := by
    exact_mod_cast card_sdiff_add_card_inter T U
  have h₂ : ((U \ T).card + (T ∩ U).card : ℝ) = U.card := by
    rw [inter_comm]
    exact_mod_cast card_sdiff_add_card_inter U T
  have h₃ : ((T ∪ U).card + (T ∩ U).card : ℝ) = T.card + U.card := by
    exact_mod_cast card_union_add_card_inter T U
  have h₄ := sum_union_inter (s₁ := T) (s₂ := U) (f := p)
  rw [← h₁, ← h₂] at h₃
  unfold slack
  rw [← h₁, ← h₂, eq_sub_of_add_eq h₃]
  linear_combination h₄

/-- The slack of a set at the point whose coordinates are lowered by `|B|`. -/
theorem slack_sub_card (p : ι → ℝ) (h : Disjoint B T) :
    slack (fun i => p i - B.card) T = slack p (B ∪ T) - slack p B := by
  simp only [slack, sum_sub_distrib, sum_union h, card_union_of_disjoint h, sum_const, nsmul_eq_mul,
    Nat.cast_add]
  ring

namespace IsPermutohedral

/-- Where the slack of `B` is zero, the coordinates outside `B`, lowered by `|B|`, are those of a
point of the permutohedron on the rest of `S`. -/
theorem upper (hp : IsPermutohedral p S) (hB : B ⊆ S) (h : slack p B = 0) :
    IsPermutohedral (fun i => p i - B.card) (S \ B) where
  slack_self := by
    rw [slack_sub_card p disjoint_sdiff, union_sdiff_of_subset hB, hp.slack_self, h, sub_zero]
  slack_nonneg T hT := by
    rw [slack_sub_card p (disjoint_sdiff.mono_right hT), h, sub_zero]
    exact hp.slack_nonneg _ (union_subset hB (hT.trans sdiff_subset))

/-- Where the slack of `B` is zero, the sets that are not comparable with `B` have slack at least
one. -/
theorem one_le_slack (hp : IsPermutohedral p S) (hB : B ⊆ S) (h : slack p B = 0) (hT : T ⊆ S)
    (h₁ : ¬ T ⊆ B) (h₂ : ¬ B ⊆ T) : 1 ≤ slack p T := by
  have h₃ := slack_union_add_slack_inter p T B
  have h₄ := hp.slack_nonneg _ (union_subset hT hB)
  have h₅ := hp.slack_nonneg _ (inter_subset_left.trans hT : T ∩ B ⊆ S)
  have h₆ : (1 : ℝ) ≤ (T \ B).card := by
    exact_mod_cast card_pos.mpr (sdiff_nonempty.mpr h₁)
  have h₇ : (1 : ℝ) ≤ (B \ T).card := by
    exact_mod_cast card_pos.mpr (sdiff_nonempty.mpr h₂)
  nlinarith

/-- Where the slack of `B` is zero, the coordinates outside `B` are larger than those in `B`, by at
least one. -/
theorem add_one_le (hp : IsPermutohedral p S) (hB : B ⊆ S) (h : slack p B = 0) {c t : ι}
    (hcS : c ∈ S) (hcB : c ∉ B) (ht : t ∈ B) : p t + 1 ≤ p c := by
  have h₁ := hp.slack_nonneg _ (insert_subset hcS hB)
  have h₂ := hp.slack_nonneg _ ((erase_subset t B).trans hB)
  have h₃ := sum_erase_add B p ht
  have h₄ : ((B.erase t).card : ℝ) + 1 = B.card := by exact_mod_cast card_erase_add_one ht
  unfold slack at h h₁ h₂
  rw [sum_insert hcB, card_insert_of_notMem hcB] at h₁
  push_cast at h₁
  rw [← h₄] at h h₁
  linarith

theorem isNearFace (hp : IsPermutohedral p S) (hB : B ⊆ S) (h : slack p B = 0) :
    IsNearFace p S B where
  half_le_sub c hc hcB t ht := by linarith [hp.add_one_le hB h hc hcB ht]
  half_le_slack T hT h₁ h₂ := by linarith [hp.one_le_slack hB h hT h₁ h₂]

/-- Induction over the faces of permutohedra. -/
theorem induction {motive : ∀ (p : ι → ℝ) (S : Finset ι), IsPermutohedral p S → Prop}
    (interior : ∀ p S (hp : IsPermutohedral p S),
      (∀ T ⊂ S, T.Nonempty → 0 < slack p T) → motive p S hp)
    (face : ∀ p S B (hp : IsPermutohedral p S) (hB : B ⊂ S) (h0 : slack p B = 0), B.Nonempty →
      motive p B (hp.lower hB.subset h0) →
        motive (fun i => p i - B.card) (S \ B) (hp.upper hB.subset h0) → motive p S hp)
    (hp : IsPermutohedral p S) : motive p S hp := by
  induction S using Finset.strongInduction generalizing p with
  | H S ih =>
    by_cases h : ∀ T ⊂ S, T.Nonempty → 0 < slack p T
    · exact interior p S hp h
    · push Not at h
      obtain ⟨B, hB, hne, h⟩ := h
      have h0 := le_antisymm h (hp.slack_nonneg B hB.subset)
      exact face p S B hp hB h0 hne (ih B hB (hp.lower hB.subset h0))
        (ih (S \ B) (sdiff_ssubset hB.subset hne) (hp.upper hB.subset h0))

end IsPermutohedral

end StatementNotions.KhovanovFlow
