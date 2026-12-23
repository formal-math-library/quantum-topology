import Canon.Lemmas.LowRank.Data
import Mathlib.Data.ZMod.Basic

/-!
# The standard fusion rules of rank at most five are pairwise inequivalent

The classification of the modular categories of rank at most five finds twelve fusion rules:
those of the cyclic groups of order `2` to `5` and of the Klein four-group, of `SU(2)` at the
levels `2` and `4`, of the integer spins of `SU(2)` at the levels `3`, `5`, `7`, `9`, and of the
objects of `SU(3)` at level `4` with weights in the root lattice.  No two of them differ by a
bijection of the labels.  This is read off three numbers that such a bijection preserves: the
number of labels, the number of invertible labels and the number of self-dual labels, the last
two being written in terms of the rule alone.

* `ModularData.ruleSignature`: the number of labels of a fusion rule, the number of labels
  whose product with every label is a single label, and the number of labels `x` such that a
  unit of the rule occurs in `x x`.
* `ModularData.FusionRuleEquiv.ruleSignature_eq`: equivalent fusion rules have the same
  signature.
* `ModularData.ruleSignature_groupRule_zmod_two`, … : the signatures of the twelve rules, which
  are pairwise different.
-/

namespace ModularData

open Finset

/-- Three numbers attached to a fusion rule on a finite set of labels, which a bijection of the
labels preserves: the number of labels; the number of labels `x` whose product with every label
`y` is a single label, `∑ z, N x y z = 1`, which for the rule of a fusion category are the
invertible labels; and the number of labels `x` such that the product of `x` with itself
contains a label `u` that is a unit of the rule, `N u y z = 1` for `y = z` and `0` otherwise,
which for the rule of a fusion category are the self-dual labels. -/
def ruleSignature {I : Type*} [Fintype I] [DecidableEq I] (N : I → I → I → ℕ) : ℕ × ℕ × ℕ :=
  (Fintype.card I, Fintype.card {x : I // ∀ y, ∑ z, N x y z = 1},
    Fintype.card {x : I // ∃ u, (∀ y z, N u y z = if y = z then 1 else 0) ∧ N x x u ≠ 0})

/-- Equivalent fusion rules have the same signature. -/
theorem FusionRuleEquiv.ruleSignature_eq {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    [DecidableEq J] {N : I → I → I → ℕ} {M : J → J → J → ℕ} (h : FusionRuleEquiv N M) :
    ruleSignature N = ruleSignature M := by
  obtain ⟨e, he⟩ := h
  have h1 : ∀ x, (∀ y, ∑ z, N x y z = 1) ↔ ∀ y, ∑ z, M (e x) y z = 1 := fun x => by
    rw [← e.forall_congr_right]
    refine forall_congr' fun y => ?_
    rw [← e.sum_comp fun z => M (e x) (e y) z]
    simp only [he]
  have h2 : ∀ u, (∀ y z, N u y z = if y = z then 1 else 0) ↔
      ∀ y z, M (e u) y z = if y = z then 1 else 0 := fun u => by
    rw [← e.forall_congr_right]
    refine forall_congr' fun y => ?_
    rw [← e.forall_congr_right]
    refine forall_congr' fun z => ?_
    rw [he]
    simp only [e.apply_eq_iff_eq]
  have h3 : ∀ x, (∃ u, (∀ y z, N u y z = if y = z then 1 else 0) ∧ N x x u ≠ 0) ↔
      ∃ u, (∀ y z, M u y z = if y = z then 1 else 0) ∧ M (e x) (e x) u ≠ 0 := fun x => by
    rw [← e.exists_congr_right]
    refine exists_congr fun u => ?_
    rw [h2 u, he]
  unfold ruleSignature
  exact Prod.ext (Fintype.card_congr e) (Prod.ext (Fintype.card_congr (e.subtypeEquiv h1))
    (Fintype.card_congr (e.subtypeEquiv h3)))

/-- The signature of the fusion rule of the group of order `2`. -/
theorem ruleSignature_groupRule_zmod_two : ruleSignature (groupRule (ZMod 2)) = (2, 2, 2) := by
  decide

/-- The signature of the fusion rule of the integer spins of `SU(2)` at level `3`. -/
theorem ruleSignature_psu2Rule_one : ruleSignature (psu2Rule 1) = (2, 1, 2) := by
  decide

/-- The signature of the fusion rule of the group of order `3`. -/
theorem ruleSignature_groupRule_zmod_three : ruleSignature (groupRule (ZMod 3)) = (3, 3, 1) := by
  decide

/-- The signature of the fusion rule of `SU(2)` at level `2`. -/
theorem ruleSignature_su2Rule_two : ruleSignature (su2Rule 2) = (3, 2, 3) := by
  decide

/-- The signature of the fusion rule of the integer spins of `SU(2)` at level `5`. -/
theorem ruleSignature_psu2Rule_two : ruleSignature (psu2Rule 2) = (3, 1, 3) := by
  decide

/-- The signature of the fusion rule of the cyclic group of order `4`. -/
theorem ruleSignature_groupRule_zmod_four : ruleSignature (groupRule (ZMod 4)) = (4, 4, 2) := by
  decide

/-- The signature of the fusion rule of the Klein four-group. -/
theorem ruleSignature_groupRule_zmod_two_prod :
    ruleSignature (groupRule (ZMod 2 × ZMod 2)) = (4, 4, 4) := by
  decide

/-- The signature of the fusion rule of the integer spins of `SU(2)` at level `7`. -/
theorem ruleSignature_psu2Rule_three : ruleSignature (psu2Rule 3) = (4, 1, 4) := by
  decide

/-- The signature of the fusion rule of the group of order `5`. -/
theorem ruleSignature_groupRule_zmod_five : ruleSignature (groupRule (ZMod 5)) = (5, 5, 1) := by
  decide

/-- The signature of the fusion rule of `SU(2)` at level `4`. -/
theorem ruleSignature_su2Rule_four : ruleSignature (su2Rule 4) = (5, 2, 5) := by
  decide

/-- The signature of the fusion rule of the integer spins of `SU(2)` at level `9`. -/
theorem ruleSignature_psu2Rule_four : ruleSignature (psu2Rule 4) = (5, 1, 5) := by
  decide

/-- The signature of the fusion rule of the objects of `SU(3)` at level `4` with weights in the
root lattice. -/
theorem ruleSignature_psu3FourRule : ruleSignature psu3FourRule = (5, 1, 3) := by
  decide

end ModularData
