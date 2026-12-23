import Canon.Lemmas.LowRank.RulesDistinct
import Canon.Lemmas.LowRank.Invertible

/-!
# Telling the standard fusion rules apart by invertible and self-dual labels

A fusion rule is standard when it is equivalent to one of the twelve rules of the
classification of the prime modular categories of rank at most five.  For the rule of modular
data the signature `ModularData.ruleSignature` counts the labels, the invertible labels and the
self-dual labels, and these three numbers determine which of the twelve rules a standard rule
is.

* `ModularData.IsStandardRule`: the rule is equivalent to one of the twelve rules.
* `ModularData.IsCongruenceData.ruleSignature_eq`: the signature of the rule of modular data is
  the number of labels, of invertible labels and of self-dual labels.
* `ModularData.IsStandardRule.fusionRuleEquiv_of_ruleSignature_eq`: a standard rule is
  identified by its signature.
* `ModularData.IsCongruenceData.fusionRuleEquiv_psu2Rule_one_of_isStandardRule`, … : the twelve
  rules, each singled out among the standard rules of its rank by the existence or the absence
  of labels that are invertible, not invertible, or not self-dual.
-/

namespace ModularData

open Finset

/-- A fusion rule is standard when a bijection of the labels carries it to one of the twelve
rules of the classification in rank at most five: the integer spins of `SU(2)` at level `3`,
the group of order `2`, the group of order `3`, `SU(2)` at level `2`, the integer spins of
`SU(2)` at level `5`, the cyclic group of order `4`, the Klein four-group, the integer spins of
`SU(2)` at level `7`, the group of order `5`, `SU(2)` at level `4`, the integer spins of `SU(2)`
at level `9`, and the objects of `SU(3)` at level `4` with weights in the root lattice. -/
def IsStandardRule {I : Type*} (N : I → I → I → ℕ) : Prop :=
  FusionRuleEquiv N (psu2Rule 1) ∨ FusionRuleEquiv N (groupRule (ZMod 2)) ∨
  FusionRuleEquiv N (groupRule (ZMod 3)) ∨ FusionRuleEquiv N (su2Rule 2) ∨
  FusionRuleEquiv N (psu2Rule 2) ∨ FusionRuleEquiv N (groupRule (ZMod 4)) ∨
  FusionRuleEquiv N (groupRule (ZMod 2 × ZMod 2)) ∨ FusionRuleEquiv N (psu2Rule 3) ∨
  FusionRuleEquiv N (groupRule (ZMod 5)) ∨ FusionRuleEquiv N (su2Rule 4) ∨
  FusionRuleEquiv N (psu2Rule 4) ∨ FusionRuleEquiv N psu3FourRule

/-- A standard rule is identified by its signature `(c, i, s)`: the number of labels, of
invertible labels and of self-dual labels. -/
theorem IsStandardRule.fusionRuleEquiv_of_ruleSignature_eq {I : Type*} [Fintype I]
    [DecidableEq I] {N : I → I → I → ℕ} (hN : IsStandardRule N) {c i s : ℕ}
    (hsig : ruleSignature N = (c, i, s)) :
    (c = 2 → i < 2 → FusionRuleEquiv N (psu2Rule 1)) ∧
    (c = 2 → i = 2 → FusionRuleEquiv N (groupRule (ZMod 2))) ∧
    (c = 3 → i = 3 → FusionRuleEquiv N (groupRule (ZMod 3))) ∧
    (c = 3 → 2 ≤ i → i < 3 → FusionRuleEquiv N (su2Rule 2)) ∧
    (c = 3 → i ≤ 1 → FusionRuleEquiv N (psu2Rule 2)) ∧
    (c = 4 → i = 4 → s < 4 → FusionRuleEquiv N (groupRule (ZMod 4))) ∧
    (c = 4 → i = 4 → s = 4 → FusionRuleEquiv N (groupRule (ZMod 2 × ZMod 2))) ∧
    (c = 4 → i < 4 → FusionRuleEquiv N (psu2Rule 3)) ∧
    (c = 5 → i = 5 → FusionRuleEquiv N (groupRule (ZMod 5))) ∧
    (c = 5 → 2 ≤ i → i < 5 → FusionRuleEquiv N (su2Rule 4)) ∧
    (c = 5 → i ≤ 1 → s = 5 → FusionRuleEquiv N (psu2Rule 4)) ∧
    (c = 5 → i < 5 → s < 5 → FusionRuleEquiv N psu3FourRule) := by
  have key : ∀ {J : Type} [Fintype J] [DecidableEq J] {R : J → J → J → ℕ} {c' i' s' : ℕ},
      FusionRuleEquiv N R → ruleSignature R = (c', i', s') → c = c' ∧ i = i' ∧ s = s' := by
    intro J _ _ R c' i' s' h hR
    have h1 := h.ruleSignature_eq
    rw [hsig, hR] at h1
    simpa using h1
  rcases hN with h | h | h | h | h | h | h | h | h | h | h | h
  · obtain ⟨rfl, rfl, rfl⟩ := key h ruleSignature_psu2Rule_one
    refine ⟨fun _ _ => h, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> omega
  · obtain ⟨rfl, rfl, rfl⟩ := key h ruleSignature_groupRule_zmod_two
    refine ⟨?_, fun _ _ => h, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> omega
  · obtain ⟨rfl, rfl, rfl⟩ := key h ruleSignature_groupRule_zmod_three
    refine ⟨?_, ?_, fun _ _ => h, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> omega
  · obtain ⟨rfl, rfl, rfl⟩ := key h ruleSignature_su2Rule_two
    refine ⟨?_, ?_, ?_, fun _ _ _ => h, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> omega
  · obtain ⟨rfl, rfl, rfl⟩ := key h ruleSignature_psu2Rule_two
    refine ⟨?_, ?_, ?_, ?_, fun _ _ => h, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> omega
  · obtain ⟨rfl, rfl, rfl⟩ := key h ruleSignature_groupRule_zmod_four
    refine ⟨?_, ?_, ?_, ?_, ?_, fun _ _ _ => h, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> omega
  · obtain ⟨rfl, rfl, rfl⟩ := key h ruleSignature_groupRule_zmod_two_prod
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun _ _ _ => h, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> omega
  · obtain ⟨rfl, rfl, rfl⟩ := key h ruleSignature_psu2Rule_three
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ _ => h, ?_, ?_, ?_, ?_⟩ <;> intros <;> omega
  · obtain ⟨rfl, rfl, rfl⟩ := key h ruleSignature_groupRule_zmod_five
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ _ => h, ?_, ?_, ?_⟩ <;> intros <;> omega
  · obtain ⟨rfl, rfl, rfl⟩ := key h ruleSignature_su2Rule_four
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ _ _ => h, ?_, ?_⟩ <;> intros <;> omega
  · obtain ⟨rfl, rfl, rfl⟩ := key h ruleSignature_psu2Rule_four
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ _ _ => h, ?_⟩ <;> intros <;> omega
  · obtain ⟨rfl, rfl, rfl⟩ := key h ruleSignature_psu3FourRule
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ _ _ => h⟩ <;> intros <;> omega

namespace IsCongruenceData

variable {I : Type*} [Fintype I] [DecidableEq I] {N : I → I → I → ℕ} {dual : I → I} {one : I}
  {S : Matrix I I ℂ} {d θ : I → ℂ} {D γ : ℂ}

/-- A label is invertible if and only if its product with every label is a single label. -/
theorem forall_sum_eq_one_iff (h : IsCongruenceData N dual one S d θ D γ) (x : I) :
    (∀ y, ∑ z, N x y z = 1) ↔ IsInvertibleLabel N dual one x := by
  constructor
  · intro hx z hz
    have h1 := hx (dual x)
    rw [← add_sum_erase univ _ (mem_univ one), h.pre.hN1] at h1
    have h2 : ∑ w ∈ univ.erase one, N x (dual x) w = 0 := by omega
    exact (sum_eq_zero_iff.mp h2) z (mem_erase.mpr ⟨hz, mem_univ z⟩)
  · intro hx y
    simp only [h.N_eq_ite_of_isInvertibleLabel hx y, sum_ite_eq', mem_univ, if_true]

/-- The unit label is the only unit of the fusion rule. -/
theorem forall_N_eq_ite_iff (h : IsCongruenceData N dual one S d θ D γ) (u : I) :
    (∀ y z, N u y z = if y = z then 1 else 0) ↔ u = one := by
  constructor
  · intro hu
    have h1 := hu one u
    rw [h.N_one_right, if_pos rfl] at h1
    by_contra hne
    rw [if_neg (Ne.symm hne)] at h1
    exact one_ne_zero h1
  · rintro rfl y z
    exact h.N_one_left y z

/-- A label is self-dual if and only if a unit of the fusion rule occurs in its square. -/
theorem exists_unit_and_N_self_ne_zero_iff (h : IsCongruenceData N dual one S d θ D γ) (x : I) :
    (∃ u, (∀ y z, N u y z = if y = z then 1 else 0) ∧ N x x u ≠ 0) ↔ dual x = x := by
  constructor
  · rintro ⟨u, hu, hx⟩
    rw [(h.forall_N_eq_ite_iff u).mp hu, h.N_right_one] at hx
    by_contra hne
    rw [if_neg (Ne.symm hne)] at hx
    exact hx rfl
  · intro hx
    refine ⟨one, (h.forall_N_eq_ite_iff one).mpr rfl, ?_⟩
    rw [h.N_right_one, if_pos hx.symm]
    exact one_ne_zero

/-- The signature of the fusion rule of modular data: the number of labels, the number of
invertible labels and the number of self-dual labels. -/
theorem ruleSignature_eq (h : IsCongruenceData N dual one S d θ D γ) :
    ruleSignature N = (Fintype.card I, Nat.card {x : I // IsInvertibleLabel N dual one x},
      Nat.card {x : I // dual x = x}) := by
  unfold ruleSignature
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · change Fintype.card {x : I // ∀ y, ∑ z, N x y z = 1} = Nat.card _
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.subtypeEquivRight h.forall_sum_eq_one_iff)
  · change Fintype.card {x : I // ∃ u, (∀ y z, N u y z = if y = z then 1 else 0) ∧
      N x x u ≠ 0} = Nat.card _
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.subtypeEquivRight h.exists_unit_and_N_self_ne_zero_iff)

omit [DecidableEq I] in
/-- If every label has a property, the labels with the property are all the labels. -/
private theorem card_subtype_eq_of_forall {P : I → Prop} (hP : ∀ x, P x) :
    Nat.card {x : I // P x} = Fintype.card I := by
  rw [← Nat.card_eq_fintype_card]
  exact Nat.card_congr (Equiv.subtypeUnivEquiv hP)

omit [DecidableEq I] in
/-- If some label does not have a property, the labels with the property are fewer than all
the labels. -/
private theorem card_subtype_lt_of_exists_not {P : I → Prop} (hP : ∃ x, ¬ P x) :
    Nat.card {x : I // P x} < Fintype.card I := by
  classical
  obtain ⟨x, hx⟩ := hP
  rw [Nat.card_eq_fintype_card]
  exact Fintype.card_subtype_lt hx

omit [DecidableEq I] in
/-- If two different labels have a property, at least two labels have it. -/
private theorem two_le_card_subtype {P : I → Prop} {x y : I} (hxy : x ≠ y) (hx : P x)
    (hy : P y) : 2 ≤ Nat.card {x : I // P x} := by
  classical
  rw [Nat.card_eq_fintype_card]
  exact Fintype.one_lt_card_iff.mpr ⟨⟨x, hx⟩, ⟨y, hy⟩, fun h => hxy (congrArg Subtype.val h)⟩

omit [DecidableEq I] in
/-- If only one label can have a property, at most one label has it. -/
private theorem card_subtype_le_one {P : I → Prop} {a : I} (hP : ∀ x, P x → x = a) :
    Nat.card {x : I // P x} ≤ 1 := by
  classical
  rw [Nat.card_eq_fintype_card]
  exact Fintype.card_le_one_iff.mpr fun x y => Subtype.ext ((hP x x.2).trans (hP y y.2).symm)

/-- A standard rule of modular data with two labels, one of them not invertible, is the rule of
the integer spins of `SU(2)` at level `3`. -/
theorem fusionRuleEquiv_psu2Rule_one_of_isStandardRule
    (h : IsCongruenceData N dual one S d θ D γ) (hN : IsStandardRule N)
    (hc : Fintype.card I = 2) (hx : ∃ x, ¬ IsInvertibleLabel N dual one x) :
    FusionRuleEquiv N (psu2Rule 1) :=
  (hN.fusionRuleEquiv_of_ruleSignature_eq h.ruleSignature_eq).1 hc
    (hc ▸ card_subtype_lt_of_exists_not hx)

/-- A standard rule of modular data with two labels, both invertible, is the rule of the group
of order `2`. -/
theorem fusionRuleEquiv_groupRule_zmod_two_of_isStandardRule
    (h : IsCongruenceData N dual one S d θ D γ) (hN : IsStandardRule N)
    (hc : Fintype.card I = 2) (hx : ∀ x, IsInvertibleLabel N dual one x) :
    FusionRuleEquiv N (groupRule (ZMod 2)) :=
  (hN.fusionRuleEquiv_of_ruleSignature_eq h.ruleSignature_eq).2.1 hc
    (hc ▸ card_subtype_eq_of_forall hx)

/-- A standard rule of modular data with three labels, all invertible, is the rule of the group
of order `3`. -/
theorem fusionRuleEquiv_groupRule_zmod_three_of_isStandardRule
    (h : IsCongruenceData N dual one S d θ D γ) (hN : IsStandardRule N)
    (hc : Fintype.card I = 3) (hx : ∀ x, IsInvertibleLabel N dual one x) :
    FusionRuleEquiv N (groupRule (ZMod 3)) :=
  (hN.fusionRuleEquiv_of_ruleSignature_eq h.ruleSignature_eq).2.2.1 hc
    (hc ▸ card_subtype_eq_of_forall hx)

/-- A standard rule of modular data with three labels, among them an invertible label other
than the unit and a label that is not invertible, is the rule of `SU(2)` at level `2`. -/
theorem fusionRuleEquiv_su2Rule_two_of_isStandardRule
    (h : IsCongruenceData N dual one S d θ D γ) (hN : IsStandardRule N)
    (hc : Fintype.card I = 3) (hx : ∃ x, x ≠ one ∧ IsInvertibleLabel N dual one x)
    (hy : ∃ y, ¬ IsInvertibleLabel N dual one y) : FusionRuleEquiv N (su2Rule 2) := by
  obtain ⟨x, hx1, hx⟩ := hx
  exact (hN.fusionRuleEquiv_of_ruleSignature_eq h.ruleSignature_eq).2.2.2.1 hc
    (two_le_card_subtype hx1 hx h.isInvertibleLabel_one) (hc ▸ card_subtype_lt_of_exists_not hy)

/-- A standard rule of modular data with three labels, none invertible but the unit, is the
rule of the integer spins of `SU(2)` at level `5`. -/
theorem fusionRuleEquiv_psu2Rule_two_of_isStandardRule
    (h : IsCongruenceData N dual one S d θ D γ) (hN : IsStandardRule N)
    (hc : Fintype.card I = 3) (hx : ∀ x, IsInvertibleLabel N dual one x → x = one) :
    FusionRuleEquiv N (psu2Rule 2) :=
  (hN.fusionRuleEquiv_of_ruleSignature_eq h.ruleSignature_eq).2.2.2.2.1 hc
    (card_subtype_le_one hx)

/-- A standard rule of modular data with four labels, all invertible and one not self-dual, is
the rule of the cyclic group of order `4`. -/
theorem fusionRuleEquiv_groupRule_zmod_four_of_isStandardRule
    (h : IsCongruenceData N dual one S d θ D γ) (hN : IsStandardRule N)
    (hc : Fintype.card I = 4) (hx : ∀ x, IsInvertibleLabel N dual one x)
    (hy : ∃ y, dual y ≠ y) : FusionRuleEquiv N (groupRule (ZMod 4)) :=
  (hN.fusionRuleEquiv_of_ruleSignature_eq h.ruleSignature_eq).2.2.2.2.2.1 hc
    (hc ▸ card_subtype_eq_of_forall hx) (hc ▸ card_subtype_lt_of_exists_not hy)

/-- A standard rule of modular data with four labels, all invertible and self-dual, is the rule
of the Klein four-group. -/
theorem fusionRuleEquiv_groupRule_zmod_two_prod_of_isStandardRule
    (h : IsCongruenceData N dual one S d θ D γ) (hN : IsStandardRule N)
    (hc : Fintype.card I = 4) (hx : ∀ x, IsInvertibleLabel N dual one x)
    (hy : ∀ y, dual y = y) : FusionRuleEquiv N (groupRule (ZMod 2 × ZMod 2)) :=
  (hN.fusionRuleEquiv_of_ruleSignature_eq h.ruleSignature_eq).2.2.2.2.2.2.1 hc
    (hc ▸ card_subtype_eq_of_forall hx) (hc ▸ card_subtype_eq_of_forall hy)

/-- A standard rule of modular data with four labels, one of them not invertible, is the rule
of the integer spins of `SU(2)` at level `7`. -/
theorem fusionRuleEquiv_psu2Rule_three_of_isStandardRule
    (h : IsCongruenceData N dual one S d θ D γ) (hN : IsStandardRule N)
    (hc : Fintype.card I = 4) (hx : ∃ x, ¬ IsInvertibleLabel N dual one x) :
    FusionRuleEquiv N (psu2Rule 3) :=
  (hN.fusionRuleEquiv_of_ruleSignature_eq h.ruleSignature_eq).2.2.2.2.2.2.2.1 hc
    (hc ▸ card_subtype_lt_of_exists_not hx)

/-- A standard rule of modular data with five labels, all invertible, is the rule of the group
of order `5`. -/
theorem fusionRuleEquiv_groupRule_zmod_five_of_isStandardRule
    (h : IsCongruenceData N dual one S d θ D γ) (hN : IsStandardRule N)
    (hc : Fintype.card I = 5) (hx : ∀ x, IsInvertibleLabel N dual one x) :
    FusionRuleEquiv N (groupRule (ZMod 5)) :=
  (hN.fusionRuleEquiv_of_ruleSignature_eq h.ruleSignature_eq).2.2.2.2.2.2.2.2.1 hc
    (hc ▸ card_subtype_eq_of_forall hx)

/-- A standard rule of modular data with five labels, among them an invertible label other
than the unit and a label that is not invertible, is the rule of `SU(2)` at level `4`. -/
theorem fusionRuleEquiv_su2Rule_four_of_isStandardRule
    (h : IsCongruenceData N dual one S d θ D γ) (hN : IsStandardRule N)
    (hc : Fintype.card I = 5) (hx : ∃ x, x ≠ one ∧ IsInvertibleLabel N dual one x)
    (hy : ∃ y, ¬ IsInvertibleLabel N dual one y) : FusionRuleEquiv N (su2Rule 4) := by
  obtain ⟨x, hx1, hx⟩ := hx
  exact (hN.fusionRuleEquiv_of_ruleSignature_eq h.ruleSignature_eq).2.2.2.2.2.2.2.2.2.1 hc
    (two_le_card_subtype hx1 hx h.isInvertibleLabel_one) (hc ▸ card_subtype_lt_of_exists_not hy)

/-- A standard rule of modular data with five labels, none invertible but the unit and all
self-dual, is the rule of the integer spins of `SU(2)` at level `9`. -/
theorem fusionRuleEquiv_psu2Rule_four_of_isStandardRule
    (h : IsCongruenceData N dual one S d θ D γ) (hN : IsStandardRule N)
    (hc : Fintype.card I = 5) (hx : ∀ x, IsInvertibleLabel N dual one x → x = one)
    (hy : ∀ y, dual y = y) : FusionRuleEquiv N (psu2Rule 4) :=
  (hN.fusionRuleEquiv_of_ruleSignature_eq h.ruleSignature_eq).2.2.2.2.2.2.2.2.2.2.1 hc
    (card_subtype_le_one hx) (hc ▸ card_subtype_eq_of_forall hy)

/-- A standard rule of modular data with five labels, one of them not invertible and one not
self-dual, is the rule of the objects of `SU(3)` at level `4` with weights in the root
lattice. -/
theorem fusionRuleEquiv_psu3FourRule_of_isStandardRule
    (h : IsCongruenceData N dual one S d θ D γ) (hN : IsStandardRule N)
    (hc : Fintype.card I = 5) (hx : ∃ x, ¬ IsInvertibleLabel N dual one x)
    (hy : ∃ y, dual y ≠ y) : FusionRuleEquiv N psu3FourRule :=
  (hN.fusionRuleEquiv_of_ruleSignature_eq h.ruleSignature_eq).2.2.2.2.2.2.2.2.2.2.2 hc
    (hc ▸ card_subtype_lt_of_exists_not hx) (hc ▸ card_subtype_lt_of_exists_not hy)

end IsCongruenceData

end ModularData
