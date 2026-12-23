import Canon.Lemmas.LowRank.Invertible
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.SpecificGroups.KleinFour

/-!
# Pointed modular data of low rank

Modular data in which every label is invertible (`ModularData.IsInvertibleLabel`) are the data
of a group: the fusion rule is the multiplication of a commutative group structure on the
labels.  With at most five labels the group is cyclic or the Klein four-group, which gives the
fusion rule up to a bijection of the labels.

* `ModularData.IsCongruenceData.exists_commGroup_of_pointed`: the group structure on the labels;
* `ModularData.IsCongruenceData.fusionRuleEquiv_groupRule_of_pointed`: the fusion rule of
  pointed data with two to five labels.
-/

namespace ModularData

open Finset

variable {I : Type*} [Fintype I] [DecidableEq I] {N : I → I → I → ℕ} {dual : I → I} {one : I}
  {S : Matrix I I ℂ} {d θ : I → ℂ} {D γ : ℂ}

namespace IsCongruenceData

/-- **Pointed modular data are the data of a group.**  If every label is invertible, the labels
carry a commutative group structure, with the unit label as unit and the duality as inverse,
whose multiplication is the fusion rule: `z` occurs in the product of `x` and `y`, once, exactly
when `z = x * y`. -/
theorem exists_commGroup_of_pointed (h : IsCongruenceData N dual one S d θ D γ)
    (hinv : ∀ x, IsInvertibleLabel N dual one x) :
    ∃ _ : CommGroup I, (1 : I) = one ∧ (∀ x : I, x⁻¹ = dual x) ∧
      ∀ x y z : I, N x y z = if x * y = z then 1 else 0 :=
  ⟨{ mul := mulLabel N
     one := one
     inv := dual
     mul_assoc := fun x y z => h.mulLabel_assoc (hinv x) (hinv y) z
     one_mul := h.mulLabel_one_left
     mul_one := fun x => (h.mulLabel_comm (hinv x) (hinv one)).trans (h.mulLabel_one_left x)
     inv_mul_cancel := fun x => h.mulLabel_dual_left (hinv x)
     mul_comm := fun x y => h.mulLabel_comm (hinv x) (hinv y) }, rfl, fun _ => rfl,
    fun x y z => (h.N_eq_ite_of_isInvertibleLabel (hinv x) y z).trans (if_congr eq_comm rfl rfl)⟩

end IsCongruenceData

/-- A group with `2`, `3` or `5` elements is cyclic, and one with `4` elements is cyclic or a
Klein four-group: up to isomorphism it is the group of residues modulo its order, or the product
of two groups of order two. -/
private theorem nonempty_mulEquiv_of_card_le_five (G : Type*) [Group G] [Finite G] :
    (Nat.card G = 2 → Nonempty (G ≃* Multiplicative (ZMod 2))) ∧
    (Nat.card G = 3 → Nonempty (G ≃* Multiplicative (ZMod 3))) ∧
    (Nat.card G = 4 → Nonempty (G ≃* Multiplicative (ZMod 4)) ∨
      Nonempty (G ≃* Multiplicative (ZMod 2 × ZMod 2))) ∧
    (Nat.card G = 5 → Nonempty (G ≃* Multiplicative (ZMod 5))) := by
  have cyc : ∀ n : ℕ, Nat.card G = n → IsCyclic G → Nonempty (G ≃* Multiplicative (ZMod n)) := by
    rintro n rfl hc
    exact ⟨(zmodCyclicMulEquiv hc).symm⟩
  refine ⟨fun h2 => ?_, fun h3 => ?_, fun h4 => ?_, fun h5 => ?_⟩
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact cyc 2 h2 (isCyclic_of_prime_card h2)
  · have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    exact cyc 3 h3 (isCyclic_of_prime_card h3)
  · by_cases hc : IsCyclic G
    · exact Or.inl (cyc 4 h4 hc)
    · right
      have hsq : ∀ g : G, g ^ 2 = 1 := by
        intro g
        have hdvd : orderOf g ∣ 4 := h4 ▸ orderOf_dvd_natCard g
        have hne : orderOf g ≠ 4 := fun h => hc (isCyclic_of_orderOf_eq_card g (h.trans h4.symm))
        have hle : orderOf g ≤ 4 := Nat.le_of_dvd (by norm_num) hdvd
        have h12 : orderOf g ∣ 2 := by
          interval_cases hg : orderOf g <;> simp_all
        exact orderOf_dvd_iff_pow_eq_one.mp h12
      have hexp : Monoid.exponent G = 2 := by
        have hd : Monoid.exponent G ∣ 2 := Monoid.exponent_dvd_of_forall_pow_eq_one hsq
        rcases (Nat.dvd_prime Nat.prime_two).mp hd with h1 | h2
        · exfalso
          have hsub : Subsingleton G := Monoid.exp_eq_one_iff.mp h1
          have : Nat.card G = 1 := Nat.card_unique
          omega
        · exact h2
      have : IsKleinFour G := ⟨h4, hexp⟩
      exact IsKleinFour.nonempty_mulEquiv
  · have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    exact cyc 5 h5 (isCyclic_of_prime_card h5)

omit [Fintype I] in
/-- The fusion rule of a group on the labels, carried along an isomorphism to an additive group
`A`, is the fusion rule of `A`. -/
private theorem fusionRuleEquiv_groupRule_of_mulEquiv [Group I] {A : Type*} [AddGroup A]
    [DecidableEq A] (hN : ∀ x y z : I, N x y z = if x * y = z then 1 else 0)
    (e : Nonempty (I ≃* Multiplicative A)) : FusionRuleEquiv N (groupRule A) := by
  obtain ⟨e⟩ := e
  refine ⟨e.toEquiv.trans Multiplicative.toAdd, fun x y z => ?_⟩
  rw [hN, groupRule]
  refine if_congr ⟨fun hxy => ?_, fun hxy => ?_⟩ rfl rfl
  · rw [← hxy]
    simp
  · apply e.injective
    apply Multiplicative.toAdd.injective
    simpa using hxy

/-- **Pointed modular data of rank at most five.**  If every label is invertible, the fusion
rule is that of the cyclic group of order `2`, `3`, `4` or `5`, or of the product of two groups
of order two, according to the number of labels. -/
theorem IsCongruenceData.fusionRuleEquiv_groupRule_of_pointed
    (h : IsCongruenceData N dual one S d θ D γ) (hinv : ∀ x, IsInvertibleLabel N dual one x) :
    (Fintype.card I = 2 → FusionRuleEquiv N (groupRule (ZMod 2))) ∧
    (Fintype.card I = 3 → FusionRuleEquiv N (groupRule (ZMod 3))) ∧
    (Fintype.card I = 4 → FusionRuleEquiv N (groupRule (ZMod 4)) ∨
      FusionRuleEquiv N (groupRule (ZMod 2 × ZMod 2))) ∧
    (Fintype.card I = 5 → FusionRuleEquiv N (groupRule (ZMod 5))) := by
  obtain ⟨_, -, -, hN⟩ := h.exists_commGroup_of_pointed hinv
  obtain ⟨h2, h3, h4, h5⟩ := nonempty_mulEquiv_of_card_le_five I
  simp only [Nat.card_eq_fintype_card] at h2 h3 h4 h5
  refine ⟨fun hc => fusionRuleEquiv_groupRule_of_mulEquiv hN (h2 hc),
    fun hc => fusionRuleEquiv_groupRule_of_mulEquiv hN (h3 hc), fun hc => ?_,
    fun hc => fusionRuleEquiv_groupRule_of_mulEquiv hN (h5 hc)⟩
  rcases h4 hc with h | h
  · exact Or.inl (fusionRuleEquiv_groupRule_of_mulEquiv hN h)
  · exact Or.inr (fusionRuleEquiv_groupRule_of_mulEquiv hN h)

end ModularData
