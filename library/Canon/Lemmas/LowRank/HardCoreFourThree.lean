import Canon.Lemmas.LowRank.HardCoreFourDual
import Canon.Lemmas.LowRank.HardCoreFourThreeEqual
import Canon.Lemmas.LowRank.HardCoreFourThreeRule
import Canon.Lemmas.LowRank.HardCoreFourThreeTwist

/-!
# Modular data of rank four with a Galois cycle of length three

Let `N`, `S`, `d`, `θ` be congruence data on four labels, none of which but the unit is
invertible, and let a field automorphism have a Galois permutation that carries the unit `one`
to a label `x`, `x` to `y` and `y` to `one`, and fixes the fourth label `z`.  Then the fusion
rule is that of the integer spins of `SU(2)` at level `7`
(`ModularData.IsCongruenceData.fusionRuleEquiv_psu2Rule_three_of_three_cycle`).

The proof joins four steps.  All labels are self-dual (`dual_eq_self_of_card_eq_four`).  The
Galois symmetry gives the entries of the `S`-matrix other than `S z z` in terms of the
dimensions and two signs (`exists_sign_of_three_cycle`).  The twists force `S z z = 0`
(`S_eq_zero_of_card_eq_four_of_three_cycle_of_theta`, in which the case of trivial twists at `x`
and `y` is excluded by `false_of_card_eq_four_of_three_cycle_of_theta_eq_one`).  Finally such an
`S`-matrix determines the fusion rule
(`fusionRuleEquiv_psu2Rule_three_of_three_cycle_of_S_eq_zero`).
-/

namespace ModularData

namespace IsCongruenceData

variable {I : Type*} [Fintype I] [DecidableEq I] {N : I → I → I → ℕ} {dual : I → I} {one : I}
  {S : Matrix I I ℂ} {d θ : I → ℂ} {D γ : ℂ}

/-- Congruence data on four labels, none of which but the unit is invertible, with a Galois
permutation that is a cycle of length three through the unit, have the fusion rule of the
integer spins of `SU(2)` at level `7`. -/
theorem fusionRuleEquiv_psu2Rule_three_of_three_cycle
    (h : IsCongruenceData N dual one S d θ D γ) (hcard : Fintype.card I = 4)
    (hninv : ∀ x, x ≠ one → ∃ z, z ≠ one ∧ N x (dual x) z ≠ 0) {σ : ℂ ≃+* ℂ} {x y : I}
    (hx : x ≠ one) (hy : y ≠ one) (hxy : x ≠ y) (h1 : h.perm σ one = x)
    (h2 : h.perm σ x = y) (h3 : h.perm σ y = one)
    (hfix : ∀ z, z ≠ one → z ≠ x → z ≠ y → h.perm σ z = z) :
    FusionRuleEquiv N (psu2Rule 3) := by
  have hsd := h.dual_eq_self_of_card_eq_four hcard hninv
  obtain ⟨z, hz, hzx, hzy⟩ : ∃ z, z ≠ one ∧ z ≠ x ∧ z ≠ y := by
    have hc : (({one, x, y} : Finset I)ᶜ).card = 1 := by
      rw [Finset.card_compl, hcard, Finset.card_insert_of_notMem, Finset.card_pair hxy]
      simp [hx.symm, hy.symm]
    obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hc
    have hz' : z ∈ ({one, x, y} : Finset I)ᶜ := by rw [hz]; simp
    simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hz'
    exact ⟨z, hz'⟩
  have hxz := hzx.symm
  have hyz := hzy.symm
  have h4 := hfix z hz hzx hzy
  obtain ⟨a, b, ha, hb, hxx, hxy', hyy, hxz', hyz'⟩ := h.exists_sign_of_three_cycle h1 h2 h3 h4
  have hzz : S z z = 0 :=
    h.S_eq_zero_of_card_eq_four_of_three_cycle_of_theta hcard hsd hx hy hz hxy hxz hyz h1 h2 h3
      h4 fun hθx hθy => h.false_of_card_eq_four_of_three_cycle_of_theta_eq_one hcard hninv hsd
        hx hy hz hxy hxz hyz ha hb hxx hxy' hxz' hyz' hθx hθy
  exact h.fusionRuleEquiv_psu2Rule_three_of_three_cycle_of_S_eq_zero hcard hsd hx hy hz hxy hxz
    hyz ha hb hxx hxy' hyy hxz' hyz' hzz

end IsCongruenceData

end ModularData
