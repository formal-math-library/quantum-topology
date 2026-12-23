import Canon.Lemmas.LowRank.CycleShape
import Canon.Lemmas.LowRank.HardCoreFiveCyclicRule
import Canon.Lemmas.LowRank.HardCoreFiveDoubleGlue
import Canon.Lemmas.LowRank.HardCoreFiveSwap
import Canon.Lemmas.LowRank.HardCoreFiveThreeDual
import Canon.Lemmas.LowRank.HardCoreFiveThreeSelfDual
import Canon.Lemmas.LowRank.HardCoreIntegral

/-!
# Modular data of rank five without invertible labels

Modular data with Galois symmetry on five labels in which the unit is the only invertible label
have the fusion rule of the integer spins of `SU(2)` at level `9` or the fusion rule of the
objects of `SU(3)` at level `4` with weights in the root lattice.

Some Galois permutation moves the unit, and one of its powers is transitive, or a cycle of
length three through the unit, or a product of two transpositions of which one moves the unit,
or the transposition of the unit and another label
(`ModularData.exists_pow_shape_of_card_eq_five`).  The four shapes are treated in
`ModularData.IsCongruenceData.fusionRuleEquiv_psu2Rule_four_of_transitive`, in
`ModularData.IsCongruenceData.false_of_three_cycle_of_dual_eq_self` and
`ModularData.IsCongruenceData.fusionRuleEquiv_psu3FourRule_of_three_cycle_of_dual`, in
`ModularData.IsCongruenceData.false_of_double_transposition_of_cases` (with
`ModularData.IsCongruenceData.false_of_card_orbit_one_eq_four` and
`ModularData.IsCongruenceData.false_of_card_eq_five_of_forall_double`) and in
`ModularData.IsCongruenceData.false_of_card_eq_five_of_swap`.

* `ModularData.IsCongruenceData.fusionRuleEquiv_psu2Rule_four_or_psu3FourRule`: the assembly.
-/

namespace ModularData.IsCongruenceData

variable {I : Type*} [Fintype I] [DecidableEq I] {N : I → I → I → ℕ} {dual : I → I} {one : I}
  {S : Matrix I I ℂ} {d θ : I → ℂ} {D γ : ℂ}

/-- Modular data with Galois symmetry on five labels, in which the unit is the only invertible
label and a Galois permutation moves the unit in a cycle `one ↦ x ↦ y ↦ one` and fixes the two
other labels, have the fusion rule of the root lattice objects of `SU(3)` at level `4`: the two
other labels are dual to each other (`false_of_three_cycle_of_dual_eq_self`), which gives this
rule (`fusionRuleEquiv_psu3FourRule_of_three_cycle_of_dual`). -/
private theorem fusionRuleEquiv_psu3FourRule_of_three_cycle
    (h : IsCongruenceData N dual one S d θ D γ) (hcard : Fintype.card I = 5)
    (hninv : ∀ x, x ≠ one → ∃ z, z ≠ one ∧ N x (dual x) z ≠ 0) {σ : ℂ ≃+* ℂ} {x y : I}
    (hx : x ≠ one) (hy : y ≠ one) (hxy : x ≠ y) (h1 : h.perm σ one = x)
    (h2 : h.perm σ x = y) (h3 : h.perm σ y = one)
    (hfix : ∀ z, z ≠ one → z ≠ x → z ≠ y → h.perm σ z = z) :
    FusionRuleEquiv N psu3FourRule := by
  have hc : (({one, x, y} : Finset I)ᶜ).card = 2 := by
    rw [Finset.card_compl, hcard, Finset.card_insert_of_notMem, Finset.card_pair hxy]
    simp [hx.symm, hy.symm]
  obtain ⟨u, v, huv, hset⟩ := Finset.card_eq_two.mp hc
  have hu' : u ∈ ({one, x, y} : Finset I)ᶜ := by rw [hset]; simp
  have hv' : v ∈ ({one, x, y} : Finset I)ᶜ := by rw [hset]; simp
  simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hu' hv'
  obtain ⟨hu1, hux, huy⟩ := hu'
  obtain ⟨hv1, hvx, hvy⟩ := hv'
  have hmem : ∀ w, w = one ∨ w = x ∨ w = y ∨ w = u ∨ w = v := fun w => by
    by_cases hw : w ∈ ({one, x, y} : Finset I)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      tauto
    · have hw' : w ∈ ({one, x, y} : Finset I)ᶜ := Finset.mem_compl.mpr hw
      rw [hset] at hw'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw'
      tauto
  have hu := hfix u hu1 hux huy
  have hv := hfix v hv1 hvx hvy
  by_cases hsd : dual u = u
  · exact (h.false_of_three_cycle_of_dual_eq_self hcard hx hy hxy h1 h2 h3 hfix hu1 hux huy
      hsd).elim
  have hdual : dual u = v := by
    have hcomm := h.perm_comm σ starRingAut
    rw [h.perm_starRingAut] at hcomm
    have h4 : h.perm σ (dual u) = dual u := by
      have h5 := congrArg (fun p : Equiv.Perm I => p u) hcomm
      simp only [Equiv.Perm.mul_apply, Function.Involutive.coe_toPerm] at h5
      rw [h5, hu]
    rcases hmem (dual u) with e | e | e | e | e
    · rw [e, h1] at h4
      exact absurd h4 hx
    · rw [e, h2] at h4
      exact absurd h4 hxy.symm
    · rw [e, h3] at h4
      exact absurd h4 hy.symm
    · exact absurd e hsd
    · exact e
  exact h.fusionRuleEquiv_psu3FourRule_of_three_cycle_of_dual hninv hmem hx hy hxy hu1 hux huy
    hv1 hvx hvy huv h1 h2 h3 hu hv hdual

/-- Modular data with Galois symmetry on five labels, in which the unit is the only invertible
label, have the fusion rule of the integer spins of `SU(2)` at level `9` or that of the root
lattice objects of `SU(3)` at level `4`. -/
theorem fusionRuleEquiv_psu2Rule_four_or_psu3FourRule
    (h : IsCongruenceData N dual one S d θ D γ) (hcard : Fintype.card I = 5)
    (hninv : ∀ x, x ≠ one → ∃ z, z ≠ one ∧ N x (dual x) z ≠ 0) :
    FusionRuleEquiv N (psu2Rule 4) ∨ FusionRuleEquiv N psu3FourRule := by
  obtain ⟨σ, π, ε, -, hS, -, hπ1⟩ := h.exists_galois_one_ne_one (by omega) (by omega) hninv
  have hσ1 : h.perm σ one ≠ one := by rwa [h.perm_eq hS]
  have hswap : ∀ τ : ℂ ≃+* ℂ, h.perm τ one ≠ one →
      (∀ y, y ≠ one → y ≠ h.perm τ one → h.perm τ y = y) → False := fun τ h1 h2 =>
    h.false_of_card_eq_five_of_swap hcard hninv (h.sign_eq_one_or τ) (h.galois_perm τ) h1 h2
  obtain ⟨k, hk⟩ := exists_pow_shape_of_card_eq_five hcard (h.perm σ) hσ1
  have hpow : h.perm σ ^ k = h.perm (σ ^ k) := (map_pow h.perm σ k).symm
  rw [hpow] at hk
  rcases hk with hk | ⟨x, y, hx, hy, hxy, h1, h2, h3, hfix⟩ |
    ⟨x, a, b, hx, ha, hb, hax, hbx, hab, h1, h2, h3, h4, -⟩ | ⟨h1, h2⟩
  · exact Or.inl (h.fusionRuleEquiv_psu2Rule_four_of_transitive hcard (σ ^ k) hk)
  · exact Or.inr
      (h.fusionRuleEquiv_psu3FourRule_of_three_cycle hcard hninv hx hy hxy h1 h2 h3 hfix)
  · exact (h.false_of_double_transposition_of_cases hcard
      (h.false_of_card_orbit_one_eq_four hcard) hswap
      (h.false_of_card_eq_five_of_forall_double hcard hσ1) hx ha hax hb hbx hab h1 h2 h3 h4).elim
  · exact (hswap (σ ^ k) h1 h2).elim

end ModularData.IsCongruenceData
