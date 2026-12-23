import Canon.Lemmas.LowRank.CycleShape
import Canon.Lemmas.LowRank.HardCoreFourDouble
import Canon.Lemmas.LowRank.HardCoreFourDoubleMinus
import Canon.Lemmas.LowRank.HardCoreFourDual
import Canon.Lemmas.LowRank.HardCoreFourSwap
import Canon.Lemmas.LowRank.HardCoreFourThree

/-!
# Modular data of rank four without invertible labels

Prime modular data with Galois symmetry on four labels in which the unit is the only invertible
label have the fusion rule of the integer spins of `SU(2)` at level `7`.

All labels are self-dual (`ModularData.IsCongruenceData.dual_eq_self_of_card_eq_four`).  Some
Galois permutation moves the unit, and a power of a Galois permutation that moves the unit is a
cycle of length three through the unit, or a product of two transpositions of which one moves
the unit, or the transposition of the unit and another label
(`ModularData.exists_pow_shape_of_card_eq_four`).  A Galois permutation that is a cycle of
length three through the unit gives the rule
(`ModularData.IsCongruenceData.fusionRuleEquiv_psu2Rule_three_of_three_cycle`).  For a product
of two transpositions, which
exchanges the unit with a label `x`, the entry `S x x` is `1` or `-1`, and both cases are
excluded
(`ModularData.IsCongruenceData.false_of_card_eq_four_of_double_transposition_of_S_eq_one`,
`ModularData.IsCongruenceData.false_of_card_eq_four_of_double_transposition_of_S_eq_neg_one`).
If neither a cycle of length three nor a product of two transpositions occurs, then every Galois
permutation that moves the unit is a transposition, two different transpositions of the unit
compose to a cycle of length three, and a Galois permutation that fixes the unit composes with a
transposition of the unit to a permutation that moves the unit; so every Galois permutation is
the identity or one and the same transposition, which is excluded by
`ModularData.IsCongruenceData.false_of_card_eq_four_of_swap`.

* `ModularData.IsCongruenceData.fusionRuleEquiv_psu2Rule_three`: the fusion rule of prime
  modular data on four labels without invertible labels other than the unit.
-/

namespace ModularData

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- A permutation of four points that moves the point `o`, with a power that is the
transposition of `o` and another point, is the transposition of `o` and its image, or exchanges
`o` with its image and the two other points with each other. -/
private theorem eq_swap_or_of_pow_eq_swap (hcard : Fintype.card I = 4) {π : Equiv.Perm I} {o : I}
    (hπ : π o ≠ o) {k : ℕ} (h1 : (π ^ k) o ≠ o)
    (h2 : ∀ y, y ≠ o → y ≠ (π ^ k) o → (π ^ k) y = y) :
    π = Equiv.swap o (π o) ∨ ∃ x a b, x ≠ o ∧ a ≠ o ∧ b ≠ o ∧ a ≠ x ∧ b ≠ x ∧ a ≠ b ∧
      π o = x ∧ π x = o ∧ π a = b ∧ π b = a := by
  set ρ := π ^ k with hρ
  set x := ρ o with hx
  have hρx : ρ x = o := by
    by_contra hw
    have e := h2 (ρ x) hw fun e => h1 (ρ.injective e)
    exact h1 (ρ.injective (ρ.injective e))
  have hcomm : ∀ z, ρ (π z) = π (ρ z) := fun z => by
    rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, hρ, pow_mul_comm']
  have hπo : π o = x := by
    by_contra hne
    have e1 := h2 (π o) hπ hne
    rw [hcomm] at e1
    exact h1 (π.injective e1)
  have hπx : π x = o := by
    have e := hcomm o
    rw [hπo, hρx] at e
    exact e.symm
  by_cases hall : ∀ z, z ≠ o → z ≠ x → π z = z
  · refine Or.inl (Equiv.ext fun z => ?_)
    rw [hπo]
    by_cases hzo : z = o
    · rw [hzo, Equiv.swap_apply_left, hπo]
    by_cases hzx : z = x
    · rw [hzx, Equiv.swap_apply_right, hπx]
    · rw [Equiv.swap_apply_of_ne_of_ne hzo hzx, hall z hzo hzx]
  · push Not at hall
    obtain ⟨z, hzo, hzx, hz⟩ := hall
    have hzo' : π z ≠ o := fun e => hzx (π.injective (e.trans hπx.symm))
    have hzx' : π z ≠ x := fun e => hzo (π.injective (e.trans hπo.symm))
    refine Or.inr ⟨x, z, π z, h1, hzo, hzo', hzx, hzx', Ne.symm hz, hπo, hπx, rfl, ?_⟩
    rcases eq_or_eq_of_card_eq_four hcard h1 hzo hzo' hzx hzx' (Ne.symm hz) (π (π z))
      with e | e | e | e
    · exact absurd (π.injective (e.trans hπx.symm)) hzx'
    · exact absurd (π.injective (e.trans hπo.symm)) hzo'
    · exact e
    · exact absurd (π.injective e) hz

namespace IsCongruenceData

variable {N : I → I → I → ℕ} {dual : I → I} {one : I} {S : Matrix I I ℂ} {d θ : I → ℂ}
  {D γ : ℂ}

/-- **Rank four without invertible labels.**  Prime modular data with Galois symmetry on four
labels, in which the unit is the only invertible label, have the fusion rule of the integer
spins of `SU(2)` at level `7`. -/
theorem fusionRuleEquiv_psu2Rule_three (h : IsCongruenceData N dual one S d θ D γ)
    (hp : IsPrimeData N one S) (hcard : Fintype.card I = 4)
    (hninv : ∀ x, x ≠ one → ∃ z, z ≠ one ∧ N x (dual x) z ≠ 0) :
    FusionRuleEquiv N (psu2Rule 3) := by
  have hsd : ∀ x, dual x = x := h.dual_eq_self_of_card_eq_four hcard hninv
  -- no Galois permutation is a product of two transpositions of which one moves the unit
  have hdouble : ∀ (τ : ℂ ≃+* ℂ) (x a b : I), x ≠ one → a ≠ one → b ≠ one → a ≠ x → b ≠ x →
      a ≠ b → h.perm τ one = x → h.perm τ x = one → h.perm τ a = b → h.perm τ b = a →
      False := by
    intro τ x a b hx ha hb hax hbx hab h1 h2 h3 h4
    have e := h.galois_S_one (h.sign_eq_one_or τ) (h.galois_perm τ) x
    rw [h1, h2, h.pre.hd1, mul_one] at e
    have hxx : S x x = 1 ∨ S x x = -1 := by
      rcases h.sign_eq_one_or τ one with e1 | e1 <;> rcases h.sign_eq_one_or τ x with e2 | e2 <;>
        simp [e, e1, e2]
    rcases hxx with hxx | hxx
    · exact h.false_of_card_eq_four_of_double_transposition_of_S_eq_one hp hcard hninv hsd
        (h.sign_eq_one_or τ) (h.galois_perm τ) hx ha hb hax hbx hab h1 h2 h3 h4 hxx
    · exact h.false_of_card_eq_four_of_double_transposition_of_S_eq_neg_one hp hcard hsd
        (h.sign_eq_one_or τ) (h.galois_perm τ) hx ha hb hax hbx hab h1 h2 h3 h4 hxx
  by_cases h3c : ∃ (τ : ℂ ≃+* ℂ) (x y : I), x ≠ one ∧ y ≠ one ∧ x ≠ y ∧ h.perm τ one = x ∧
      h.perm τ x = y ∧ h.perm τ y = one ∧ ∀ z, z ≠ one → z ≠ x → z ≠ y → h.perm τ z = z
  · obtain ⟨τ, x, y, hx, hy, hxy, h1, h2, h3, hfix⟩ := h3c
    exact h.fusionRuleEquiv_psu2Rule_three_of_three_cycle hcard hninv hx hy hxy h1 h2 h3 hfix
  exfalso
  -- every Galois permutation that moves the unit is a transposition
  have hsw : ∀ τ : ℂ ≃+* ℂ, h.perm τ one ≠ one →
      h.perm τ = Equiv.swap one (h.perm τ one) := by
    intro τ hτ
    obtain ⟨k, hk⟩ := exists_pow_shape_of_card_eq_four hcard (h.perm τ) hτ
    have hpow : h.perm τ ^ k = h.perm (τ ^ k) := (map_pow h.perm τ k).symm
    rcases hk with ⟨x, y, hx, hy, hxy, h1, h2, h3, hfix⟩ |
      ⟨x, a, b, hx, ha, hb, hax, hbx, hab, h1, h2, h3, h4⟩ | ⟨h1, h2⟩
    · rw [hpow] at h1 h2 h3 hfix
      exact (h3c ⟨τ ^ k, x, y, hx, hy, hxy, h1, h2, h3, hfix⟩).elim
    · rw [hpow] at h1 h2 h3 h4
      exact (hdouble (τ ^ k) x a b hx ha hb hax hbx hab h1 h2 h3 h4).elim
    · rcases eq_swap_or_of_pow_eq_swap hcard hτ h1 h2 with e |
        ⟨x, a, b, hx, ha, hb, hax, hbx, hab, h1, h2, h3, h4⟩
      · exact e
      · exact (hdouble τ x a b hx ha hb hax hbx hab h1 h2 h3 h4).elim
  obtain ⟨σ, π, ε, -, hS, -, hπ1⟩ := h.exists_galois_one_ne_one (by omega) (by omega) hninv
  have hσ1 : h.perm σ one ≠ one := by rwa [h.perm_eq hS]
  have hσ : h.perm σ = Equiv.swap one (h.perm σ one) := hsw σ hσ1
  refine h.false_of_card_eq_four_of_swap hcard hninv hsd hσ1 (fun τ => ?_) hσ
  by_cases hτ : h.perm τ one = one
  · -- the composite with `σ` moves the unit as `σ` does, so it is the same transposition
    have h1 : h.perm (σ * τ) one = h.perm σ one := by
      rw [map_mul, Equiv.Perm.mul_apply, hτ]
    have h2 := hsw (σ * τ) (by rw [h1]; exact hσ1)
    rw [h1, map_mul, ← hσ] at h2
    exact Or.inl (mul_left_cancel (h2.trans (mul_one _).symm))
  · -- two different transpositions of the unit compose to a cycle of length three
    have hτs := hsw τ hτ
    by_contra hne
    have hb : h.perm τ one ≠ h.perm σ one := fun e => hne (Or.inr (by rw [hτs, e]))
    have hmul : ∀ z, h.perm (σ * τ) z
        = Equiv.swap one (h.perm σ one) (Equiv.swap one (h.perm τ one) z) := fun z => by
      rw [map_mul, Equiv.Perm.mul_apply, ← hσ, ← hτs]
    refine h3c ⟨σ * τ, h.perm τ one, h.perm σ one, hτ, hσ1, hb, ?_, ?_, ?_, ?_⟩
    · rw [hmul, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hτ hb]
    · rw [hmul, Equiv.swap_apply_right, Equiv.swap_apply_left]
    · rw [hmul, Equiv.swap_apply_of_ne_of_ne hσ1 (Ne.symm hb), Equiv.swap_apply_right]
    · intro z hz hzx hzy
      rw [hmul, Equiv.swap_apply_of_ne_of_ne hz hzx, Equiv.swap_apply_of_ne_of_ne hz hzy]

end IsCongruenceData

end ModularData
