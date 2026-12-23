import Canon.Lemmas.Algebra.ComplexAutomorphism
import Canon.Lemmas.LowRank.Data
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.IsSquare

/-!
# Modular data of rank two without invertible labels

Congruence data on two labels in which the label `x` other than the unit is not invertible have
the fusion rule `x x = 1 + x` of the integer spins of `SU(2)` at level `3`.  Indeed
`x x = 1 + m x` with `m ≥ 1`, the invertibility of the `S`-matrix gives `S x x = -1`, and the
balancing equation becomes `θ + θ⁻¹ = -m d` for the dimension `d` and the twist `θ` of `x`.  The
twist is a root of unity, and so is its image under a field automorphism of `ℂ` that carries `d`
to the other root `m - d` of `X² - m X - 1`; hence `m d` and `m (m - d)` have absolute value at
most `2`, which leaves `m = 1`.

* `ModularData.IsCongruenceData.fusionRuleEquiv_psu2Rule_one`: the statement.
-/

namespace ModularData

namespace IsCongruenceData

open Finset

variable {I : Type*} [Fintype I] [DecidableEq I] {N : I → I → I → ℕ} {dual : I → I} {one : I}
  {S : Matrix I I ℂ} {d θ : I → ℂ} {D γ : ℂ}

/-- A complex root `d` of `X² - m X - 1`, `m ≥ 1`, is not rational. -/
private theorem notMem_range_of_sq_eq {m : ℕ} (hm : m ≠ 0) {d : ℂ}
    (hd : d ^ 2 = 1 + m * d) : d ∉ Set.range (algebraMap ℚ ℂ) := by
  rintro ⟨q, rfl⟩
  have hq : q ^ 2 = 1 + m * q := by
    have h1 : ((q ^ 2 : ℚ) : ℂ) = ((1 + m * q : ℚ) : ℂ) := by
      push_cast
      exact hd
    exact_mod_cast h1
  have hsq : IsSquare (((m ^ 2 + 4 : ℕ) : ℚ)) :=
    ⟨2 * q - m, by push_cast; linear_combination -4 * hq⟩
  rw [Rat.isSquare_natCast_iff] at hsq
  obtain ⟨r, hr⟩ := hsq
  have h0 : 0 < m := Nat.pos_of_ne_zero hm
  have h1 : m < r := by nlinarith
  have h2 : r < m + 2 := by
    by_contra hge
    push Not at hge
    have := Nat.mul_le_mul hge hge
    nlinarith
  have h3 : r = m + 1 := by omega
  subst h3
  have h4 : 2 * m = 3 := by nlinarith
  omega

/-- If `t` has norm one and `t ^ 2 + c * t + 1 = 0`, then `c` has norm at most `2`. -/
private theorem norm_le_two_of_sq_add {t c : ℂ} (ht : ‖t‖ = 1) (h : t ^ 2 + c * t + 1 = 0) :
    ‖c‖ ≤ 2 := by
  have h1 : c * t = -(t ^ 2 + 1) := by linear_combination h
  have h2 : ‖c‖ = ‖t ^ 2 + 1‖ := by
    have := congrArg norm h1
    rwa [norm_mul, ht, mul_one, norm_neg] at this
  rw [h2]
  calc ‖t ^ 2 + 1‖ ≤ ‖t ^ 2‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
    _ = 2 := by rw [norm_pow, ht]; norm_num

/-- Congruence data on two labels whose label other than the unit is not invertible have the
fusion rule of the integer spins of `SU(2)` at level `3`. -/
theorem fusionRuleEquiv_psu2Rule_one (h : IsCongruenceData N dual one S d θ D γ)
    (hcard : Fintype.card I = 2)
    (hninv : ∀ x, x ≠ one → ∃ z, z ≠ one ∧ N x (dual x) z ≠ 0) :
    FusionRuleEquiv N (psu2Rule 1) := by
  have hp := h.pre
  -- the second label
  obtain ⟨x, hx⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card I) one
  have hall : ∀ y, y = one ∨ y = x := by
    intro y
    by_contra hy
    push Not at hy
    have h3 : ({one, x, y} : Finset I).card = 3 := by
      rw [card_insert_of_notMem (by simp [hx.symm, hy.1.symm]),
        card_insert_of_notMem (by simp [hy.2.symm]), card_singleton]
    have := card_le_univ ({one, x, y} : Finset I)
    omega
  have huniv : (univ : Finset I) = {one, x} := by
    ext y
    rcases hall y with rfl | rfl <;> simp
  have hsum : ∀ F : I → ℂ, ∑ w, F w = F one + F x := fun F => by
    rw [huniv, sum_pair hx.symm]
  -- the dimension function is multiplicative
  have hdim : ∀ y z, d y * d z = ∑ w, (N y z w : ℂ) * d w := fun y z => by
    have h1 := hp.hS one y z
    rwa [hp.hsymm one y, hp.hsymm one z, hp.hone, hp.hone, hp.hd1, one_mul,
      show (fun w => (N y z w : ℂ) * S one w) = fun w => (N y z w : ℂ) * d w from
        funext fun w => by rw [hp.hsymm one w, hp.hone]] at h1
  have hdx := hp.hd x
  -- duality
  have hdual1 : dual one = one := by
    by_contra hne
    have h1 : dual one = x := (hall _).resolve_left hne
    have h2 : dual x = one := by rw [← h1, hp.hdual]
    have h3 : d x = 1 := by rw [← h1, hp.hddual, hp.hd1]
    have h4 : N one x one = 1 := h1 ▸ hp.hN1 one
    have h5 := hdim one x
    rw [hsum, h4, hp.hd1, h3] at h5
    have h6 : N one x x = 0 := by
      have : ((N one x x : ℕ) : ℂ) = 0 := by linear_combination -h5
      exact_mod_cast this
    have h7 : N x x one = 0 := by
      have h8 := hdim one one
      have h9 : N one one one = 1 := by rw [hp.hfrob one one one, h1]; exact h4
      rw [hsum, h9, hp.hd1, h3] at h8
      have h10 : N one one x = 0 := by
        have : ((N one one x : ℕ) : ℂ) = 0 := by linear_combination -h8
        exact_mod_cast this
      rw [hp.hfrob x x one, h2, hp.hcomm]
      exact h10
    have h8 : N x x x = 0 := by
      rw [hp.hfrob x x x, h2, hp.hcomm]
      exact h6
    have h9 := hdim x x
    rw [hsum, h7, h8, h3] at h9
    norm_num at h9
  have hdualx : dual x = x := by
    rcases hall (dual x) with h1 | h1
    · exact absurd (by rw [← hdual1, ← h1, hp.hdual]) hx
    · exact h1
  -- the fusion rule up to the multiplicity `m` of `x` in `x x`
  have h111 : N one one one = 1 := by simpa [hdual1] using hp.hN1 one
  have h11x : N one one x = 0 := by
    have h1 := hdim one one
    rw [hsum, h111, hp.hd1] at h1
    have : ((N one one x : ℕ) : ℂ) * d x = 0 := by linear_combination -h1
    have := (mul_eq_zero.1 this).resolve_right hdx
    exact_mod_cast this
  have h1x1 : N one x one = 0 := by
    rw [hp.hcomm, hp.hfrob x one one, hdual1]
    exact h11x
  have h1xx : N one x x = 1 := by
    have h1 := hdim one x
    rw [hsum, h1x1, hp.hd1] at h1
    have : (((N one x x : ℕ) : ℂ) - 1) * d x = 0 := by linear_combination -h1
    have := (mul_eq_zero.1 this).resolve_right hdx
    have : ((N one x x : ℕ) : ℂ) = 1 := by linear_combination this
    exact_mod_cast this
  have hx11 : N x one one = 0 := by rw [hp.hcomm, h1x1]
  have hx1x : N x one x = 1 := by rw [hp.hcomm, h1xx]
  have hxx1 : N x x one = 1 := by simpa [hdualx] using hp.hN1 x
  obtain ⟨m, hm⟩ : ∃ m, N x x x = m := ⟨_, rfl⟩
  have hm0 : m ≠ 0 := by
    obtain ⟨z, hz, hNz⟩ := hninv x hx
    rw [hdualx, (hall z).resolve_left hz, hm] at hNz
    exact hNz
  -- the dimension, the `S`-matrix and the twist of `x`
  have hd2 : d x ^ 2 = 1 + m * d x := by
    have h1 := hdim x x
    rw [hsum, hxx1, hm, hp.hd1] at h1
    linear_combination h1
  have hSxx : S x x = -1 := by
    have h1 := hp.hS x x x
    rw [hsum, hxx1, hm, hp.hone] at h1
    have h2 : (S x x - d x ^ 2) * (S x x + 1) = 0 := by
      linear_combination h1 - S x x * hd2
    have h3 : S x x - d x ^ 2 ≠ 0 := by
      intro h0
      have hdet : S.det = 0 := by
        rw [← Matrix.exists_vecMul_eq_zero_iff]
        refine ⟨fun y => if y = one then d x else -1, fun h1 => ?_, ?_⟩
        · have := congrFun h1 x
          simp [hx] at this
        · ext w
          simp only [Matrix.vecMul, dotProduct, Pi.zero_apply]
          rw [hsum]
          simp only [if_true, if_neg hx]
          rcases hall w with rfl | rfl
          · rw [hp.hone, hp.hone, hp.hd1]
            ring
          · rw [hp.hsymm one w, hp.hone]
            linear_combination -h0
      exact h.det.ne_zero hdet
    linear_combination (mul_eq_zero.1 h2).resolve_left h3
  -- the balancing equation at `(x, x)`
  have hquad : θ x ^ 2 + (m * d x) * θ x + 1 = 0 := by
    have h1 := hp.hθ x x
    rw [hsum, hxx1, hm, hSxx, hp.hθ1, hp.hd1] at h1
    linear_combination -h1
  obtain ⟨k, hk, hθk⟩ := h.twist x
  have hb1 : ‖(m : ℂ) * d x‖ ≤ 2 :=
    norm_le_two_of_sq_add (Complex.norm_eq_one_of_pow_eq_one hθk hk.ne') hquad
  -- the same for the other root of `X² - m X - 1`, by an automorphism that moves `d x`
  obtain ⟨σ, hσ⟩ := Complex.exists_ringEquiv_apply_ne (notMem_range_of_sq_eq hm0 hd2)
  have hσd : σ (d x) = m - d x := by
    have h1 : σ (d x) ^ 2 = 1 + m * σ (d x) := by
      simpa using congrArg σ hd2
    have h2 : (σ (d x) - d x) * (σ (d x) + d x - m) = 0 := by linear_combination h1 - hd2
    linear_combination (mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 hσ)
  have hb2 : ‖(m : ℂ) * (m - d x)‖ ≤ 2 := by
    have h1 : σ (θ x) ^ 2 + (m * σ (d x)) * σ (θ x) + 1 = 0 := by
      simpa using congrArg σ hquad
    have h2 : ‖σ (θ x)‖ = 1 :=
      Complex.norm_eq_one_of_pow_eq_one (by rw [← map_pow, hθk, map_one]) hk.ne'
    rw [← hσd]
    exact norm_le_two_of_sq_add h2 h1
  -- hence `m = 1`
  have hm1 : m = 1 := by
    have hre : (d x).re ^ 2 - (d x).im ^ 2 = 1 + m * (d x).re := by
      simpa [pow_two] using congrArg Complex.re hd2
    have hn1 : (m : ℝ) ^ 2 * ((d x).re ^ 2 + (d x).im ^ 2) ≤ 4 := by
      have h1 : ‖(m : ℂ) * d x‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg ((m : ℂ) * d x)]
      rw [norm_mul, Complex.norm_natCast, mul_pow, Complex.sq_norm, Complex.normSq_apply] at h1
      nlinarith
    have hn2 : (m : ℝ) ^ 2 * ((m - (d x).re) ^ 2 + (d x).im ^ 2) ≤ 4 := by
      have h1 : ‖(m : ℂ) * (m - d x)‖ ^ 2 ≤ 4 := by
        nlinarith [norm_nonneg ((m : ℂ) * (m - d x))]
      rw [norm_mul, Complex.norm_natCast, mul_pow, Complex.sq_norm, Complex.normSq_apply] at h1
      simp only [Complex.sub_re, Complex.natCast_re, Complex.sub_im, Complex.natCast_im] at h1
      nlinarith
    have h8 : (m : ℝ) ^ 2 * ((m : ℝ) ^ 2 + 2) ≤ 8 := by nlinarith [sq_nonneg (d x).im]
    have hlt : m < 2 := by
      by_contra hge
      push Not at hge
      have h2 : (2 : ℝ) ≤ m := by exact_mod_cast hge
      have h4 : (4 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
      nlinarith [mul_nonneg (sub_nonneg.2 h4) (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ 2 + 2)]
    omega
  subst hm1
  -- the bijection with the spins `0` and `1`
  refine ⟨{ toFun := fun y => if y = one then 0 else 1
            invFun := fun i => if i = 0 then one else x
            left_inv := fun y => by rcases hall y with rfl | rfl <;> simp [hx]
            right_inv := fun i => by fin_cases i <;> simp [hx] }, fun a b c => ?_⟩
  rcases hall a with rfl | rfl <;> rcases hall b with rfl | rfl <;>
    rcases hall c with rfl | rfl <;> simp [psu2Rule, *]

end IsCongruenceData

end ModularData
