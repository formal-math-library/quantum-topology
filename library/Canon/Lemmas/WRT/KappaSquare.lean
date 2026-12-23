/-
The square of the constant `η ⟨ω⟩_{U₊}` of the SO(3) theory at an odd level.
-/
import Canon.Lemmas.NumberTheory.RootOfUnityConjugate
import Canon.Lemmas.WRT.OddLevelStabilizer
import Canon.WRT.Pair

/-!
# The square of the constant `κ` at an odd level

Let `r ≥ 3` be odd.  The constant `WRT.kappa r A = η ⟨ω⟩_{U₊}` of the `SO(3)` theory is a Gauss
sum, whose value is known at `A = exp(π i / r)`; its square is a polynomial in `A` with rational
coefficients, so it is known at every primitive `2r`-th root of unity.

## Main results

* `WRT.kappa_of_coe_eq`: the value `exp(-(3/r + (r+1)/4) π i)` at `A = exp(π i / r)`.
* `WRT.kappa_sq_mul_pow`: `κ² A ^ (6 + r (r + 1) / 2) = 1` at every primitive `2r`-th root of
  unity `A`.
-/

namespace WRT

open Finset Complex Real Polynomial

/-- For odd `p` the colours of the Kirby colour are the even numbers below `p - 1`. -/
theorem levelColours_of_odd {p : ℕ} (hp : Odd p) :
    levelColours p = (range (p - 1)).filter Even := by
  unfold levelColours
  rw [if_neg (Nat.not_even_iff_odd.2 hp)]

/-- At `A = exp(π i / r)` with `r` odd the constant `η` is `2 sin(2π/r) / √r`. -/
theorem eta_of_coe_eq {r : ℕ} (hr : Odd r) (A : ℂˣ) (hA : (A : ℂ) = cexp (π * I / r)) :
    eta r A = ((2 * (Real.sin (2 * π / r) / Real.sqrt r) : ℝ) : ℂ) := by
  obtain ⟨N, rfl⟩ := hr
  have hsq : (0 : ℝ) < Real.sqrt ((2 * N + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have hsqC : (Real.sqrt ((2 * N + 1 : ℕ) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsq.ne'
  have hcast : ((2 * N + 1 : ℕ) : ℝ) = 2 * N + 1 := by push_cast; ring
  unfold eta
  rw [Units.val_inv_eq_inv_val, hA, GaussBinomial.exp_pi_div_sq_sub_inv_sq N, ← hcast]
  push_cast
  field_simp

/-- At `A = exp(π i / r)` with `r ≥ 3` odd the constant `κ = η ⟨ω⟩_{U₊}` is
`exp(-(3/r + (r+1)/4) π i)`. -/
theorem kappa_of_coe_eq {r : ℕ} (hr : Odd r) (h3 : 3 ≤ r) (A : ℂˣ)
    (hA : (A : ℂ) = cexp (π * I / r)) :
    kappa r A = cexp (-((3 / r + (r + 1) / 4) * π * I)) := by
  unfold kappa
  rw [eta_of_coe_eq hr A hA, levelColours_of_odd hr, ← mu_mul_colouredStabilizer_one hr h3 A hA,
    colouredStabilizer_range_eq_two_mul_even hr h3 A hA]
  push_cast
  ring

/-- There is a rational polynomial whose value at every `2r`-th root of unity `A` is
`κ² A ^ (6 + r (r + 1) / 2) - 1`. -/
theorem exists_aeval_eq_kappa_sq_mul_pow_sub_one {r : ℕ} (hr : 0 < r) :
    ∃ Q : ℚ[X], ∀ A : ℂˣ, (A : ℂ) ^ (2 * r) = 1 →
      aeval (A : ℂ) Q = kappa r A ^ 2 * (A : ℂ) ^ (6 + r * (r + 1) / 2) - 1 := by
  refine ⟨C (-(r : ℚ)⁻¹) * (X ^ 2 - X ^ (2 * (2 * r - 1))) ^ 2
    * (∑ i ∈ levelColours r, ((Chebyshev.S ℚ i).comp (-X ^ 2 - X ^ (2 * (2 * r - 1)))) ^ 2
        * ((-1) ^ i * X ^ (i * (i + 2)))) ^ 2 * X ^ (6 + r * (r + 1) / 2) - 1, fun A hA => ?_⟩
  have hinv : ((A : ℂ))⁻¹ = (A : ℂ) ^ (2 * r - 1) := by
    refine inv_eq_of_mul_eq_one_right ?_
    rw [← pow_succ', Nat.sub_add_cancel (by omega), hA]
  have hsq : (Real.sqrt r : ℂ) ^ 2 = r := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg r), Complex.ofReal_natCast]
  have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  have hsq0 : (Real.sqrt r : ℂ) ≠ 0 := by
    intro h
    rw [h] at hsq
    exact hr0 (by rw [← hsq]; simp)
  unfold kappa eta
  rw [colouredStabilizer_eq_sum]
  simp only [map_sub, map_mul, map_pow, map_one, map_neg, aeval_C, aeval_X, map_sum, aeval_comp,
    Chebyshev.aeval_S, zpow_one, twistFactor, Units.val_mul, Units.val_pow_eq_pow_val,
    Units.val_neg, Units.val_one, Units.val_inv_eq_inv_val, eq_ratCast, Rat.cast_inv,
    Rat.cast_natCast]
  rw [show (A : ℂ) ^ (2 * (2 * r - 1)) = ((A : ℂ)⁻¹) ^ 2 by rw [hinv, ← pow_mul, mul_comm]]
  rw [inv_pow]
  field_simp
  rw [hsq, Complex.I_sq]
  ring

/-- For `r ≥ 3` odd and a primitive `2r`-th root of unity `A`, the constant `κ = η ⟨ω⟩_{U₊}`
satisfies `κ² A ^ (6 + r (r + 1) / 2) = 1`. -/
theorem kappa_sq_mul_pow {r : ℕ} (hr : Odd r) (h3 : 3 ≤ r) (A : ℂˣ)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * r)) :
    kappa r A ^ 2 * (A : ℂ) ^ (6 + r * (r + 1) / 2) = 1 := by
  have hr0 : 0 < r := by omega
  have : NeZero (2 * r) := ⟨by omega⟩
  obtain ⟨Q, hQ⟩ := exists_aeval_eq_kappa_sq_mul_pow_sub_one hr0
  set A₀ : ℂˣ := Units.mk0 (cexp (π * I / r)) (Complex.exp_ne_zero _) with hA₀
  have hA₀c : (A₀ : ℂ) = cexp (π * I / r) := rfl
  have h0 : IsPrimitiveRoot (A₀ : ℂ) (2 * r) := by
    have h := Complex.isPrimitiveRoot_exp (2 * r) (by omega)
    have hrC : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr0.ne'
    rwa [show 2 * (π : ℂ) * I / ((2 * r : ℕ) : ℂ) = π * I / r by push_cast; field_simp] at h
  have hQ0 : aeval (A₀ : ℂ) Q = 0 := by
    rw [hQ A₀ h0.pow_eq_one, kappa_of_coe_eq hr h3 A₀ hA₀c, hA₀c, sub_eq_zero,
      ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
    obtain ⟨N, rfl⟩ := hr
    have hdiv : (2 * N + 1) * (2 * N + 1 + 1) / 2 = (2 * N + 1) * (N + 1) := by
      rw [show (2 * N + 1) * (2 * N + 1 + 1) = 2 * ((2 * N + 1) * (N + 1)) by ring]
      exact Nat.mul_div_cancel_left _ two_pos
    have hrC : ((2 * N + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr0.ne'
    rw [hdiv]
    convert Complex.exp_zero using 2
    push_cast at hrC ⊢
    field_simp
    ring
  obtain ⟨j, -, hj, hjA⟩ := h0.isPrimitiveRoot_iff.mp hA
  have h := h0.aeval_pow_eq_zero_of_coprime (by omega) hj hQ0
  rwa [hjA, hQ A hA.pow_eq_one, sub_eq_zero] at h

end WRT
