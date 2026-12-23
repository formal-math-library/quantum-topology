/-
Further properties of the series of complete functions given by values of the power sums.
-/
import Canon.Lemmas.SymmetricFunction.Exponential
import Mathlib.RingTheory.Derivation.Basic

/-!
# Homomorphisms, derivations and one variable

Newton's recursion commutes with ring homomorphisms, a derivation differentiates the series
`exp (∑ p_k t^k / k)` as an exponential, and the power sums `-x^k` give the series `1 - x t`.

## Main results

* `SymmetricFunction.ringHom_completeOfPowerSum`
* `SymmetricFunction.eq_C_mul_completeSeries`: the solutions with any constant term.
* `SymmetricFunction.derivation_completeOfPowerSum`
* `SymmetricFunction.completeSeries_neg_pow`
-/

noncomputable section

namespace SymmetricFunction

open PowerSeries Finset

variable {K : Type*} [CommRing K] [Algebra ℚ K]

/-- Newton's recursion commutes with ring homomorphisms. -/
theorem ringHom_completeOfPowerSum {L : Type*} [CommRing L] [Algebra ℚ L] (f : K →+* L)
    (p : ℕ → K) (n : ℕ) : f (completeOfPowerSum p n) = completeOfPowerSum (fun j => f (p j)) n :=
  map_completeOfPowerSum f.toRatAlgHom p n

theorem coeff_completeSeries (p : ℕ → K) (n : ℕ) :
    coeff n (completeSeries p) = completeOfPowerSum p n :=
  coeff_mk _ _

/-- A natural number other than zero can be cancelled. -/
theorem eq_zero_of_natCast_mul {n : ℕ} (hn : n ≠ 0) {x : K} (h : (n : K) * x = 0) : x = 0 := by
  have h' := congrArg (fun y => (n : ℚ)⁻¹ • y) h
  simp only [smul_zero] at h'
  rwa [← map_natCast (algebraMap ℚ K) n, ← Algebra.smul_def, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 hn), one_smul] at h'

/-- The differential equation has one solution for each constant term. -/
theorem eq_C_mul_completeSeries {p : ℕ → K} {F : PowerSeries K}
    (h : d⁄dX K F = powerSumSeries p * F) : F = C (constantCoeff F) * completeSeries p := by
  have h' := eq_completeSeries (f := F + C (1 - constantCoeff F) * completeSeries p) (p := p)
    (by simp) (by
      rw [map_add, h, Derivation.leibniz, derivative_C, smul_zero, add_zero, smul_eq_mul,
        derivative_completeSeries]
      ring)
  rw [map_sub, map_one] at h'
  linear_combination h'

/-- A derivation of the values differentiates the series as an exponential. -/
theorem derivation_completeOfPowerSum (D : Derivation ℚ K K) (p : ℕ → K) (n : ℕ) :
    D (completeOfPowerSum p n) = ∑ x ∈ antidiagonal n,
      ((x.1 : ℚ)⁻¹ • D (p x.1)) * completeOfPowerSum p x.2 := by
  set M : PowerSeries K := PowerSeries.mk fun k => (k : ℚ)⁻¹ • D (p k) with hM
  have hM' : d⁄dX K M = PowerSeries.mk fun m => D (p (m + 1)) := by
    ext m
    rw [coeff_derivative, hM, coeff_mk, coeff_mk, mul_comm, ← Nat.cast_add_one,
      ← map_natCast (algebraMap ℚ K) (m + 1), ← Algebra.smul_def, smul_smul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.2 m.succ_ne_zero), one_smul]
  have hD : d⁄dX K (PowerSeries.mk fun n => D (completeOfPowerSum p n)) =
      d⁄dX K M * completeSeries p +
        powerSumSeries p * PowerSeries.mk (fun n => D (completeOfPowerSum p n)) := by
    ext m
    have e := congrArg D (succ_mul_completeOfPowerSum p m)
    simp only [map_sum, Derivation.leibniz, map_add, Derivation.map_natCast,
      Derivation.map_one_eq_zero, smul_eq_mul, mul_zero, add_zero] at e
    rw [map_add, coeff_derivative, coeff_mk, mul_comm, e, hM', coeff_mul, coeff_mul,
      Nat.sum_antidiagonal_eq_sum_range_succ fun i j =>
        coeff i (PowerSeries.mk fun m => D (p (m + 1))) * coeff j (completeSeries p),
      Nat.sum_antidiagonal_eq_sum_range_succ fun i j =>
        coeff i (powerSumSeries p) * coeff j (PowerSeries.mk fun n => D (completeOfPowerSum p n)),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [powerSumSeries, completeSeries, coeff_mk]
    ring
  set Z := PowerSeries.mk (fun n => D (completeOfPowerSum p n)) - M * completeSeries p with hZ
  have hz : Z = 0 := by
    have hθ : d⁄dX K Z = powerSumSeries p * Z := by
      rw [hZ, map_sub, hD, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
        derivative_completeSeries]
      ring
    rw [eq_C_mul_completeSeries hθ]
    simp [hZ, hM, completeOfPowerSum]
  have := congrArg (coeff n) (sub_eq_zero.1 (hZ ▸ hz :
    PowerSeries.mk (fun n => D (completeOfPowerSum p n)) - M * completeSeries p = 0))
  simpa [coeff_mul, hM, completeSeries] using this

/-- The series of one factor `1 - x t`. -/
theorem completeSeries_neg_pow (x : K) :
    completeSeries (fun k => -x ^ k) = 1 - C x * X := by
  refine (eq_completeSeries (by simp) ?_).symm
  ext n
  rw [mul_sub, mul_one, coeff_derivative, map_sub, map_sub]
  cases n with
  | zero => simp [powerSumSeries]
  | succ n =>
    rw [coeff_succ_mul_X, ← mul_assoc, coeff_succ_mul_X, coeff_mul_C]
    simp only [powerSumSeries, coeff_mk, coeff_C, coeff_one, Nat.add_eq_zero_iff, one_ne_zero,
      and_false, if_false]
    ring

end SymmetricFunction
