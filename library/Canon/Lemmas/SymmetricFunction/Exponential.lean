/-
The series of complete functions as the exponential of the power sums.
-/
import Canon.Lemmas.TopologicalVertex.Expansion
import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# Exponential of power sums

The series `H(t) = ∑ h_n t^n` of Newton's recursion is the solution of `H' = P H`, `H(0) = 1`
with `P = ∑ p_(n+1) t^n`, so adding power sums multiplies the series.

## Main results

* `SymmetricFunction.eq_completeSeries`: uniqueness of the solution.
* `SymmetricFunction.completeSeries_add`: sums of power sums give products.
* `SymmetricFunction.completeOfPowerSum_scale`: `c^k p_k` gives `c^n h_n`.
-/

noncomputable section

namespace SymmetricFunction

open PowerSeries

variable {K : Type*} [CommRing K] [Algebra ℚ K]

/-- The series of the complete functions given by values of the power sums. -/
def completeSeries (p : ℕ → K) : PowerSeries K :=
  PowerSeries.mk (completeOfPowerSum p)

/-- The series `∑ p_(n+1) t^n`. -/
def powerSumSeries (p : ℕ → K) : PowerSeries K :=
  PowerSeries.mk fun n => p (n + 1)

/-- Newton's recursion in the form without denominators. -/
theorem succ_mul_completeOfPowerSum (p : ℕ → K) (k : ℕ) :
    ((k : K) + 1) * completeOfPowerSum p (k + 1) =
      ∑ i ∈ Finset.range (k + 1), p (i + 1) * completeOfPowerSum p (k - i) := by
  rw [completeOfPowerSum, Fin.sum_univ_eq_sum_range (fun i => p (i + 1) *
    completeOfPowerSum p (k - i)), Algebra.smul_def, ← mul_assoc,
    show ((k : K) + 1) = algebraMap ℚ K ((k : ℚ) + 1) by simp, ← map_mul,
    mul_inv_cancel₀ (Nat.cast_add_one_ne_zero k), map_one, one_mul]

/-- The series starts with `1`. -/
@[simp]
theorem constantCoeff_completeSeries (p : ℕ → K) : constantCoeff (completeSeries p) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, completeSeries, coeff_mk, completeOfPowerSum]

/-- The differential equation of the series. -/
theorem derivative_completeSeries (p : ℕ → K) :
    d⁄dX K (completeSeries p) = powerSumSeries p * completeSeries p := by
  ext n
  rw [coeff_derivative, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    fun i j => coeff i (powerSumSeries p) * coeff j (completeSeries p)]
  simp only [powerSumSeries, completeSeries, coeff_mk]
  rw [mul_comm, succ_mul_completeOfPowerSum]

/-- The differential equation with the initial value `1` determines the series. -/
theorem eq_completeSeries {p : ℕ → K} {f : PowerSeries K} (h0 : constantCoeff f = 1)
    (hD : d⁄dX K f = powerSumSeries p * f) : f = completeSeries p := by
  ext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero =>
      rw [coeff_zero_eq_constantCoeff_apply, h0, coeff_zero_eq_constantCoeff_apply,
        constantCoeff_completeSeries]
    | succ n =>
      have h1 := congrArg (coeff n) hD
      have h2 := congrArg (coeff n) (derivative_completeSeries p)
      rw [coeff_derivative, coeff_mul] at h1 h2
      have hs : coeff (n + 1) f * ((n : K) + 1) =
          coeff (n + 1) (completeSeries p) * ((n : K) + 1) := by
        rw [h1, h2]
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [ih x.2 (by have := Finset.HasAntidiagonal.mem_antidiagonal.1 hx; omega)]
      have hu : IsUnit ((n : K) + 1) := by
        rw [show ((n : K) + 1) = algebraMap ℚ K ((n : ℚ) + 1) by simp]
        exact (isUnit_iff_ne_zero.2 (Nat.cast_add_one_ne_zero n)).map _
      exact hu.mul_left_inj.1 hs

/-- Adding the power sums multiplies the series. -/
theorem completeSeries_add (p p' : ℕ → K) :
    completeSeries (p + p') = completeSeries p * completeSeries p' := by
  refine (eq_completeSeries (by simp) ?_).symm
  rw [Derivation.leibniz, derivative_completeSeries, derivative_completeSeries,
    show powerSumSeries (p + p') = powerSumSeries p + powerSumSeries p' by
      ext n; simp [powerSumSeries]]
  simp only [smul_eq_mul]
  ring

/-- The complete functions of a sum of power sums. -/
theorem completeOfPowerSum_add (p p' : ℕ → K) (n : ℕ) :
    completeOfPowerSum (fun k => p k + p' k) n =
      ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, completeOfPowerSum p x.1 * completeOfPowerSum p' x.2 := by
  have h := congrArg (coeff n) (completeSeries_add p p')
  rw [coeff_mul] at h
  simpa [completeSeries, Pi.add_def] using h

/-- Without power sums only `h₀ = 1` remains. -/
theorem completeOfPowerSum_zero_fun (n : ℕ) :
    completeOfPowerSum (fun _ => (0 : K)) n = if n = 0 then 1 else 0 := by
  have h : completeSeries (fun _ => (0 : K)) = 1 := by
    refine (eq_completeSeries (by simp) ?_).symm
    rw [show powerSumSeries (fun _ => (0 : K)) = 0 by ext m; simp [powerSumSeries]]
    simp
  simpa [completeSeries, coeff_one] using congrArg (coeff n) h

/-- Scaling `p_k` by `c^k` scales `h_n` by `c^n`. -/
theorem completeOfPowerSum_scale (c : K) (p : ℕ → K) (n : ℕ) :
    completeOfPowerSum (fun k => c ^ k * p k) n = c ^ n * completeOfPowerSum p n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simp [completeOfPowerSum]
    | succ n =>
      rw [completeOfPowerSum, completeOfPowerSum, Algebra.mul_smul_comm, Finset.mul_sum]
      refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
      rw [ih _ (by omega), mul_mul_mul_comm, ← pow_add]
      congr 2
      omega

end SymmetricFunction
