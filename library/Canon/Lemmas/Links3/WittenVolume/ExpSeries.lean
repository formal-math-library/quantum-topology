import Canon.Lemmas.Lie.MatrixGroup.ExpDerivative
import Canon.Lemmas.WittenVolume.ExpHaar
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The derivative of the exponential as a series in the adjoint action

In a real Banach algebra the derivative of the exponential at `Y`, read by left translation, is
`(1 - exp (-ad Y)) / ad Y = ∑ (-1) ^ n / (n + 1)! • ad Y ^ n`.

## Main results

* `Published3.ExpSeries.hasSum_integral_exp_neg_smul`: the integral of `exp (-u T)` from `0` to `1`.
* `Published3.ExpSeries.hasSum_exp_neg_mul_fderiv_exp`: the derivative of the exponential.
-/

namespace Published3.ExpSeries

open Filter MeasureTheory NormedSpace Topology WittenVolume

section Algebra

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]

/-- The integral of `exp (-u T)` over the unit interval is a power series in `T`. -/
theorem hasSum_integral_exp_neg_smul (T : 𝔸) :
    HasSum (fun n : ℕ => ((-1) ^ n / (n + 1).factorial : ℝ) • T ^ n)
      (∫ u in (0 : ℝ)..1, exp ((-u) • T)) := by
  let f (n : ℕ) : C(ℝ, 𝔸) := ⟨fun u => ((-u) ^ n / n.factorial : ℝ) • T ^ n, by fun_prop⟩
  have hf (n : ℕ) : ∫ u in (0 : ℝ)..1, f n u = ((-1) ^ n / (n + 1).factorial : ℝ) • T ^ n := by
    show ∫ u in (0 : ℝ)..1, ((-u) ^ n / n.factorial : ℝ) • T ^ n = _
    rw [intervalIntegral.integral_smul_const]
    congr 1
    have h (u : ℝ) : (-u) ^ n / n.factorial = (-1) ^ n / n.factorial * u ^ n := by
      rw [neg_pow u]
      ring
    rw [intervalIntegral.integral_congr fun u _ => h u, intervalIntegral.integral_const_mul,
      integral_pow]
    push_cast [Nat.factorial_succ]
    field_simp
    simp
  have hs : Summable fun n => ‖(f n).restrict (⟨Set.uIcc 0 1, isCompact_uIcc⟩ :
      TopologicalSpace.Compacts ℝ)‖ := by
    refine (norm_expSeries_summable' (𝕂 := ℝ) T).of_nonneg_of_le (fun _ => norm_nonneg _)
      fun n => ?_
    refine (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun u => ?_
    have hu : |(u : ℝ)| ≤ 1 := by
      have h := u.2
      simp only [TopologicalSpace.Compacts.coe_mk, Set.uIcc_of_le (zero_le_one' ℝ)] at h
      exact abs_le.2 ⟨by linarith [h.1], h.2⟩
    show ‖((-(u : ℝ)) ^ n / n.factorial : ℝ) • T ^ n‖ ≤ _
    rw [norm_smul, norm_smul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [norm_div, norm_pow, norm_neg, norm_inv, ← one_div]
    exact div_le_div_of_nonneg_right (pow_le_one₀ (norm_nonneg _) hu) (norm_nonneg _)
  have h := intervalIntegral.hasSum_intervalIntegral_of_summable_norm (a := 0) (b := 1) hs
  simp only [hf] at h
  have he (u : ℝ) : ∑' n, f n u = exp ((-u) • T) := by
    rw [exp_eq_tsum ℝ]
    refine tsum_congr fun n => ?_
    show ((-u) ^ n / n.factorial : ℝ) • T ^ n = _
    rw [smul_pow, smul_smul, div_eq_inv_mul]
  simpa only [he] using h

/-- The commutator with an element, as a bounded operator. -/
noncomputable def commutatorCLM (Y : 𝔸) : 𝔸 →L[ℝ] 𝔸 :=
  ContinuousLinearMap.mul ℝ 𝔸 Y - (ContinuousLinearMap.mul ℝ 𝔸).flip Y

omit [CompleteSpace 𝔸] in
/-- The commutator with an element. -/
theorem commutatorCLM_apply (Y W : 𝔸) : commutatorCLM Y W = Y * W - W * Y := rfl

/-- The exponential of the commutator is conjugation by the exponential. -/
theorem exp_neg_smul_commutatorCLM (Y W : 𝔸) (u : ℝ) :
    exp ((-u) • commutatorCLM Y) W = exp ((-u) • Y) * W * exp (u • Y) := by
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  have h2 (u : ℝ) : HasDerivAt (fun u : ℝ => exp (u • -commutatorCLM Y) W)
      (-(commutatorCLM Y (exp (u • -commutatorCLM Y) W))) u := by
    simpa using (hasDerivAt_exp_smul_const' (-commutatorCLM Y) u).clm_apply (hasDerivAt_const u W)
  have hΨ (u : ℝ) : HasDerivAt
      (fun u : ℝ => exp (u • Y) * exp (u • -commutatorCLM Y) W * exp (u • -Y)) 0 u := by
    refine (((hasDerivAt_exp_smul_const Y u).mul (h2 u)).mul
      (hasDerivAt_exp_smul_const' (-Y) u)).congr_deriv ?_
    rw [commutatorCLM_apply]
    simp only [Pi.mul_apply]
    noncomm_ring
  have h0 := is_const_of_deriv_eq_zero (fun u => (hΨ u).differentiableAt)
    (fun u => (hΨ u).deriv) u 0
  simp only [zero_smul, neg_zero, exp_zero, one_mul, mul_one, one_apply_eq_self, smul_neg] at h0
  rw [neg_smul u Y, show (-u) • commutatorCLM Y = -(u • commutatorCLM Y) from
    neg_smul u (commutatorCLM Y)]
  conv_rhs => rw [← h0]
  simp only [mul_assoc, exp_neg_mul_exp, mul_one]
  rw [← mul_assoc, exp_neg_mul_exp, one_mul]

/-- **The derivative of the exponential**, read by left translation, as a series in the commutator
with the base point. -/
theorem hasSum_exp_neg_mul_fderiv_exp (Y W : 𝔸) :
    HasSum (fun n : ℕ => ((-1) ^ n / (n + 1).factorial : ℝ) • (commutatorCLM Y ^ n) W)
      (exp (-Y) * fderiv ℝ exp Y W) := by
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  have hline : HasDerivAt (fun ε : ℝ => exp (Y + ε • W)) (fderiv ℝ exp Y W) 0 := by
    have h1 : HasDerivAt (fun ε : ℝ => Y + ε • W) W 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const W).const_add Y
    exact HasFDerivAt.comp_hasDerivAt_of_eq 0
      (exp_analytic (𝕂 := ℝ) Y).differentiableAt.hasFDerivAt h1 (by simp)
  have hi : IntervalIntegrable (fun u : ℝ => exp ((-u) • commutatorCLM Y)) volume 0 1 :=
    ((continuous_exp_smul (commutatorCLM Y)).comp continuous_neg).intervalIntegrable 0 1
  have h := (ContinuousLinearMap.apply ℝ 𝔸 W).hasSum
    (hasSum_integral_exp_neg_smul (commutatorCLM Y))
  rw [hline.unique (hasDerivAt_exp_line Y W), ← mul_assoc, exp_neg_mul_exp, one_mul]
  rw [ContinuousLinearMap.apply_apply, ContinuousLinearMap.intervalIntegral_apply hi] at h
  simp only [exp_neg_smul_commutatorCLM] at h
  exact h

end Algebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  {𝔤 : LieSubalgebra ℝ 𝔸}

/-- The derivative of the exponential on a Lie subalgebra, as a series in the adjoint action. -/
theorem hasSum_dexpLeft (Y W : 𝔤) :
    HasSum (fun n : ℕ => ((-1) ^ n / (n + 1).factorial : ℝ) • (LieAlgebra.ad ℝ 𝔤 Y ^ n) W)
      (dexpLeft 𝔤.toSubmodule Y W) := by
  have : CompleteSpace 𝔸 := FiniteDimensional.complete ℝ 𝔸
  have hn (n : ℕ) : (commutatorCLM (Y : 𝔸) ^ n) W = ((LieAlgebra.ad ℝ 𝔤 Y ^ n) W : 𝔤) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', pow_succ', mul_apply_eq_comp, ih, Module.End.mul_apply]
      rfl
  have h := (proj 𝔤.toSubmodule).hasSum (hasSum_exp_neg_mul_fderiv_exp (Y : 𝔸) (W : 𝔸))
  simp only [map_smul, hn, proj_apply] at h
  exact h

/-- The series of matrices has the determinant of the derivative of the exponential. -/
theorem abs_det_tsum_eq_expDensity {ν : Type*} [Fintype ν] [DecidableEq ν]
    (b : Module.Basis ν ℝ 𝔤) (Y : 𝔤) :
    |(∑' n : ℕ, ((-1) ^ n / (n + 1).factorial : ℝ) •
      LinearMap.toMatrix b b (LieAlgebra.ad ℝ 𝔤 Y) ^ n).det| = expDensity 𝔤.toSubmodule Y := by
  have h : HasSum (fun n : ℕ => ((-1) ^ n / (n + 1).factorial : ℝ) •
      LinearMap.toMatrix b b (LieAlgebra.ad ℝ 𝔤 Y) ^ n)
      (LinearMap.toMatrix b b (dexpLeft 𝔤.toSubmodule Y).toLinearMap) := by
    refine Pi.hasSum.2 fun i => Pi.hasSum.2 fun j => ?_
    have h := (LinearMap.toContinuousLinearMap (b.coord i)).hasSum (hasSum_dexpLeft Y (b j))
    simp only [LinearMap.toMatrix_pow, Matrix.smul_apply, LinearMap.toMatrix_apply]
    simpa using h
  rw [h.tsum_eq, expDensity, ContinuousLinearMap.det, LinearMap.det_toMatrix]

end Published3.ExpSeries
