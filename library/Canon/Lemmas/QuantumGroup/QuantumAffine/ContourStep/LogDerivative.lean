import Canon.Lemmas.QuantumGroup.QuantumAffine.ContourStep.ExpSeries
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Meromorphic.Basic

/-!
# Logarithmic derivatives of matrices of functions

The logarithmic derivative `M z ⁻¹ M' z` of a matrix of meromorphic functions is meromorphic, and
analytic where `M` is analytic and invertible.  For `M = K exp G`, with commuting values of `G`, it
is the derivative of `G`.

## Main definitions

* `QuantumGroup.QuantumAffine.ContourStep.matrixLogDeriv`

## Main results

* `QuantumGroup.QuantumAffine.ContourStep.matrixLogDeriv_eq`
-/

noncomputable section

open Filter Topology Matrix

namespace QuantumGroup.QuantumAffine.ContourStep

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- The logarithmic derivative `M z ⁻¹ M' z` of a matrix of functions. -/
def matrixLogDeriv (M : ℂ → Matrix m m ℂ) (z : ℂ) : Matrix m m ℂ :=
  (M z)⁻¹ * .of fun s t => deriv (fun y => M y s t) z

variable {M : ℂ → Matrix m m ℂ} {z : ℂ}

/-- The determinant of a matrix of meromorphic functions is meromorphic. -/
theorem meromorphicAt_det (h : ∀ s t, MeromorphicAt (fun y => M y s t) z) :
    MeromorphicAt (fun y => (M y).det) z := by
  simp only [det_apply', ← smul_eq_mul (a := ((_ : ℤ) : ℂ))]
  exact MeromorphicAt.fun_sum fun σ _ => (MeromorphicAt.const _ z).fun_smul
    (MeromorphicAt.fun_prod fun i _ => h _ _)

/-- The determinant of a matrix of analytic functions is analytic. -/
theorem analyticAt_det (h : ∀ s t, AnalyticAt ℂ (fun y => M y s t) z) :
    AnalyticAt ℂ (fun y => (M y).det) z := by
  simp only [det_apply']
  exact Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.fun_mul
    (Finset.analyticAt_fun_prod _ fun i _ => h _ _)

/-- The logarithmic derivative is meromorphic. -/
theorem meromorphicAt_matrixLogDeriv (h : ∀ s t, MeromorphicAt (fun y => M y s t) z) (s t : m) :
    MeromorphicAt (fun y => matrixLogDeriv M y s t) z := by
  simp only [matrixLogDeriv, mul_apply, of_apply, Matrix.inv_def, Matrix.smul_apply, smul_eq_mul,
    Ring.inverse_eq_inv', adjugate_apply]
  refine MeromorphicAt.fun_sum fun u _ => ((meromorphicAt_det h).fun_inv.fun_mul
    (meromorphicAt_det fun s' t' => ?_)).fun_mul (h u t).deriv
  by_cases hs : s' = u
  · subst hs
    simp
  · simpa [updateRow_ne hs] using h s' t'

/-- The logarithmic derivative is analytic where the matrix is analytic and invertible. -/
theorem analyticAt_matrixLogDeriv (h : ∀ s t, AnalyticAt ℂ (fun y => M y s t) z)
    (hM : IsUnit (M z)) (s t : m) : AnalyticAt ℂ (fun y => matrixLogDeriv M y s t) z := by
  simp only [matrixLogDeriv, mul_apply, of_apply, Matrix.inv_def, Matrix.smul_apply, smul_eq_mul,
    Ring.inverse_eq_inv', adjugate_apply]
  refine Finset.analyticAt_fun_sum _ fun u _ => (((analyticAt_det h).fun_inv
    ((isUnit_iff_isUnit_det _).1 hM).ne_zero).fun_mul
      (analyticAt_det fun s' t' => ?_)).fun_mul (h u t).deriv
  by_cases hs : s' = u
  · subst hs
    simpa using analyticAt_const
  · simpa [updateRow_ne hs] using h s' t'

open scoped Matrix.Norms.Operator

omit [DecidableEq m] in
/-- The derivative of a matrix of functions, entry by entry. -/
theorem hasDerivAt_entry {M' : Matrix m m ℂ} (h : HasDerivAt M M' z) (s t : m) :
    HasDerivAt (fun y => M y s t) (M' s t) z :=
  (LinearMap.toContinuousLinearMap (entryLinearMap ℂ ℂ s t)).hasFDerivAt.comp_hasDerivAt z h

/-- **The logarithmic derivative of an exponential.** -/
theorem matrixLogDeriv_eq {K : Matrix m m ℂ} (hK : IsUnit K) {G : ℂ → Matrix m m ℂ}
    {G' : Matrix m m ℂ} (hG : HasDerivAt G G' z) (hc : ∀ x y, Commute (G x) (G y))
    (hM : M =ᶠ[𝓝 z] fun y => K * NormedSpace.exp (G y)) : matrixLogDeriv M z = G' := by
  have h := ((hasDerivAt_exp_of_commute hG
    (.of_forall (hc z))).const_mul K).congr_of_eventuallyEq hM
  have he : IsUnit (NormedSpace.exp (G z)) := by
    let : NormedAlgebra ℚ (Matrix m m ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
    exact NormedSpace.isUnit_exp _
  have hd : (of fun s t => deriv (fun y => M y s t) z) = M z * G' := by
    ext s t
    rw [of_apply, (hasDerivAt_entry h s t).deriv, hM.eq_of_nhds, mul_assoc]
    rfl
  rw [matrixLogDeriv, hd, nonsing_inv_mul_cancel_left]
  rw [hM.eq_of_nhds]
  exact (isUnit_iff_isUnit_det _).1 (hK.mul he)

end QuantumGroup.QuantumAffine.ContourStep
