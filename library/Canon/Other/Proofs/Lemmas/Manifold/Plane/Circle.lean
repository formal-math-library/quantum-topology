import Canon.Other.Proofs.Skein.Curves
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic.LinearCombination

/-!
# Circles of the plane as simple closed curves
-/

noncomputable section

open scoped Manifold ContDiff
open Real

namespace Canon

/-- The unit circle of the plane. -/
def SimpleClosedCurve.unitCircle : SimpleClosedCurve 𝓘(ℝ, ℂ) ℂ where
  toFun t := Complex.exp (2 * π * t * Complex.I)
  contMDiff_toFun :=
    (((contDiff_const.mul Complex.ofRealCLM.contDiff).mul contDiff_const).cexp).contMDiff
  periodic t := by
    dsimp only
    rw [show (2 * π * ((t + 1 : ℝ) : ℂ) * Complex.I) =
      2 * π * t * Complex.I + 2 * π * Complex.I by push_cast; ring]
    exact Complex.exp_periodic _
  injective_mod s t h := by
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h.symm
    refine ⟨n, ?_⟩
    have : (2 * π * Complex.I) * (t : ℂ) = (2 * π * Complex.I) * ((s + n : ℝ) : ℂ) := by
      push_cast; linear_combination hn
    exact_mod_cast mul_left_cancel₀ (by simp [Real.pi_ne_zero]) this
  immersion t h := by
    rw [mfderiv_eq_fderiv] at h
    have hd : HasDerivAt (fun u : ℝ => Complex.exp (2 * π * u * Complex.I))
        (Complex.exp (2 * π * t * Complex.I) * (2 * π * Complex.I)) t := by
      simpa using
        ((((hasDerivAt_id t).ofReal_comp.const_mul (2 * π : ℂ)).mul_const Complex.I).cexp)
    have h2 := congrArg (fun L : ℝ →L[ℝ] ℂ => L 1) hd.hasFDerivAt.fderiv
    simp only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] at h2
    exact mul_ne_zero (Complex.exp_ne_zero _) Complex.two_pi_I_ne_zero (h2.symm.trans h)

/-- The circle of centre `c` and radius `|r|` in the plane. -/
def SimpleClosedCurve.roundCircle (c : ℂ) (r : ℝ) (hr : r ≠ 0) :
    SimpleClosedCurve 𝓘(ℝ, ℂ) ℂ where
  toFun t := c + r * unitCircle t
  contMDiff_toFun :=
    ((contDiff_const.add (contDiff_const.mul contDiff_id)).contMDiff
      (f := fun z : ℂ => c + r * z)).comp unitCircle.contMDiff_toFun
  periodic t := congrArg (fun z : ℂ => c + r * z) (unitCircle.periodic t)
  injective_mod s t h :=
    unitCircle.injective_mod s t (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr)
      (add_left_cancel h))
  immersion t h := by
    rw [mfderiv_eq_fderiv] at h
    have hd : HasDerivAt (fun u : ℝ => c + r * Complex.exp (2 * π * u * Complex.I))
        (r * (Complex.exp (2 * π * t * Complex.I) * (2 * π * Complex.I))) t := by
      simpa using
        (((((hasDerivAt_id t).ofReal_comp.const_mul (2 * π : ℂ)).mul_const
          Complex.I).cexp).const_mul (r : ℂ)).const_add c
    have h2 := congrArg (fun L : ℝ →L[ℝ] ℂ => L 1) hd.hasFDerivAt.fderiv
    simp only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] at h2
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 hr)
      (mul_ne_zero (Complex.exp_ne_zero _) Complex.two_pi_I_ne_zero) (h2.symm.trans h)

theorem SimpleClosedCurve.norm_unitCircle (t : ℝ) : ‖unitCircle t‖ = 1 := by
  simp [unitCircle, Complex.norm_exp]

end Canon

end
