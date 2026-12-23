/-
The linearised flow along the core of a tube.
-/
import Canon.Lemmas.FloerApplications.Taubes.Fredholm.CutSolution
import Canon.Lemmas.SeibergWitten.VortexLine.Tube

/-!
# The linearised flow along the core of a tube

The linearised flow along a closed orbit is the term of order zero of a Cauchy-Riemann equation on
the cylinder over the orbit. We scale the cylinder to circumference one.

## Main definition

* `SeibergWitten.VortexSurface.coreLoop`: the term of order zero.

## Main results

* `SeibergWitten.VortexSurface.isSymmetricLoop_coreLoop`: it is symmetric.
* `SeibergWitten.VortexSurface.isNondegenerate_coreLoop`: it is nondegenerate if the orbit is.
-/

open Complex EmbeddedContact.Ends FarFloer.Taubes Function Manifold SeibergWitten.VortexLine
open scoped ComplexConjugate ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} (T : LinearTube e)

/-- The linearised flow along the core of a tube, as a term of order zero in the equation on the
cylinder of circumference one. -/
def coreLoop (t : ℝ) : ℂ →L[ℝ] ℂ :=
  (T.period * T.rotation (T.period * t)) • ContinuousLinearMap.id ℝ ℂ -
    (I * T.period * T.shear (T.period * t)) • (conjCLE : ℂ →L[ℝ] ℂ)

theorem coreLoop_apply (t : ℝ) (z : ℂ) : coreLoop T t z =
    -(I * T.period * flow (T.rotation (T.period * t)) (T.shear (T.period * t)) z) := by
  simp [coreLoop, flow]
  linear_combination T.period * T.rotation (T.period * t) * z * I_mul_I

theorem isSymmetricLoop_coreLoop : IsSymmetricLoop (coreLoop T) := by
  have h1 (t : ℝ) : T.period * (t + 1) = T.period * t + T.period := by ring
  refine ⟨?_, fun t => ?_, fun t z w => ?_⟩
  · have h2 : ContDiff ℝ ∞ fun t : ℝ => T.period * t := contDiff_const.mul contDiff_id
    exact ((contDiff_const.mul (T.contDiff_rotation.comp h2)).smul contDiff_const).sub
      ((contDiff_const.mul (T.contDiff_shear.comp h2)).smul contDiff_const)
  · rw [coreLoop, h1, T.rotation_add, T.shear_add, coreLoop]
  · simp [coreLoop, real_inner_eq_re_inner]
    ring

theorem isNondegenerate_coreLoop (hT : T.IsNondegenerate) :
    IsNondegeneratePotential (coreLoop T) := by
  intro ξ hξ hξ1 hξ0
  have hp := T.period_pos.ne'
  have hp' : (T.period : ℂ) ≠ 0 := ofReal_ne_zero.2 hp
  have h1 := hT (fun y => ξ (y / T.period)) (fun y => ?_) fun y => ?_
  · funext t
    have h2 := congrFun h1 (T.period * t)
    simp only [mul_div_cancel_left₀ _ hp] at h2
    exact h2
  · have h1 := hξ0 (y / T.period)
    rw [coreLoop_apply, mul_div_cancel₀ _ hp, mul_assoc I, ← mul_neg, ← mul_add, mul_eq_zero] at h1
    have h2 := h1.resolve_left I_ne_zero
    have h3 := (hξ (y / T.period)).hasDerivAt.scomp y ((hasDerivAt_id y).div_const T.period)
    refine h3.congr_deriv ?_
    rw [real_smul, eq_neg_of_add_eq_zero_left h2, neg_neg]
    push_cast
    field_simp
  · rw [add_div, div_self hp]
    exact hξ1 _

end SeibergWitten.VortexSurface
