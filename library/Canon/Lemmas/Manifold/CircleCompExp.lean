/-
Maps of the circle whose composite with `t ↦ exp (i t)` is a smooth curve.
-/
import Canon.Lemmas.Manifold.DoublePointCurve

/-!
# Smooth maps of the circle through the exponential parametrisation

A map `f` of the unit circle to a normed space is often given through the periodic curve
`t ↦ f (exp (i t))` on the real line.  If that curve is smooth, then `f` is a smooth map of
manifolds, so the statements on differentials of maps of the circle apply to it.

## Main results

* `Manifold.contMDiff_circle_of_contDiff_comp_exp`: `f` is smooth if `t ↦ f (exp (i t))` is.
* `Manifold.mdifferentiable_circle_of_contDiff_comp_exp`: `f` is then differentiable.
-/

open scoped Manifold ContDiff

namespace Manifold

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A map `f` of the circle to a normed space is smooth if the curve `t ↦ f (exp (i t))` is
smooth. -/
theorem contMDiff_circle_of_contDiff_comp_exp {f : Circle → F}
    (hf : ContDiff ℝ ∞ fun t => f (Circle.exp t)) : ContMDiff (𝓡 1) 𝓘(ℝ, F) ∞ f := by
  have hper : Function.Periodic (f ∘ Circle.exp) (2 * Real.pi) := fun t => by
    simp only [Function.comp_apply, Circle.periodic_exp t]
  have h := contMDiff_circleDescent_of_contDiff (γ := f ∘ Circle.exp) hf hper
  rwa [circleDescent_comp_exp] at h

/-- A map `f` of the circle to a normed space is differentiable if the curve
`t ↦ f (exp (i t))` is smooth. -/
theorem mdifferentiable_circle_of_contDiff_comp_exp {f : Circle → F}
    (hf : ContDiff ℝ ∞ fun t => f (Circle.exp t)) : MDifferentiable (𝓡 1) 𝓘(ℝ, F) f :=
  (contMDiff_circle_of_contDiff_comp_exp hf).mdifferentiable (by simp)

end Manifold
