/-
Pullbacks that agree.
-/
import Canon.Lemmas.Manifold.DifferentialForm.Pullback

/-!
# Pullbacks that agree

The pullback of a form at a point depends on the form and the map near the point.
-/

open scoped Topology

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ}

/-- A pull-back depends only on the value of the form at the image. -/
theorem pullback_apply_congr {η η' : (y : N) → TangentSpace I' y [⋀^Fin k]→L[ℝ] V} {f : M → N}
    {x : M} (h : η (f x) = η' (f x)) : pullback I I' f η x = pullback I I' f η' x := by
  refine ContinuousAlternatingMap.ext fun w => ?_
  rw [pullback_apply, pullback_apply, h]

/-- A pull-back depends only on the germ of the map. -/
theorem pullback_eq_of_eventuallyEq (η : (y : N) → TangentSpace I' y [⋀^Fin k]→L[ℝ] V)
    {f g : M → N} {x : M} (h : f =ᶠ[𝓝 x] g) : pullback I I' f η x = pullback I I' g η x := by
  refine ContinuousAlternatingMap.ext fun w => ?_
  have hm : (mfderiv I I' f x : E →L[ℝ] E') = mfderiv I I' g x := h.mfderiv_eq
  show η (f x) (fun i => (mfderiv I I' f x : E →L[ℝ] E') (w i)) =
    η (g x) (fun i => (mfderiv I I' g x : E →L[ℝ] E') (w i))
  rw [hm, h.self_of_nhds]

/-- The pull-back by the identity. -/
theorem pullback_id_at (η : (y : M) → TangentSpace I y [⋀^Fin k]→L[ℝ] V) (x : M) :
    pullback I I (fun y : M => y) η x = η x := by
  refine ContinuousAlternatingMap.ext fun w => ?_
  rw [pullback_apply]
  exact congrArg (η x) (funext fun i => congrArg (fun L => L (w i)) (mfderiv_id (I := I)))

end Manifold

end
