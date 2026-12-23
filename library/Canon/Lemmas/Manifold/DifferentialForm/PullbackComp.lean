/-
Pull-backs of differential forms along compositions.
-/
import Canon.Lemmas.Manifold.DifferentialForm.Pullback

/-!
# Pull-backs along compositions

The pull-back of a form along a composition is a pull-back of a pull-back, and at a point it depends
only on the map near this point.

## Main results

* `Manifold.pullback_pullback_apply`: the pull-back of a pull-back.
* `Manifold.pullback_congr`: pull-backs along maps that agree near a point.
-/

open scoped Manifold Topology

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] {H'' : Type*} [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} {N' : Type*} [TopologicalSpace N'] [ChartedSpace H'' N']
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ}

/-- The pull-back of a pull-back is the pull-back along the composition. -/
theorem pullback_pullback_apply {f : M → N} {g : N → N'} {x : M} (hf : MDifferentiableAt I I' f x)
    (hg : MDifferentiableAt I' I'' g (f x)) (η : (y : N') → TangentSpace I'' y [⋀^Fin k]→L[ℝ] V) :
    pullback I I' f (pullback I' I'' g η) x = pullback I I'' (g ∘ f) η x := by
  ext v
  rw [pullback_apply, pullback_apply, pullback_apply, mfderiv_comp x hg hf]
  rfl

/-- The pull-back at a point depends only on the map near this point. -/
theorem pullback_congr {f g : M → N} {x : M} (h : f =ᶠ[𝓝 x] g)
    (η : (y : N) → TangentSpace I' y [⋀^Fin k]→L[ℝ] V) :
    pullback I I' f η x = pullback I I' g η x := by
  ext v
  have h1 : (fun y (A : E →L[ℝ] E') => η y fun i => A (v i)) (f x) (mfderiv I I' f x) =
      (fun y (A : E →L[ℝ] E') => η y fun i => A (v i)) (g x) (mfderiv I I' g x) := by
    rw [h.mfderiv_eq, h.self_of_nhds]
  exact h1

end Manifold
