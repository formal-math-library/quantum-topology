/-
Critical points under maps with onto differential.
-/
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Critical points under maps with onto differential

A function after a map with onto differential is critical exactly where the function is.

## Main results

* `Manifold.mfderiv_comp_eq_zero_iff`
-/

open scoped Manifold
open Function Filter Topology

namespace Manifold

variable {E H E' H' V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] [NormedAddCommGroup V]
  [NormedSpace ℝ V] {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  {X Y : Type*} [TopologicalSpace X] [ChartedSpace H X] [TopologicalSpace Y] [ChartedSpace H' Y]

/-- Critical points are kept by maps with onto differential. -/
theorem mfderiv_comp_eq_zero_iff {Φ : X → Y} {x : X} (hΦ : MDifferentiableAt I J Φ x)
    (hs : Surjective (mfderiv I J Φ x)) {f : Y → V} (hf : MDifferentiableAt J 𝓘(ℝ, V) f (Φ x))
    {f' : X → V} (h : f ∘ Φ =ᶠ[𝓝 x] f') :
    mfderiv I 𝓘(ℝ, V) f' x = 0 ↔ mfderiv J 𝓘(ℝ, V) f (Φ x) = 0 := by
  rw [← h.mfderiv_eq, mfderiv_comp x hf hΦ]
  refine ⟨fun h0 => ContinuousLinearMap.ext fun v => ?_, fun h0 => ?_⟩
  · obtain ⟨w, rfl⟩ := hs v
    exact congrArg (fun L : TangentSpace I x →L[ℝ] TangentSpace 𝓘(ℝ, V) (f (Φ x)) => L w) h0
  · rw [h0]
    exact ContinuousLinearMap.zero_comp _

end Manifold
