/-
Derivatives of vector valued functions along continuous fields.
-/
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Derivatives of vector valued functions along continuous fields
-/

open scoped Manifold ContDiff Topology

open Metric Module

namespace HigherTangle

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The differential of a smooth map from a manifold to a normed space, as a function of the
tangent vector with values in the normed space, is continuous on the tangent bundle. -/
theorem continuous_mvfderiv_apply {f : X → F} (hf : ContMDiff I 𝓘(ℝ, F) ∞ f) :
    Continuous fun q : TangentBundle I X => mvfderiv I f q.proj q.2 := by
  have h1 : Continuous (tangentMap I 𝓘(ℝ, F) f) := hf.continuous_tangentMap (by simp)
  exact continuous_snd.comp ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, F)).continuous.comp h1)

end General

end HigherTangle
