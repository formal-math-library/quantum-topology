/-
A complex manifold modelled on a complex vector space as a real smooth manifold.
-/
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Basic

/-!
# Complex manifolds as real manifolds

A complex manifold modelled on a complex vector space is, with the same charts, a smooth real manifold.
-/

open scoped Manifold ContDiff

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X]

/-- The charts of a complex manifold modelled on a complex vector space make it a smooth real manifold. -/
instance isManifold_real_of_complex [IsManifold 𝓘(ℂ, E) ω X] :
    IsManifold 𝓘(ℝ, E) ∞ X := by
  refine isManifold_of_contDiffOn _ _ X fun e e' he he' => ?_
  have h : ContDiffOn ℂ ω _ _ :=
    ((contDiffGroupoid ω 𝓘(ℂ, E)).compatible he he').1
  exact (h.restrict_scalars ℝ).of_le le_top

end Manifold
