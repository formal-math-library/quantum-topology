import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Smooth balls

A set bounds a smooth ball in a region when it is the unit sphere of a smooth chart onto the whole
Euclidean space whose closed unit ball lies in the region.

## Main definitions

* `Canon.BoundsSmoothBallIn`
-/

open Set Metric
open scoped Manifold ContDiff

namespace Canon

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- The set is the unit sphere of a smooth chart onto Euclidean space whose closed unit ball lies
in the region. -/
def BoundsSmoothBallIn (O S : Set N) : Prop :=
  ∃ Φ : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin 3)),
    ContMDiffOn (𝓡 3) (𝓡 3) ∞ Φ Φ.source ∧ ContMDiffOn (𝓡 3) (𝓡 3) ∞ Φ.symm Φ.target ∧
      Φ.target = univ ∧ S = Φ.symm '' sphere 0 1 ∧ Φ.symm '' closedBall 0 1 ⊆ O

/-- A bounded ball may be read in a larger region. -/
theorem BoundsSmoothBallIn.mono {O O' S : Set N} (h : BoundsSmoothBallIn O S) (hOO' : O ⊆ O') :
    BoundsSmoothBallIn O' S := by
  obtain ⟨Φ, h1, h2, h3, h4, h5⟩ := h
  exact ⟨Φ, h1, h2, h3, h4, h5.trans hOO'⟩

end Canon
