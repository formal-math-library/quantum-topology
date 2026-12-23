import Canon.Lemmas.Port.Notions.Manifold.ThreeManifold.EmbeddedSurface
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Geometry.Manifold.ContMDiff.Basic
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.MFDeriv.Defs

/-!
# Smooth two-sided surfaces in 3-manifolds

A properly embedded, two-sided, smooth surface in a smooth 3-manifold with boundary is a closed
subset cut out by a smooth function, transversely to the manifold and to its boundary.
-/

noncomputable section

open Set Metric Topology
open scoped Manifold ContDiff

namespace Port

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]

/-- A properly embedded two-sided smooth surface in a smooth 3-manifold with boundary: a closed
set which, in some open set containing it, is the zero set of a smooth function whose differential
vanishes at none of its points and, at those on the boundary, on no tangent plane of the boundary.

-/
def IsSmoothTwoSidedSurface [IsManifold (𝓡∂ 3) ∞ M] (S : Set M) : Prop :=
  IsClosed S ∧ ∃ (U : Set M) (f : M → ℝ), IsOpen U ∧ ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f U ∧
    S = {x ∈ U | f x = 0} ∧
    ∀ x ∈ S, ∃ v : EuclideanSpace ℝ (Fin 3), (x ∈ (𝓡∂ 3).boundary M → v 0 = 0) ∧
      mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f x v ≠ (0 : ℝ)

/-- A surface can be compressed: some disc that meets it in exactly its rim has a rim that bounds
no disc in the surface. The disc either lies in the boundary of the manifold, or is a smooth disc
in the interior with a product neighbourhood in which the surface is the rim times an interval.

-/
def IsCompressibleSurface [IsManifold (𝓡∂ 3) ∞ M] (S : Set M) : Prop :=
  (∃ e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2) × ℝ) M,
      e.source = ball 0 2 ×ˢ Ioo (-1) 1 ∧ e.target ⊆ (𝓡∂ 3).interior M ∧
      ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) (𝓡∂ 3) ∞ e e.source ∧
      ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) ∞ e.symm e.target ∧
      (∀ p ∈ e.source, e p ∈ S ↔ ‖p.1‖ = 1) ∧
      ¬ BoundsDiscIn S (e '' (sphere 0 1 ×ˢ {0}))) ∨
    ∃ f : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → M,
      IsEmbedding f ∧ range f ⊆ manifoldBoundary 3 M ∧
      f ⁻¹' S = {p : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 |
        ‖(p : EuclideanSpace ℝ (Fin 2))‖ = 1} ∧
      ¬ BoundsDiscIn S (f '' {p | ‖(p : EuclideanSpace ℝ (Fin 2))‖ = 1})

end Port
