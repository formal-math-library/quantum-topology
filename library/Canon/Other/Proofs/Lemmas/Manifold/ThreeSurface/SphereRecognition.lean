import Canon.Other.Proofs.Lemmas.Manifold.Open.Submanifold
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceComplexity.SphereRecognition
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.LevelTopology

/-!
# Spherical components of a smooth two-sided surface

A component without boundary whose fundamental group has one homomorphism to `ℤ/2` is a sphere.
-/

noncomputable section

open Set Metric Topology
open scoped Manifold ContDiff

namespace Canon

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {S : Set M}

/-- A closed component with one homomorphism to `ℤ/2` of a compact smooth two-sided surface is a
sphere. -/
theorem IsSmoothTwoSidedSurface.nonempty_homeomorph_sphere_of_isCompact [T2Space M]
    [SigmaCompactSpace M] (hS : IsSmoothTwoSidedSurface S) (hSc : IsCompact S) (y : S)
      (hb : manifoldBoundary 2 (connectedComponent y) = ∅)
    (h1 : homTwoCard (connectedComponent y) = 1) :
    Nonempty (connectedComponent y ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  have := (𝓡∂ 3).secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M
  have hX := hS.isTopologicalManifoldWithBoundary
  have := hX.locallyPathConnectedSpace
  have := isCompact_iff_compactSpace.1 hSc
  have := isCompact_iff_compactSpace.1 (isClosed_connectedComponent (x := y)).isCompact
  have := isConnected_iff_connectedSpace.1 (isConnected_connectedComponent (x := y))
  exact nonempty_homeomorph_sphere_of_homTwoCard_eq_one
    (hX.of_isOpenEmbedding isOpen_connectedComponent.isOpenEmbedding_subtypeVal) hb h1

/-- A closed component with one homomorphism to `ℤ/2` of a smooth two-sided surface in a compact
manifold is a sphere. -/
theorem IsSmoothTwoSidedSurface.nonempty_homeomorph_sphere [T2Space M] [CompactSpace M]
    (hS : IsSmoothTwoSidedSurface S) (y : S) (hb : manifoldBoundary 2 (connectedComponent y) = ∅)
    (h1 : homTwoCard (connectedComponent y) = 1) :
    Nonempty (connectedComponent y ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  hS.nonempty_homeomorph_sphere_of_isCompact hS.1.isCompact y hb h1

end Canon
