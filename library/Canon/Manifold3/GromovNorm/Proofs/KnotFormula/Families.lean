/-
Torus decompositions of manifolds with boundary.
-/
import Canon.Lemmas.Manifold3.ToriComponents
import Canon.Manifold3.ToroidalBoundary
import Canon.Manifold3.TorusDecomposition.Proofs.Existence.Family
import Canon.Manifold3.TorusDecomposition.Proofs.Existence.ToralPiece

/-!
# Torus decompositions of manifolds with boundary

When the boundary is not empty no piece is closed, so a decomposition along incompressible tori
exists; geometrisation of closed manifolds is not needed.

## Main results

* `Manifold3.GromovThurston.exists_isTorusDecomposition_of_boundary_nonempty`.
-/

open Set NormalSurfaces.TorusUniqueness
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.GromovThurston

variable {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
  [ConnectedSpace M] (hM : Manifold.IsOrientableB (𝓡∂ 3) M) (hirr : IsIrreducible M)
  (hbd : HasToroidalBoundary M) (hne : (TopManifold.boundary 3 M).Nonempty)
include hM hirr hbd hne

/-- **A torus decomposition** of an irreducible manifold bounded by tori. -/
theorem exists_isTorusDecomposition_of_boundary_nonempty :
    ∃ 𝒯 : Set (Set M), IsTorusDecomposition (𝓡∂ 3) 𝒯 := by
  have hbd' : ∀ x ∈ (𝓡∂ 3).boundary M,
      Nonempty (↥(connectedComponentIn ((𝓡∂ 3).boundary M) x) ≃ₜ Circle × Circle) := by
    rw [← TopManifold.boundary_eq_modelBoundary (X := M) (n := 3)]
    obtain ⟨k, ⟨f⟩⟩ := hbd
    exact fun x hx => Additivity.nonempty_homeomorph_component_tori f hx
  exact exists_isTorusDecomposition_of_family
    (fun X _ hX _ hg => seifertFibration_or_isAtoroidal_of_isToralPiece X hX hg)
    (fun h _ => absurd h (TopManifold.boundary_eq_modelBoundary (X := M) (n := 3) ▸ hne.ne_empty))
    (exists_family_isGeomAtoroidal hM hirr hbd') hM hirr hbd'

end Manifold3.GromovThurston
