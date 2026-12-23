/-
Proofs of the existence of torus decompositions.
-/
import Canon.Lemmas.Riemannian.Geometrisation.Proofs.FromHaken
import Canon.Manifold3.Hyperbolisation.Proofs.AtoroidalPiece
import Canon.Manifold3.TorusDecomposition.Proofs.Existence.FromInputs
import Canon.Manifold3.TorusDecomposition.Statements

/-!
# Torus decompositions exist

## Main results

* `Manifold3.exists_isTorusDecomposition_proved`: torus decompositions exist.

That minimal ones exist is proved in `Canon/Manifold3/TorusDecomposition/Proofs/Minimal.lean`, a
module of its own so that each check replays the geometrisation once.  That decompositions with
the fewest tori are isotopic is proved in
`Canon/Manifold3/TorusDecomposition/Proofs/Uniqueness.lean`, which needs no geometrisation.
-/

open Manifold3
open scoped Manifold ContDiff

namespace Manifold3

/-- **Existence of a JSJ family of tori.**

Route: Haken finiteness by nested stages of normal tori gives disjoint incompressible tori with
geometrically atoroidal pieces (`NormalSurfaces.TorusUniqueness.exists_family_isGeomAtoroidal`),
and the torus theorem makes each piece with boundary Seifert fibred or atoroidal
(`TorusTheorem.isAtoroidal_of_isGeomAtoroidal`).  Unlike the classical proof, a closed manifold
without an incompressible torus is not settled by the Seifert fibred space theorem but by
geometrisation (`Geometrisation.hyperbolic_or_seifertFibration_or_torus_of_haken`), from almost
geometric metrics of the Ricci flow with surgery (`Geometrisation.exists_almostGeometric_supply`)
and hyperbolisation of Haken manifolds bounded by tori
(`Manifold3.seifert_or_finiteVolume_of_isAtoroidal`). -/
theorem exists_isTorusDecomposition_proved
    (M : Type*) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
    [ConnectedSpace M] (hM : Manifold.IsOrientableB (𝓡∂ 3) M) (hirr : IsIrreducible M)
    (hbd : ∀ x ∈ (𝓡∂ 3).boundary M,
      Nonempty (↥(connectedComponentIn ((𝓡∂ 3).boundary M) x) ≃ₜ Circle × Circle)) :
    ∃ 𝒯 : Set (Set M), IsTorusDecomposition (𝓡∂ 3) 𝒯 :=
  NormalSurfaces.TorusUniqueness.exists_isTorusDecomposition_of_inputs
    (Geometrisation.hyperbolic_or_seifertFibration_or_torus_of_haken
      seifert_or_finiteVolume_of_isAtoroidal)
    M hM hirr hbd

end Manifold3
