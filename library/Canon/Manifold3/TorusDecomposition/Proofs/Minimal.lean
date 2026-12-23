/-
The existence of minimal torus decompositions.
-/
import Canon.Manifold3.TorusDecomposition.Proofs
import Canon.Manifold3.TorusDecomposition.Proofs.Existence.Assembly
import Canon.Manifold3.TorusDecomposition.Statements

/-!
# Minimal torus decompositions exist

## Main results

* `Manifold3.exists_isTorusDecomposition_minimal_proved`: a manifold with toral boundary has a
  torus decomposition with no superfluous torus.
-/

open Manifold3
open scoped Manifold ContDiff

namespace Manifold3

-- the order of families by the route of the statement, which has fewer imports
attribute [local instance 1100] ChainCompletePartialOrder.toPartialOrder in
/-- **Existence of a minimal JSJ family of tori.**

Route: the source quotes Jaco, Shalen and Johannson and gives no proof.  Their theorem, that a torus
decomposition exists, is `exists_isTorusDecomposition_proved`, by Haken finiteness
(`NormalSurfaces.TorusUniqueness.exists_family_isGeomAtoroidal`) and the torus theorem
(`TorusTheorem.isAtoroidal_of_isGeomAtoroidal`).  Departure: a closed manifold without an
incompressible torus is settled by geometrisation
(`Geometrisation.hyperbolic_or_seifertFibration_or_torus_of_haken`), not by the Seifert fibred space
theorem.  As the family is finite, one of its subfamilies is least among those that still decompose
the manifold (`exists_isTorusDecomposition_minimal_of_exists`); the source takes one with the fewest
tori. -/
theorem exists_isTorusDecomposition_minimal_proved
    (M : Type*) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
    [ConnectedSpace M] (hM : Manifold.IsOrientableB (𝓡∂ 3) M) (hirr : IsIrreducible M)
    (hbd : ∀ x ∈ (𝓡∂ 3).boundary M,
      Nonempty (↥(connectedComponentIn ((𝓡∂ 3).boundary M) x) ≃ₜ Circle × Circle)) :
    ∃ 𝒯 : Set (Set M), IsTorusDecomposition (𝓡∂ 3) 𝒯 ∧
      ∀ 𝒯' ⊂ 𝒯, ¬ IsTorusDecomposition (𝓡∂ 3) 𝒯' :=
  exists_isTorusDecomposition_minimal_of_exists
    (exists_isTorusDecomposition_proved M hM hirr hbd)

end Manifold3
