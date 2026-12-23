/-
The geometrization theorem in its torus decomposition form: the proof.
-/
import Canon.Manifold3.GeometricDecomposition.Proofs.Assembly
import Canon.Manifold3.GeometricDecomposition.Statements
import Canon.Manifold3.TorusDecomposition.Proofs.Assembly

/-!
# The geometrization theorem: the proof

* `Manifold3.exists_isGeometricDecomposition_and_ambientIsotopic_of_minimal_proved`.
-/

open scoped Manifold ContDiff

-- the instance paths of the statement for the orders of sets and of volumes
attribute [local instance 10000] ChainCompletePartialOrder.toPartialOrder HeytingAlgebra.toOrderBot
attribute [local instance 20000] ENNReal.instPartialOrder

namespace Manifold3

/-- The geometrization theorem in its torus decomposition form.

Route: the source cites Jaco, Shalen and Johannson for the tori, Thurston and Perelman for the
pieces.  The theorem is reduced to connected manifolds in `Type` by
`Manifold3.GeometricDecompositionReduction.exists_and_ambientIsotopic_of_connected`.  There
`Manifold3.GeometricDecompositionExistence.exists_topBandFamily` gives bands about tori that leave
geometrically atoroidal pieces, and minimal torus decompositions are isotopic by
`NormalSurfaces.TorusUniqueness.carried_of_minimal`.  Closed pieces are geometric by Perelman's
geometrisation and elliptisation, in
`Manifold3.GeometricDecompositionTransfer.seifertFibration_or_completeStructure_of_closed`, toral
pieces by the torus theorem and Thurston's hyperbolisation, in
`Manifold3.seifert_or_finiteVolume_of_isGeomAtoroidal`.

Departures: for pieces with other boundary, Thurston's hyperbolisation of such manifolds is not
used: their interior covers that of a colour cover with toral boundary and takes the structure from
it, by `Manifold3.exists_completeStructure_compl_boundary`.  For uniqueness the families are made
smooth by isotopies, in `Manifold3.GeometricDecompositionSmoothing.exists_bandFamily`, and a piece
with fibred interior is Seifert fibred, by
`Manifold3.SeifertInterior.nonempty_seifertFibration_of_compl`. -/
theorem exists_isGeometricDecomposition_and_ambientIsotopic_of_minimal_proved
    (M : Type*) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
    (hM : Manifold.IsOrientableB (𝓡∂ 3) M) (hirr : IsIrreducible M) :
    let P : Set (Set M) → Prop := fun 𝒯 =>
      𝒯.Finite ∧ 𝒯.PairwiseDisjoint id ∧
        (∀ T ∈ 𝒯, Nonempty (T ≃ₜ Circle × Circle) ∧ IsTwoSided T ∧ IsIncompressible T) ∧
        ∀ x ∉ ⋃₀ 𝒯, Nonempty (SeifertFibration ↥(connectedComponentIn (⋃₀ 𝒯)ᶜ x)) ∨
          Nonempty (Hyperbolic.CompleteStructure
            ↥(connectedComponentIn (⋃₀ 𝒯)ᶜ x \ TopManifold.boundary 3 M))
    (∃ 𝒯 : Set (Set M), P 𝒯 ∧
        ((∀ x ∈ TopManifold.boundary 3 M,
            Nonempty (↥(connectedComponentIn (TopManifold.boundary 3 M) x) ≃ₜ Circle × Circle)) →
          ∀ x ∉ ⋃₀ 𝒯, IsEmpty (SeifertFibration ↥(connectedComponentIn (⋃₀ 𝒯)ᶜ x)) →
            ∃ S : Hyperbolic.CompleteStructure
                ↥(connectedComponentIn (⋃₀ 𝒯)ᶜ x \ TopManifold.boundary 3 M),
              S.volume < ⊤)) ∧
      ∀ 𝒯 𝒯' : Set (Set M), Minimal P 𝒯 → Minimal P 𝒯' →
        Knot.AmbientIsotopic (⋃₀ 𝒯) (⋃₀ 𝒯') :=
  GeometricDecompositionExistence.exists_and_ambientIsotopic_of_inputs
    (fun _ _ _ _ _ _ _ _ hN hirrN _ _ h h' hl hl' =>
      NormalSurfaces.TorusUniqueness.carried_of_minimal hN hirrN h h' hl hl')
    M hM hirr

end Manifold3
