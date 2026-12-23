/-
The simplicial volume over the JSJ tori, proved.
-/
import Canon.Lemmas.Riemannian.Geometrisation.Proofs.FromHaken
import Canon.Manifold3.GromovNorm.Proofs.Additivity.FromGeometrisation
import Canon.Manifold3.GromovNorm.Statements
import Canon.Manifold3.Hyperbolisation.Proofs.AtoroidalPiece

/-!
# Simplicial volume and torus decompositions

With the hyperbolisation of Haken manifolds, and through it the geometrisation of closed
manifolds, the simplicial volume adds up over the JSJ tori.

## Main results

* `Manifold3.smallBoundaryVolume_eq_tsum_jsjPieces_proved`: additivity over the JSJ tori.
-/

open Set Metric TopManifold Hyperbolic
open scoped Manifold ContDiff

universe u

namespace Manifold3

/-- Additivity of the simplicial volume over the JSJ tori.

Route: the page quotes Gromov and Thurston.  The volume is finite by
`Manifold3.SmallBoundary.smallBoundaryVolume_ne_top`.  Additivity along incompressible tori is
`Manifold3.Additivity.smallBoundaryVolume_eq_tsum`, from the inequalities
`Manifold3.Additivity.smallBoundaryVolume_le_tsum` and
`Manifold3.Additivity.tsum_smallBoundaryVolume_le_simplicialVolume`; it is applied to the JSJ tori
in `Manifold3.Additivity.smallBoundaryVolume_eq_tsum_of_isTorusDecomposition`.  These tori exist
and are unique by `Manifold3.Additivity.jsjFamilies_of_exists`, over
`NormalSurfaces.TorusUniqueness.exists_isTorusDecomposition_of_inputs` and the geometrisation of
closed manifolds (`Geometrisation.hyperbolic_or_seifertFibration_or_torus_of_haken`).
Departure: instead of Gromov's cutting of amenable boundaries, cocycles on tuples of points of the
universal cover are averaged over the stabilisers of the lifted tori. -/
theorem smallBoundaryVolume_eq_tsum_jsjPieces_proved
    (M : Type u) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
    [ConnectedSpace M] (hM : Manifold.IsOrientableB (𝓡∂ 3) M) (hirr : IsIrreducible M)
    (hbd : HasToroidalBoundary M) (μ : ROrientation ℤ (2 + 1) ↥(TopManifold.boundary (2 + 1) M)ᶜ) :
    smallBoundaryVolume μ ≠ ⊤ ∧
    (∃ 𝒯 : Set (Set M), Minimal (IsTorusDecomposition (𝓡∂ 3)) 𝒯) ∧
    (∀ 𝒯 𝒯' : Set (Set M), Minimal (IsTorusDecomposition (𝓡∂ 3)) 𝒯 →
      Minimal (IsTorusDecomposition (𝓡∂ 3)) 𝒯' →
        ∃ g : ↥(⋃₀ 𝒯) → M, Knot.SmoothAmbientIsotopic (𝓡∂ 3) Subtype.val g ∧
          Set.range g = ⋃₀ 𝒯') ∧
    ∀ (𝒯 : Set (Set M)) (N : Set M), Minimal (IsTorusDecomposition (𝓡∂ 3)) 𝒯 →
      IsCutAlong (⋃₀ 𝒯) N →
      {P : Set M | ∃ x ∈ N, P = connectedComponentIn N x}.Finite ∧
      (∀ P ∈ {P : Set M | ∃ x ∈ N, P = connectedComponentIn N x},
        CompactSpace ↥P ∧ IsTopologicalManifold 3 ↥P ∧ HasToroidalBoundary ↥P ∧
          Nonempty (ROrientation ℤ (2 + 1) ↥(TopManifold.boundary (2 + 1) ↥P)ᶜ)) ∧
      ∀ ν : ∀ P : {P : Set M | ∃ x ∈ N, P = connectedComponentIn N x},
          ROrientation ℤ (2 + 1) ↥(TopManifold.boundary (2 + 1) ↥(P : Set M))ᶜ,
        smallBoundaryVolume μ = ∑' P, smallBoundaryVolume (ν P) :=
  Additivity.jsjPieces_of_geometrisation
    (Geometrisation.hyperbolic_or_seifertFibration_or_torus_of_haken
      seifert_or_finiteVolume_of_isAtoroidal)
    hM hirr hbd μ

end Manifold3
