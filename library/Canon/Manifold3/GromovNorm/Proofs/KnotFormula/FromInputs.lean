/-
The simplicial volume of a knot exterior from hyperbolisation.
-/
import Canon.Lemmas.Manifold3.InfiniteBoundaryGroup
import Canon.Manifold3.GromovNorm.Proofs.Additivity.JSJFamilies
import Canon.Manifold3.GromovNorm.Proofs.KnotFormula.Assembly
import Canon.Manifold3.GromovNorm.Proofs.KnotFormula.Families

/-!
# Knot exteriors: what remains

The two norms agree on an irreducible manifold bounded by tori, its fundamental group being
infinite, and the norm with small boundary is additive along its tori.  So the theorem on knot
exteriors follows from hyperbolisation with torus boundary.

## Main results

* `Manifold3.GromovThurston.normsAgree`: the two norms agree.
* `Manifold3.GromovThurston.jsjFamilies_of_boundary_nonempty`: the JSJ families.
* `Manifold3.GromovThurston.knotExterior_of_hyperbolisation`: all the clauses.
-/

noncomputable section

open Set Topology Metric TopManifold
open scoped Manifold ContDiff ENNReal

namespace Manifold3.GromovThurston

/-- **The two norms agree** on an irreducible manifold bounded by tori. -/
theorem normsAgree : NormsAgree := fun M _ _ _ _ _ _ _ hor hirr hbd hne μ =>
  Additivity.smallBoundaryVolume_eq_ofReal_of_infinite hor hirr hbd (Classical.arbitrary M)
    (hbd.infinite_fundamentalGroup hor hne _) μ

/-- **The JSJ families** of an irreducible manifold bounded by tori. -/
theorem jsjFamilies_of_boundary_nonempty {M : Type} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    [CompactSpace M] [ConnectedSpace M] (hM : Manifold.IsOrientableB (𝓡∂ 3) M)
    (hirr : IsIrreducible M) (hbd : HasToroidalBoundary M)
    (hne : (TopManifold.boundary 3 M).Nonempty) :
    (∃ 𝒯 : Set (Set M), Minimal (IsTorusDecomposition (𝓡∂ 3)) 𝒯) ∧
      ∀ 𝒯 𝒯' : Set (Set M), Minimal (IsTorusDecomposition (𝓡∂ 3)) 𝒯 →
        Minimal (IsTorusDecomposition (𝓡∂ 3)) 𝒯' →
          ∃ g : ↥(⋃₀ 𝒯) → M, Knot.SmoothAmbientIsotopic (𝓡∂ 3) Subtype.val g ∧
            Set.range g = ⋃₀ 𝒯' :=
  Additivity.jsjFamilies_of_exists hM hirr
    (exists_isTorusDecomposition_of_boundary_nonempty hM hirr hbd hne)

/-- **All the clauses** on knot exteriors, from hyperbolisation. -/
theorem knotExterior_of_hyperbolisation
    (hhyp : ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
      [ConnectedSpace M], Manifold.IsOrientableB (𝓡∂ 3) M → IsIrreducible M →
      HasToroidalBoundary M → (TopManifold.boundary 3 M).Nonempty →
      IsPi1Injective (TopManifold.boundary 3 M) → ∀ y : M,
      (∀ H : Subgroup (FundamentalGroup M y), Nonempty (H ≃* Multiplicative (ℤ × ℤ)) →
        ∃ C ∈ FundamentalGroup.peripheralStructureB 3 M y, ∃ L ∈ C, H ≤ L) →
      Nonempty (M ≃ₜ (Circle × Circle) × unitInterval) ∨
        (∃ (F : Type) (_ : TopologicalSpace F) (p : M → F),
          Surface.IsNonorientableOfGenus F 2 ∧ IsIBundle p) ∨
        Hyperbolic.CarriesFiniteVolumeStructure ↥(TopManifold.boundary 3 M)ᶜ)
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (E : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (hE : K.IsCompactComplement E) :
    CompactSpace ↥E ∧ Nonempty (↥(TopManifold.boundary 3 ↥E) ≃ₜ Circle × Circle) ∧
    IsIrreducible ↥E ∧ Nonempty (ROrientation ℤ 3 ↥(TopManifold.boundary 3 ↥E)ᶜ) ∧
    (∃ (_ : ChartedSpace (EuclideanHalfSpace 3) ↥E) (_ : IsManifold (𝓡∂ 3) ∞ ↥E),
      Manifold.IsOrientableB (𝓡∂ 3) ↥E) ∧
    (∀ (μ : ROrientation ℤ 3 ↥(TopManifold.boundary 3 ↥E)ᶜ)
      (ν : ROrientation ℤ (2 + 1) ↥K.complement),
      ENNReal.ofReal (simplicialVolume μ) = openSimplicialVolume ν) ∧
    ∀ [ChartedSpace (EuclideanHalfSpace 3) ↥E] [IsManifold (𝓡∂ 3) ∞ ↥E],
      (∃ 𝒯 : Set (Set ↥E), Minimal (IsTorusDecomposition (𝓡∂ 3)) 𝒯) ∧
      (∀ 𝒯 𝒯' : Set (Set ↥E), Minimal (IsTorusDecomposition (𝓡∂ 3)) 𝒯 →
        Minimal (IsTorusDecomposition (𝓡∂ 3)) 𝒯' →
          ∃ g : ↥(⋃₀ 𝒯) → ↥E, Knot.SmoothAmbientIsotopic (𝓡∂ 3) Subtype.val g ∧
            Set.range g = ⋃₀ 𝒯') ∧
      ∀ (μ : ROrientation ℤ 3 ↥(TopManifold.boundary 3 ↥E)ᶜ) (𝒯 : Set (Set ↥E)) (N : Set ↥E),
        Minimal (IsTorusDecomposition (𝓡∂ 3)) 𝒯 → IsCutAlong (⋃₀ 𝒯) N →
        (∀ x ∈ N, ∀ S S' : Hyperbolic.CompleteStructure
            ↥(TopManifold.boundary 3 ↥(connectedComponentIn N x))ᶜ,
          S.volume ≠ ⊤ → S'.volume ≠ ⊤ → S.volume = S'.volume) ∧
        {P : Set ↥E | ∃ x ∈ N, P = connectedComponentIn N x}.Finite ∧
        simplicialVolume μ = 1 / Hyperbolic.v3 *
          ∑ᶠ P ∈ {P : Set ↥E | (∃ x ∈ N, P = connectedComponentIn N x) ∧
              ∃ S : Hyperbolic.CompleteStructure ↥(TopManifold.boundary 3 ↥P)ᶜ, S.volume ≠ ⊤},
            (Hyperbolic.volume ↥(TopManifold.boundary 3 ↥P)ᶜ).toReal :=
  knotExterior_of_inputs
    (fun _ _ _ _ _ _ _ _ hor hirr hbd hne =>
      jsjFamilies_of_boundary_nonempty hor hirr hbd hne)
    normsAgree
    (fun _ _ _ _ _ _ _ _ hor hirr hbd μ _ _ h hN ν =>
      Additivity.smallBoundaryVolume_eq_tsum_of_isTorusDecomposition hor hirr hbd h hN μ ν)
    hhyp E hE

end Manifold3.GromovThurston
