/-
The simplicial volume with small boundary over the JSJ families of tori.
-/
import Canon.Manifold3.GromovNorm.Proofs.Additivity.JSJ
import Canon.Manifold3.GromovNorm.Proofs.SmallBoundary.Finite
import Canon.Manifold3.GromovNorm.Proofs.Tori.Pieces
import Canon.Manifold3.TorusDecomposition.Proofs.Assembly
import Canon.Manifold3.TorusDecomposition.Proofs.Existence.Assembly
import Canon.Manifold3.TorusDecomposition.Proofs.SmallModel

/-!
# The JSJ families and the additivity over them

Decompositions without superfluous tori are isotopic.  So the theorem on the JSJ tori needs, besides
the additivity along a decomposition, only that a decomposition exists.

## Main results

* `Manifold3.Additivity.jsjFamilies_of_exists`: the JSJ families.
* `Manifold3.Additivity.jsjPieces_of_exists`: all the clauses.
-/

open Set TopManifold
open scoped Manifold ContDiff

noncomputable section

universe u

namespace Manifold3.Additivity

variable {M : Type u} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
  [ConnectedSpace M] (hM : Manifold.IsOrientableB (𝓡∂ 3) M) (hirr : IsIrreducible M)
  (hbd : HasToroidalBoundary M)
include hM hirr hbd

omit hbd in
/-- **The JSJ families**: there is a decomposition without superfluous tori, if there is any, and
two such are smoothly ambient isotopic. -/
theorem jsjFamilies_of_exists (hex : ∃ 𝒯 : Set (Set M), IsTorusDecomposition (𝓡∂ 3) 𝒯) :
    (∃ 𝒯 : Set (Set M), Minimal (IsTorusDecomposition (𝓡∂ 3)) 𝒯) ∧
      ∀ 𝒯 𝒯' : Set (Set M), Minimal (IsTorusDecomposition (𝓡∂ 3)) 𝒯 →
        Minimal (IsTorusDecomposition (𝓡∂ 3)) 𝒯' →
          ∃ g : ↥(⋃₀ 𝒯) → M, Knot.SmoothAmbientIsotopic (𝓡∂ 3) Subtype.val g ∧
            Set.range g = ⋃₀ 𝒯' := by
  constructor
  · obtain ⟨𝒯, h, hmin⟩ := exists_isTorusDecomposition_minimal_of_exists hex
    exact ⟨𝒯, h, fun 𝒮 h𝒮 hle => not_not.1 fun hne => hmin 𝒮 ⟨hle, hne⟩ h𝒮⟩
  intro 𝒯 𝒯' h h'
  exact NormalSurfaces.TorusUniqueness.exists_carried_of_smallModel
    (fun _ _ _ _ _ _ _ _ hM hirr _ _ h h' hmin hmin' =>
      NormalSurfaces.TorusUniqueness.carried_of_minimal hM hirr h h' hmin hmin')
    M hM hirr 𝒯 𝒯' h.prop h'.prop
    (fun _ hs h𝒮 => hs.not_subset (h.le_of_le h𝒮 hs.subset))
    (fun _ hs h𝒮 => hs.not_subset (h'.le_of_le h𝒮 hs.subset))

/-- **All the clauses of the additivity over the JSJ tori**, given that a torus decomposition
exists. -/
theorem jsjPieces_of_exists (μ : ROrientation ℤ (2 + 1) ↥(TopManifold.boundary (2 + 1) M)ᶜ)
    (hex : ∃ 𝒯 : Set (Set M), IsTorusDecomposition (𝓡∂ 3) 𝒯) :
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
        smallBoundaryVolume μ = ∑' P, smallBoundaryVolume (ν P) := by
  obtain ⟨hmin, huniq⟩ := jsjFamilies_of_exists hM hirr hex
  refine ⟨SmallBoundary.smallBoundaryVolume_ne_top IsTopologicalManifold.of_chartedSpace hbd μ,
    hmin, huniq, fun 𝒯 N h hN => ?_⟩
  obtain ⟨hfin, hP⟩ := GromovThurston.cutPieces_of_isTorusDecomposition hbd h.prop hN μ
  exact ⟨hfin, hP, smallBoundaryVolume_eq_tsum_of_isTorusDecomposition hM hirr hbd h.prop hN μ⟩

end Manifold3.Additivity
