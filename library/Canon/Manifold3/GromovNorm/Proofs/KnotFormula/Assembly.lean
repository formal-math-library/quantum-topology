/-
The simplicial volume of a knot exterior, assembled from the theorems it rests on.
-/
import Canon.Hyperbolic.FiniteVolume
import Canon.Manifold3.GromovNorm.Proofs.KnotFormula.KnotPieces
import Canon.Manifold3.GromovNorm.Proofs.KnotFormula.Pieces
import Canon.Manifold3.GromovNorm.Proofs.OpenVolume.Sandwich
import Canon.Manifold3.GromovNorm.Proofs.Tori.Pieces
import Canon.Manifold3.GromovNorm.Statements

/-!
# The simplicial volume of a knot exterior

The theorem on knot exteriors follows from four theorems about compact orientable irreducible
3-manifolds with toroidal boundary: JSJ families, the equality of the two norms when the boundary
is not empty, additivity along torus decompositions, and hyperbolisation with torus boundary.

## Main results

* `Manifold3.GromovThurston.openSimplicialVolume_knotComplement_eq`: the open knot complement.
* `Manifold3.GromovThurston.exterior_formula`: the sum formula.
* `Manifold3.GromovThurston.knotExterior_of_inputs`: all the clauses.
-/

noncomputable section

open Set Topology Metric TopManifold
open scoped Manifold ContDiff ENNReal

namespace Manifold3.GromovThurston

/-- The two norms agree on compact orientable irreducible smooth manifolds bounded by tori. -/
abbrev NormsAgree : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
    [ConnectedSpace M], Manifold.IsOrientableB (𝓡∂ 3) M → IsIrreducible M →
    HasToroidalBoundary M → (TopManifold.boundary 3 M).Nonempty →
    ∀ μ : ROrientation ℤ (2 + 1) ↥(TopManifold.boundary (2 + 1) M)ᶜ,
      smallBoundaryVolume μ = ENNReal.ofReal (simplicialVolume μ)

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- On a knot exterior the two norms agree, if they do on manifolds bounded by tori. -/
theorem smallBoundaryVolume_exterior_eq (hnorm : NormsAgree) (T : Knot.Tube K)
    (μ : ROrientation ℤ (2 + 1) ↥(TopManifold.boundary (2 + 1) ↥T.exterior)ᶜ) :
    smallBoundaryVolume μ = ENNReal.ofReal (simplicialVolume μ) := by
  obtain ⟨cs, hM, hor⟩ := exists_orientable_smoothStructure_exterior T
  have : CompactSpace ↥T.exterior := isCompact_iff_compactSpace.1 T.isCompact_exterior
  have := T.connectedSpace_exterior_link
  exact hnorm _ hor T.isIrreducible_exterior_other.toManifold3
    (hasToroidalBoundary_exterior T) (boundary_exterior_nonempty T) μ

/-- **The open knot complement.**  Its simplicial volume is the relative one of the exterior. -/
theorem openSimplicialVolume_knotComplement_eq (hnorm : NormsAgree)
    {E : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hE : K.IsCompactComplement E)
    (μ : ROrientation ℤ (2 + 1) ↥(TopManifold.boundary (2 + 1) ↥E)ᶜ)
    (ν : ROrientation ℤ (2 + 1) ↥K.complement) :
    ENNReal.ofReal (simplicialVolume μ) = openSimplicialVolume ν := by
  obtain ⟨T, rfl⟩ := id hE
  obtain ⟨h₁, h₂⟩ := OpenVolume.openSimplicialVolume_knotComplement_mem hE μ ν
  exact le_antisymm h₁ (h₂.trans (smallBoundaryVolume_exterior_eq hnorm T μ).le)

/-- **The sum formula**, with the pieces finitely many and their volumes well defined. -/
theorem exterior_formula (hnorm : NormsAgree)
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
    (T : Knot.Tube K) [ChartedSpace (EuclideanHalfSpace 3) ↥T.exterior]
    [IsManifold (𝓡∂ 3) ∞ ↥T.exterior]
    (μ : ROrientation ℤ (2 + 1) ↥(TopManifold.boundary (2 + 1) ↥T.exterior)ᶜ)
    {𝒯 : Set (Set ↥T.exterior)} {N : Set ↥T.exterior} (h : IsTorusDecomposition (𝓡∂ 3) 𝒯)
    (hN : IsCutAlong (⋃₀ 𝒯) N)
    (hadd : ∀ ν : ∀ P : {P : Set ↥T.exterior | ∃ x ∈ N, P = connectedComponentIn N x},
        ROrientation ℤ (2 + 1) ↥(TopManifold.boundary (2 + 1) ↥(P : Set ↥T.exterior))ᶜ,
      smallBoundaryVolume μ = ∑' P, smallBoundaryVolume (ν P)) :
    (∀ x ∈ N, ∀ S S' : Hyperbolic.CompleteStructure
        ↥(TopManifold.boundary 3 ↥(connectedComponentIn N x))ᶜ,
      S.volume ≠ ⊤ → S'.volume ≠ ⊤ → S.volume = S'.volume) ∧
    {P : Set ↥T.exterior | ∃ x ∈ N, P = connectedComponentIn N x}.Finite ∧
    simplicialVolume μ = 1 / Hyperbolic.v3 *
      ∑ᶠ P ∈ {P : Set ↥T.exterior | (∃ x ∈ N, P = connectedComponentIn N x) ∧
          ∃ S : Hyperbolic.CompleteStructure ↥(TopManifold.boundary 3 ↥P)ᶜ, S.volume ≠ ⊤},
        (Hyperbolic.volume ↥(TopManifold.boundary 3 ↥P)ᶜ).toReal := by
  have : CompactSpace ↥T.exterior := isCompact_iff_compactSpace.1 T.isCompact_exterior
  have := T.connectedSpace_exterior_link
  obtain ⟨hfin, hpieces⟩ :=
    cutPieces_of_isTorusDecomposition (hasToroidalBoundary_exterior T) h hN μ
  have hP : ∀ P ∈ {P : Set ↥T.exterior | ∃ x ∈ N, P = connectedComponentIn N x},
      CompactSpace ↥P ∧ IsTopologicalManifold 3 ↥P ∧
        Nonempty (ROrientation ℤ 3 ↥(TopManifold.boundary 3 ↥P)ᶜ) := fun P hPm =>
    ⟨(hpieces P hPm).1, (hpieces P hPm).2.1, (hpieces P hPm).2.2.2⟩
  refine ⟨fun x hx => volume_piece_unique hP hx, hfin, simplicialVolume_eq_finsum_volume μ hfin hP
    (smallBoundaryVolume_exterior_eq hnorm T μ) hadd (fun P hPm ν => ?_)
    fun x hx => exterior_piece_kind T hhyp h hN hx⟩
  obtain ⟨x, hx, rfl⟩ := id hPm
  obtain ⟨hc, hm, htori, -⟩ := hpieces _ hPm
  have := hm.t2Space
  have : ConnectedSpace ↥(connectedComponentIn N x) :=
    isConnected_iff_connectedSpace.1 (isConnected_connectedComponentIn_iff.2 hx)
  rcases exterior_piece T h hN hx with ⟨⟨e⟩, -⟩ | ⟨hX, hor, -⟩
  · -- the exterior of the unknot
    have hor := (isOrientableManifold_exterior T).of_homeomorph e.symm
    have := hor.2.1
    obtain ⟨cs, hsm⟩ := exists_smoothStructure_halfSpace hm
    let := cs
    have : IsManifold (𝓡∂ 3) ∞ ↥(connectedComponentIn N x) := hsm
    have : IsManifold (𝓡∂ 3) 1 ↥(connectedComponentIn N x) := IsManifold.of_le (n := ∞) (by simp)
    refine hnorm _ hor.isOrientable ((isIrreducible_iff_other hm).2
      (T.isIrreducible_exterior_other.of_homeomorph e.symm)) htori ?_ ν
    obtain ⟨y, hy⟩ := boundary_exterior_nonempty T
    exact ⟨e.symm y, (TopManifold.image_boundary e.symm).subset ⟨y, hy, rfl⟩⟩
  · have := hor.2.1
    obtain ⟨cs, hsm⟩ := exists_smoothStructure_halfSpace hm
    let := cs
    have : IsManifold (𝓡∂ 3) ∞ ↥(connectedComponentIn N x) := hsm
    have : IsManifold (𝓡∂ 3) 1 ↥(connectedComponentIn N x) := IsManifold.of_le (n := ∞) (by simp)
    exact hnorm _ hor.isOrientable ((isIrreducible_iff_other hm).2 hX.isIrreducible) htori
      (hm.boundary_eq_other ▸ hX.boundary_nonempty) ν

/-- **All the clauses**, from JSJ families, the equality of the norms, additivity and
hyperbolisation. -/
theorem knotExterior_of_inputs
    (hjsj : ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
      [ConnectedSpace M], Manifold.IsOrientableB (𝓡∂ 3) M → IsIrreducible M →
      HasToroidalBoundary M → (TopManifold.boundary 3 M).Nonempty →
      (∃ 𝒯 : Set (Set M), Minimal (IsTorusDecomposition (𝓡∂ 3)) 𝒯) ∧
      ∀ 𝒯 𝒯' : Set (Set M), Minimal (IsTorusDecomposition (𝓡∂ 3)) 𝒯 →
        Minimal (IsTorusDecomposition (𝓡∂ 3)) 𝒯' →
          ∃ g : ↥(⋃₀ 𝒯) → M, Knot.SmoothAmbientIsotopic (𝓡∂ 3) Subtype.val g ∧
            Set.range g = ⋃₀ 𝒯')
    (hnorm : NormsAgree)
    (hadd : ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
      [ConnectedSpace M], Manifold.IsOrientableB (𝓡∂ 3) M → IsIrreducible M →
      HasToroidalBoundary M →
      ∀ (μ : ROrientation ℤ (2 + 1) ↥(TopManifold.boundary (2 + 1) M)ᶜ) (𝒯 : Set (Set M))
        (N : Set M), IsTorusDecomposition (𝓡∂ 3) 𝒯 → IsCutAlong (⋃₀ 𝒯) N →
      ∀ ν : ∀ P : {P : Set M | ∃ x ∈ N, P = connectedComponentIn N x},
          ROrientation ℤ (2 + 1) ↥(TopManifold.boundary (2 + 1) ↥(P : Set M))ᶜ,
        smallBoundaryVolume μ = ∑' P, smallBoundaryVolume (ν P))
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
            (Hyperbolic.volume ↥(TopManifold.boundary 3 ↥P)ᶜ).toReal := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := knotExterior_topology hE
  refine ⟨h₁, h₂, h₃, h₄, h₅, openSimplicialVolume_knotComplement_eq hnorm hE, ?_⟩
  obtain ⟨T, rfl⟩ := hE
  intro cs hM
  have := T.connectedSpace_exterior_link
  obtain ⟨hex, huniq⟩ := hjsj _ (isOrientableB_exterior T) h₃ (hasToroidalBoundary_exterior T)
    (boundary_exterior_nonempty T)
  exact ⟨hex, huniq, fun μ 𝒯 N h𝒯 hN => exterior_formula hnorm hhyp T μ h𝒯.prop hN
    (hadd _ (isOrientableB_exterior T) h₃ (hasToroidalBoundary_exterior T) μ 𝒯 N h𝒯.prop hN)⟩

end Manifold3.GromovThurston
