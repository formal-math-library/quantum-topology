/-
The pieces of the exterior of a knot cut along a torus decomposition.
-/
import Canon.Bridge.Proofs.Knot.ExteriorInjective
import Canon.Bridge.Proofs.Knot.HyperbolisationPiece
import Canon.Bridge.Proofs.TorusTheorem.ToralPiece
import Canon.Lemmas.Manifold3.SphereSubmanifoldTorsion
import Canon.Manifold3.GromovNorm.Proofs.KnotExterior
import Canon.Manifold3.GromovNorm.Proofs.KnotFormula.Kinds
import Canon.Manifold3.GromovNorm.Proofs.KnotFormula.UnknotCase
import Canon.Manifold3.TorusDecomposition.Proofs.FamilyOrientable
import Canon.Manifold3.TorusDecomposition.Proofs.PieceOfCollar
import Canon.Manifold3.TorusDecomposition.Proofs.ProductLeftOut

/-!
# The pieces of a knot exterior

Cut the exterior of a knot along a torus decomposition.  A piece is a toral piece that is Seifert
fibred or atoroidal, unless there is no torus and the knot is trivial, when the exterior is a
solid torus.  An interval bundle over the Klein bottle does not lie in the 3-sphere, so, given
hyperbolisation with torus boundary, every piece is Seifert fibred or hyperbolic of finite volume.

## Main results

* `Manifold3.GromovThurston.isOrientableB_exterior`: orientability for every smooth structure.
* `Manifold3.GromovThurston.exterior_piece`: the pieces.
* `Manifold3.GromovThurston.exterior_piece_kind`: their kinds, given hyperbolisation.
-/

noncomputable section

open Set Topology Metric TopManifold
open scoped Manifold ContDiff
open NormalSurfaces.TorusUniqueness (IsToralPiece)

namespace Manifold3.GromovThurston

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- The exterior of a knot is an orientable 3-manifold. -/
theorem isOrientableManifold_exterior (T : Knot.Tube K) : IsOrientableManifold ↥T.exterior := by
  obtain ⟨cs, hM, hor⟩ := exists_orientable_smoothStructure_exterior T
  exact ⟨inferInstance, inferInstance, cs, IsManifold.of_le (n := ∞) (by simp), hor⟩

/-- Every smooth structure on the exterior of a knot is orientable. -/
theorem isOrientableB_exterior (T : Knot.Tube K) [ChartedSpace (EuclideanHalfSpace 3) ↥T.exterior]
    [IsManifold (𝓡∂ 3) ∞ ↥T.exterior] : Manifold.IsOrientableB (𝓡∂ 3) ↥T.exterior :=
  have : IsManifold (𝓡∂ 3) 1 ↥T.exterior := IsManifold.of_le (n := ∞) (by simp)
  (isOrientableManifold_exterior T).isOrientable

/-- The boundary of a knot exterior is not empty. -/
theorem boundary_exterior_nonempty (T : Knot.Tube K) :
    (TopManifold.boundary 3 ↥T.exterior).Nonempty :=
  let ⟨φ⟩ := T.nonempty_homeomorph_boundary_exterior
  ⟨_, (φ.symm (1, 1)).2⟩

/-- The boundary of a knot exterior has one component, a torus. -/
theorem exterior_boundary_component (T : Knot.Tube K)
    [ChartedSpace (EuclideanHalfSpace 3) ↥T.exterior] (x : ↥T.exterior)
    (hx : x ∈ (𝓡∂ 3).boundary ↥T.exterior) :
    Nonempty (↥(connectedComponentIn ((𝓡∂ 3).boundary ↥T.exterior) x) ≃ₜ Circle × Circle) := by
  rw [← TopManifold.boundary_eq_modelBoundary] at hx ⊢
  obtain ⟨φ⟩ := T.nonempty_homeomorph_boundary_exterior
  have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  have := φ.symm.surjective.connectedSpace φ.symm.continuous
  rw [(isPreconnected_iff_preconnectedSpace.2 inferInstance).connectedComponentIn hx]
  exact ⟨φ⟩

/-- A knot exterior has toroidal boundary. -/
theorem hasToroidalBoundary_exterior (T : Knot.Tube K) : HasToroidalBoundary ↥T.exterior :=
  let ⟨φ⟩ := T.nonempty_homeomorph_boundary_exterior
  ⟨1, ⟨φ.trans (Homeomorph.uniqueProd (Fin 1) (Circle × Circle)).symm⟩⟩

/-- **The pieces of a knot exterior.**  Each is Seifert fibred, being the exterior of the unknot,
or is an orientable toral piece that is Seifert fibred or atoroidal. -/
theorem exterior_piece (T : Knot.Tube K) [ChartedSpace (EuclideanHalfSpace 3) ↥T.exterior]
    [IsManifold (𝓡∂ 3) ∞ ↥T.exterior] {𝒯 : Set (Set ↥T.exterior)} {N : Set ↥T.exterior}
    (h : IsTorusDecomposition (𝓡∂ 3) 𝒯) (hN : IsCutAlong (⋃₀ 𝒯) N) {x : ↥T.exterior}
    (hx : x ∈ N) :
    Nonempty (↥(connectedComponentIn N x) ≃ₜ ↥T.exterior) ∧
        Nonempty (SeifertFibration ↥(connectedComponentIn N x)) ∨
      IsToralPiece ↥(connectedComponentIn N x) ∧
        IsOrientableManifold ↥(connectedComponentIn N x) ∧
        (Nonempty (SeifertFibration ↥(connectedComponentIn N x)) ∨
          IsAtoroidal ↥(connectedComponentIn N x)) := by
  have : CompactSpace ↥T.exterior := isCompact_iff_compactSpace.1 T.isCompact_exterior
  have := T.connectedSpace_exterior_link
  have hor := isOrientableB_exterior T
  have hirr : IsIrreducible ↥T.exterior := T.isIrreducible_exterior_other.toManifold3
  rcases 𝒯.eq_empty_or_nonempty with rfl | hne
  · -- no torus, so the piece is the exterior
    have hall : ∀ {X : Set ↥T.exterior}, IsCutAlong (⋃₀ (∅ : Set (Set ↥T.exterior))) X →
        X = univ := by
      rintro X ⟨c, -, -, -, rfl⟩
      rw [compl_univ_iff, image_eq_empty, eq_empty_iff_forall_notMem]
      rintro ⟨⟨z, hz⟩, t⟩
      simp at hz
    obtain rfl := hall hN
    have hcomp : connectedComponentIn (univ : Set ↥T.exterior) x = univ := by
      rw [connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ]
    let e : ↥(connectedComponentIn (univ : Set ↥T.exterior) x) ≃ₜ ↥T.exterior :=
      (Homeomorph.setCongr hcomp).trans (Homeomorph.Set.univ _)
    by_cases hU : Canon.IsUnknotInSphere K.carrier
    · exact Or.inl ⟨⟨e⟩,
        (nonempty_seifertFibration_exterior_of_isUnknot T hU).map fun F => F.map e.symm⟩
    · refine Or.inr ⟨TorusTheorem.isToralPiece_of_homeomorph
        (NormalSurfaces.TorusUniqueness.isToralPiece_of_torus_boundary hor hirr
          T.nonempty_homeomorph_boundary_exterior
          (T.isPi1Injective_boundary_exterior_of_not_isUnknot hU)) e.symm,
        (isOrientableManifold_exterior T).of_homeomorph e.symm, ?_⟩
      obtain ⟨-, -, -, X, hX, hXk⟩ := h
      obtain rfl := hall hX
      exact hXk x trivial
  · obtain ⟨c, hc, h0, -, rfl⟩ := hN
    have hfin := NormalSurfaces.TorusFamily.finite h
    have hd := NormalSurfaces.TorusFamily.pairwiseDisjoint h
    have hinc := fun S (hS : S ∈ 𝒯) => NormalSurfaces.TorusFamily.isIncompressibleTorus_of_mem h hS
    have hint : range c ⊆ (𝓡∂ 3).interior ↥T.exterior := range_subset_iff.2 fun p => by
      rw [← ModelWithCorners.compl_boundary, ← Canon.manifoldBoundary_eq_boundary]
      exact fun hp => hp (NormalSurfaces.TorusUniqueness.collar_mem_interior hfin hd hinc hc p)
    obtain ⟨hP, hk⟩ := NormalSurfaces.TorusUniqueness.piece_of_collar hor hirr
      (exterior_boundary_component T) h hne hc h0 hint hx
    exact Or.inr ⟨hP,
      NormalSurfaces.TorusUniqueness.manifold3IsOrientable_piece_tori hor hfin hd hinc hc hx, hk⟩

/-- **The kinds of the pieces.**  Given hyperbolisation with torus boundary, a piece of a knot
exterior is Seifert fibred or its interior has a complete hyperbolic structure of finite
volume. -/
theorem exterior_piece_kind (T : Knot.Tube K) [ChartedSpace (EuclideanHalfSpace 3) ↥T.exterior]
    [IsManifold (𝓡∂ 3) ∞ ↥T.exterior]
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
    {𝒯 : Set (Set ↥T.exterior)} {N : Set ↥T.exterior} (h : IsTorusDecomposition (𝓡∂ 3) 𝒯)
    (hN : IsCutAlong (⋃₀ 𝒯) N) {x : ↥T.exterior} (hx : x ∈ N) :
    Nonempty (SeifertFibration ↥(connectedComponentIn N x)) ∨
      ∃ S : Hyperbolic.CompleteStructure
        ↥(TopManifold.boundary 3 ↥(connectedComponentIn N x))ᶜ, S.volume ≠ ⊤ := by
  rcases exterior_piece T h hN hx with ⟨-, hS⟩ | ⟨hP, hor, hS | ha⟩
  · exact Or.inl hS
  · exact Or.inl hS
  have := hP.compactSpace
  have := hP.connectedSpace
  have := hor.1
  have hm : IsTopologicalManifold 3 ↥(connectedComponentIn N x) :=
    IsTopologicalManifold.ofOther hP.isIrreducible.1
  have htori : HasToroidalBoundary ↥(connectedComponentIn N x) :=
    hasToroidalBoundary_of_forall_component hm fun y hy => by
      rw [hm.boundary_eq_other] at hy ⊢
      exact hP.nonempty_torus y hy
  rcases seifert_or_kleinBundle_or_finiteVolume hP hor ha ⟨x, mem_connectedComponentIn hx⟩
    (fun h₁ h₂ h₃ h₄ h₅ h₆ => hhyp _ h₁ h₂ h₃ h₄ h₅ _ h₆) with hS | ⟨F, _, p, hF, hp⟩ | hS
  · exact Or.inl hS
  · exact absurd hp (not_isIBundle_of_isEmbedding_sphere hm htori
      (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal) hF p)
  · exact Or.inr hS

end Manifold3.GromovThurston
