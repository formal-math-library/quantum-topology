/-
Torus decompositions from a family of tori with geometrically atoroidal pieces.
-/
import Canon.Bridge.Proofs.Manifold.Orientable
import Canon.Manifold3.Models.SeifertSolidTorus
import Canon.Manifold3.TorusDecomposition.Proofs.BoundaryInjective
import Canon.Manifold3.TorusDecomposition.Proofs.FamilyOrientable
import Canon.Manifold3.TorusDecomposition.Proofs.PieceOfCollar
import Canon.Lemmas.Manifold.HomeomorphPullbackDiffeomorph
import Canon.Lemmas.Manifold.SmallCompact

/-!
# Existence of torus decompositions: the assembly

A manifold has a torus decomposition when it has a finite family of incompressible tori with
geometrically atoroidal pieces, and geometrically atoroidal manifolds are Seifert fibred or
atoroidal. For bounded pieces the latter is the torus theorem; the closed case is separate, and a
bounded manifold with compressible boundary is a solid torus. A decomposition contains a minimal
one, and the lowest universe suffices.

## Main results

* `Manifold3.exists_isTorusDecomposition_minimal_of_exists`: a decomposition gives a minimal one.
* `NormalSurfaces.TorusUniqueness.IsGeomAtoroidal.of_homeomorph`
* `NormalSurfaces.TorusUniqueness.seifertFibration_or_isAtoroidal_of_isGeomAtoroidal`
* `NormalSurfaces.TorusUniqueness.exists_isTorusDecomposition_of_family`
* `NormalSurfaces.TorusUniqueness.exists_isTorusDecomposition_of_smallModel`
-/

noncomputable section

open Set Topology
open scoped Manifold ContDiff

namespace Manifold3

/-- A manifold with a torus decomposition has one with no superfluous torus. -/
theorem exists_isTorusDecomposition_minimal_of_exists {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M]
    (h : ∃ 𝒯 : Set (Set M), IsTorusDecomposition I 𝒯) :
    ∃ 𝒯 : Set (Set M), IsTorusDecomposition I 𝒯 ∧ ∀ 𝒯' ⊂ 𝒯, ¬ IsTorusDecomposition I 𝒯' := by
  obtain ⟨𝒯, h𝒯, hmin⟩ :=
    (measure (ncard (α := Set M))).wf.has_min {𝒯 | IsTorusDecomposition I 𝒯} h
  exact ⟨𝒯, h𝒯, fun 𝒯' hlt h' => hmin 𝒯' h'
    (ncard_lt_ncard hlt (NormalSurfaces.TorusFamily.finite h𝒯))⟩

end Manifold3

namespace NormalSurfaces.TorusUniqueness

open Manifold3 (SeifertFibration IsAtoroidal)

/-- Being geometrically atoroidal is invariant under homeomorphisms. -/
theorem IsGeomAtoroidal.of_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (h : IsGeomAtoroidal X) (e : X ≃ₜ Y) : IsGeomAtoroidal Y := by
  intro F hF
  obtain ⟨⟨c, hc, hcint, hcF⟩, hFi⟩ := hF
  obtain ⟨x, hx, W, Φ, hΦ, hΦW, hΦ0, hΦ1⟩ := h (e.symm '' F)
    ⟨⟨e.symm ∘ c, e.symm.isOpenEmbedding.comp hc,
      by
        rw [range_comp, ← Canon.image_manifoldInterior e.symm]
        exact image_mono hcint,
      by rw [← hcF, ← range_comp]; rfl⟩,
      Manifold3.IsPi1Injective.image e.symm hFi⟩
  have hb : e '' Canon.manifoldBoundary 3 X = Canon.manifoldBoundary 3 Y :=
    Canon.image_manifoldBoundary e
  refine ⟨e x, hb.subset (mem_image_of_mem e hx), e '' W, e ∘ Φ, e.isEmbedding.comp hΦ,
    by rw [range_comp, hΦW], ?_, ?_⟩
  · rw [show (fun p => (e ∘ Φ) (p, 0)) = e ∘ fun p => Φ (p, 0) from rfl, range_comp, hΦ0,
      ← image_comp, e.self_comp_symm, image_id]
  · rw [show (fun p => (e ∘ Φ) (p, 1)) = e ∘ fun p => Φ (p, 1) from rfl, range_comp, hΦ1,
      e.image_connectedComponentIn hx, hb]

/-- **The manifold itself.** A geometrically atoroidal manifold with toral boundary is Seifert
fibred or atoroidal, if this holds for toral pieces and for closed manifolds. -/
theorem seifertFibration_or_isAtoroidal_of_isGeomAtoroidal {M : Type} [TopologicalSpace M]
    [T2Space M] [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [ConnectedSpace M]
    (hsplit : ∀ (X : Type) [TopologicalSpace X], IsToralPiece X →
      Manifold3.IsOrientableManifold X → IsGeomAtoroidal X →
        Nonempty (SeifertFibration X) ∨ IsAtoroidal X)
    (hclosed : (𝓡∂ 3).boundary M = ∅ → IsGeomAtoroidal M →
      Nonempty (SeifertFibration M) ∨ IsAtoroidal M)
    (hM : Manifold.IsOrientableB (𝓡∂ 3) M) (hirr : Manifold3.IsIrreducible M)
    (hbd : ∀ x ∈ (𝓡∂ 3).boundary M,
      Nonempty (↥(connectedComponentIn ((𝓡∂ 3).boundary M) x) ≃ₜ Circle × Circle))
    (hg : IsGeomAtoroidal M) : Nonempty (SeifertFibration M) ∨ IsAtoroidal M := by
  have : IsManifold (𝓡∂ 3) 1 M := IsManifold.of_le (n := ∞) (by simp)
  rcases ((𝓡∂ 3).boundary M).eq_empty_or_nonempty with hb | hb
  · exact hclosed hb hg
  have hor := Bridge.isOrientableManifold_of_isOrientableB_halfSpace hM
  have hirr' : Canon.IsIrreducible M := hirr.toOther (.ofOther hor.1)
  rw [← Canon.manifoldBoundary_eq_boundary] at hbd hb
  rcases isPi1Injective_manifoldBoundary_or_solidTorus hirr' hbd with hinj | ⟨⟨e⟩⟩
  · exact hsplit M ⟨inferInstance, inferInstance, hor, hirr', hb, hbd, hinj⟩ (.of_isOrientable hM)
      hg
  · exact .inl ⟨Manifold3.nonempty_seifertFibration_solidTorus.some.map
      ((Homeomorph.prodComm _ _).trans e.symm)⟩

/-- **The assembly.** A family of tori with geometrically atoroidal pieces is a torus
decomposition, if the toral pieces among the geometrically atoroidal spaces and the closed
manifold itself are Seifert fibred or atoroidal. -/
theorem exists_isTorusDecomposition_of_family {M : Type} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [ConnectedSpace M]
    (hsplit : ∀ (X : Type) [TopologicalSpace X], IsToralPiece X →
      Manifold3.IsOrientableManifold X → IsGeomAtoroidal X →
        Nonempty (SeifertFibration X) ∨ IsAtoroidal X)
    (hclosed : (𝓡∂ 3).boundary M = ∅ → IsGeomAtoroidal M →
      Nonempty (SeifertFibration M) ∨ IsAtoroidal M)
    (hfamily : ∃ (𝒯 : Set (Set M)) (c : ↥(⋃₀ 𝒯) × ℝ → M), 𝒯.Finite ∧ 𝒯.PairwiseDisjoint id ∧
      (∀ T ∈ 𝒯, Manifold3.IsIncompressibleTorus (𝓡∂ 3) T) ∧ IsOpenEmbedding c ∧
      (∀ x, c (x, 0) = x) ∧ range c ⊆ (𝓡∂ 3).interior M ∧
      ∀ x ∈ cutSet c, IsGeomAtoroidal ↥(connectedComponentIn (cutSet c) x))
    (hM : Manifold.IsOrientableB (𝓡∂ 3) M) (hirr : Manifold3.IsIrreducible M)
    (hbd : ∀ x ∈ (𝓡∂ 3).boundary M,
      Nonempty (↥(connectedComponentIn ((𝓡∂ 3).boundary M) x) ≃ₜ Circle × Circle)) :
    ∃ 𝒯 : Set (Set M), Manifold3.IsTorusDecomposition (𝓡∂ 3) 𝒯 := by
  obtain ⟨𝒯, c, hfin, hd, hinc, hc, h0, hint, hgeo⟩ := hfamily
  have hS : IsCompact (⋃₀ 𝒯) :=
    hfin.isCompact_sUnion fun T hT => TorusFamily.isCompact (hinc T hT)
  have hcl : IsClosed (c '' {p | p.2 ∈ Icc (-1 : ℝ) 1}) := by
    have : CompactSpace ↥(⋃₀ 𝒯) := isCompact_iff_compactSpace.1 hS
    rw [show {p : ↥(⋃₀ 𝒯) × ℝ | p.2 ∈ Icc (-1 : ℝ) 1} = univ ×ˢ Icc (-1 : ℝ) 1 by ext; simp]
    exact ((isCompact_univ.prod isCompact_Icc).image hc.continuous).isClosed
  refine ⟨𝒯, hfin, hd, hinc, cutSet c, isCutAlong_of_collar hc h0 hcl, fun x hx => ?_⟩
  rcases 𝒯.eq_empty_or_nonempty with rfl | hne
  · let e : ↥(connectedComponentIn (cutSet c) x) ≃ₜ M :=
      (Homeomorph.setCongr (show connectedComponentIn (cutSet c) x = univ by
        have hu : cutSet c = univ := eq_univ_of_forall fun y => by
          rintro ⟨⟨⟨z, hz⟩, t⟩, -, -⟩
          simp at hz
        rw [hu, connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ])).trans
        (Homeomorph.Set.univ M)
    exact (seifertFibration_or_isAtoroidal_of_isGeomAtoroidal hsplit hclosed hM hirr hbd
      ((hgeo x hx).of_homeomorph e)).imp (fun ⟨S⟩ => ⟨S.map e.symm⟩)
      (TorusFamily.isAtoroidal_congr e.symm)
  · exact hsplit _ (isToralPiece_piece hfin hd hinc hc h0 hint hM hirr hbd hne hx)
      (manifold3IsOrientable_piece_tori hM hfin hd hinc hc hx) (hgeo x hx)

universe u

/-- Torus decompositions of the manifolds in `Type` give them for all manifolds. -/
theorem exists_isTorusDecomposition_of_smallModel
    (key : ∀ (M₀ : Type) [TopologicalSpace M₀] [T2Space M₀] [SecondCountableTopology M₀]
      [ChartedSpace (EuclideanHalfSpace 3) M₀] [IsManifold (𝓡∂ 3) ∞ M₀] [CompactSpace M₀]
      [ConnectedSpace M₀], Manifold.IsOrientableB (𝓡∂ 3) M₀ → Manifold3.IsIrreducible M₀ →
      (∀ x ∈ (𝓡∂ 3).boundary M₀,
        Nonempty (↥(connectedComponentIn ((𝓡∂ 3).boundary M₀) x) ≃ₜ Circle × Circle)) →
      ∃ 𝒯 : Set (Set M₀), Manifold3.IsTorusDecomposition (𝓡∂ 3) 𝒯)
    (M : Type u) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
    [ConnectedSpace M] (hM : Manifold.IsOrientableB (𝓡∂ 3) M) (hirr : Manifold3.IsIrreducible M)
    (hbd : ∀ x ∈ (𝓡∂ 3).boundary M,
      Nonempty (↥(connectedComponentIn ((𝓡∂ 3).boundary M) x) ≃ₜ Circle × Circle)) :
    ∃ 𝒯 : Set (Set M), Manifold3.IsTorusDecomposition (𝓡∂ 3) 𝒯 := by
  have : Small.{0} M := Manifold.small_of_compactSpace_chartedSpace (EuclideanHalfSpace 3) M
  let e : Shrink.{0} M ≃ₜ M := (Shrink.homeomorph M).symm
  let _ : ChartedSpace (EuclideanHalfSpace 3) (Shrink.{0} M) := e.chartedSpacePullback
  have : IsManifold (𝓡∂ 3) ∞ (Shrink.{0} M) := e.isManifold_pullback (𝓡∂ 3) ∞
  have : IsManifold (𝓡∂ 3) 1 (Shrink.{0} M) := .of_le (n := ∞) (by simp)
  have : IsManifold (𝓡∂ 3) 1 M := .of_le (n := ∞) (by simp)
  let d : Shrink.{0} M ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ M := e.diffeomorphPullback (𝓡∂ 3) ∞
  have : CompactSpace (Shrink.{0} M) := e.symm.compactSpace
  have : T2Space (Shrink.{0} M) := e.symm.t2Space
  have : SecondCountableTopology (Shrink.{0} M) := e.secondCountableTopology
  have : ConnectedSpace (Shrink.{0} M) := e.symm.surjective.connectedSpace e.symm.continuous
  have hirr₀ : Manifold3.IsIrreducible (Shrink.{0} M) := fun c hc => by
    obtain ⟨f, hf, ho, hs⟩ := hirr (e ∘ c) (e.isOpenEmbedding.comp hc)
    refine ⟨e.symm ∘ f, e.symm.isEmbedding.comp hf, ?_, ?_⟩
    · rw [image_comp]
      exact e.symm.isOpenMap _ ho
    · rw [image_comp, hs, ← range_comp]
      exact congrArg range (funext fun x => e.symm_apply_apply _)
  obtain ⟨𝒯, h⟩ := key (Shrink.{0} M) (hM.of_diffeomorph (n := ∞) (by simp) d.symm) hirr₀
    fun x hx => by
      have hpre : d.toHomeomorph '' (𝓡∂ 3).boundary (Shrink.{0} M) = (𝓡∂ 3).boundary M := by
        rw [← d.isLocalDiffeomorph.preimage_boundary (by simp)]
        exact image_preimage_eq _ d.surjective
      have hc := d.toHomeomorph.image_connectedComponentIn hx
      rw [hpre] at hc
      obtain ⟨φ⟩ := hbd _ (hpre.subset (mem_image_of_mem _ hx))
      exact ⟨(d.toHomeomorph.image _).trans ((Homeomorph.setCongr hc).trans φ)⟩
  exact ⟨_, TorusFamily.isTorusDecomposition_image d h⟩

end NormalSurfaces.TorusUniqueness

end
