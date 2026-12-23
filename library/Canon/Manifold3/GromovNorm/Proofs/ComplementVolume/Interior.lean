/-
The torus decomposition of the interior of a compact 3-manifold that one of the manifold gives.
-/
import Canon.Bridge.Proofs.JSJ.Decompositions
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.Manifold3.GeometricDecomposition.OpenPieces
import Canon.Lemmas.TopManifold.CollarInterior
import Canon.Manifold3.GeometricDecomposition.Proofs.Transfer

/-!
# Decompositions of the interior

Incompressible tori in the interior of a compact 3-manifold `M` that cut it into Seifert fibred and
hyperbolic pieces are a geometric decomposition of the interior of `M`, given as an open embedding
`i : X → M` onto it.  The pieces of `X` are the interiors of the pieces of `M`, so the two have the
same total hyperbolic volume.

## Main results

* `Manifold3.OpenPieces.isGeometricDecomposition_interiorFamily`: the decomposition of the interior.
* `Manifold3.OpenPieces.tsum_volume_interiorFamily`: the total volume.
-/

noncomputable section

open Set Topology NormalSurfaces
open scoped Manifold ENNReal

namespace Manifold3.OpenPieces

section Band

variable {M X : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [CompactSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [TopologicalSpace X] {S : Set M}
  {c : ↥S × ℝ → M} {i : X → M} (hS : IsCompact S) (hc : IsOpenEmbedding c)
  (h0 : ∀ x : S, c (x, 0) = x) (hsurf : Canon.manifoldInterior 2 S = univ)
  (hd : Disjoint (range c) (TopManifold.boundary 3 M)) (hi : IsOpenEmbedding i)
  (hr : range i = (TopManifold.boundary 3 M)ᶜ)

include hS hc hsurf in
/-- A piece is a compact manifold. -/
theorem isTopologicalManifold_piece {y : M} (hy : y ∈ (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ) :
    CompactSpace ↥(connectedComponentIn (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ y) ∧
      ConnectedSpace ↥(connectedComponentIn (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ y) ∧
      TopManifold.IsTopologicalManifold 3
        ↥(connectedComponentIn (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ y) :=
  ⟨isCompact_iff_compactSpace.1 (TorusUniqueness.isClosed_piece hc hy).isCompact,
    isConnected_iff_connectedSpace.1 (isConnected_connectedComponentIn_iff.2 hy),
    .ofOther (TorusUniqueness.isTopologicalManifoldWithBoundary_piece hS hc hy hsurf)⟩

include hS hc h0 hsurf hd in
/-- The component that contains a piece, off the boundary of the manifold, is the interior of the
piece. -/
theorem nonempty_homeomorph_diff {y : M} (hy : y ∈ (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ) :
    Nonempty (↥(connectedComponentIn Sᶜ y \ TopManifold.boundary 3 M) ≃ₜ
      ↥(TopManifold.boundary 3
        ↥(connectedComponentIn (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ y))ᶜ) := by
  obtain ⟨h, hmove⟩ := exists_homeomorph_piece hS hc h0 hy
  exact GeometricDecompositionTransfer.nonempty_homeomorph_interior hS hc hsurf hd hy h hmove

include hS hc h0 hsurf hd in
/-- The component that contains a piece is connected off the boundary of the manifold. -/
theorem isConnected_diff {y : M} (hy : y ∈ (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ) :
    IsConnected (connectedComponentIn Sᶜ y \ TopManifold.boundary 3 M) := by
  obtain ⟨e⟩ := nonempty_homeomorph_diff hS hc h0 hsurf hd hy
  obtain ⟨_, _, hP⟩ := isTopologicalManifold_piece hS hc hsurf hy
  obtain ⟨G, -, hG, -⟩ := TopManifold.exists_push_off_boundary hP
  have : PreconnectedSpace ↥(TopManifold.boundary 3
      ↥(connectedComponentIn (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ y))ᶜ :=
    isPreconnected_iff_preconnectedSpace.1 (TopManifold.isPreconnected_compl_boundary hP)
  have : ConnectedSpace ↥(TopManifold.boundary 3
      ↥(connectedComponentIn (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ y))ᶜ :=
    { toNonempty := ⟨_, hG ⟨y, mem_connectedComponentIn hy⟩⟩ }
  exact isConnected_iff_connectedSpace.2 (e.symm.surjective.connectedSpace e.symm.continuous)

include hS hc h0 hsurf hd hi hr in
/-- **The components in the interior** are those of the manifold, read in the interior. -/
theorem connectedComponentIn_preimage {y : M} (hy : y ∈ (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ) {x : X}
    (hx : i x ∈ connectedComponentIn Sᶜ y) :
    connectedComponentIn (i ⁻¹' S)ᶜ x = i ⁻¹' connectedComponentIn Sᶜ y := by
  have hxS : i x ∉ S := connectedComponentIn_subset _ _ hx
  refine subset_antisymm (fun z hz => ?_) (IsPreconnected.subset_connectedComponentIn ?_ hx
    (preimage_mono (connectedComponentIn_subset _ _)))
  · rw [connectedComponentIn_eq hx]
    refine (isPreconnected_connectedComponentIn.image i hi.continuous.continuousOn
      ).subset_connectedComponentIn ⟨x, mem_connectedComponentIn hxS, rfl⟩ ?_ ⟨z, hz, rfl⟩
    exact image_subset_iff.2 (connectedComponentIn_subset _ _)
  · have h : i ⁻¹' connectedComponentIn Sᶜ y =
        i ⁻¹' (connectedComponentIn Sᶜ y \ TopManifold.boundary 3 M) := by
      rw [preimage_sdiff, ← compl_compl (TopManifold.boundary 3 M), ← hr, preimage_compl,
        preimage_range, compl_univ, sdiff_empty]
    rw [h]
    refine (isConnected_diff hS hc h0 hsurf hd hy).isPreconnected.preimage_of_isOpenMap hi.injective
      hi.isOpenMap ?_
    rw [hr]
    exact fun z hz => hz.2

include hS hc h0 hsurf hd hi hr in
/-- The component that contains a piece, read in the interior, is the interior of the piece. -/
theorem nonempty_homeomorph_preimage {y : M} (hy : y ∈ (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ) :
    Nonempty (↥(i ⁻¹' connectedComponentIn Sᶜ y) ≃ₜ ↥(TopManifold.boundary 3
      ↥(connectedComponentIn (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ y))ᶜ) := by
  obtain ⟨e⟩ := nonempty_homeomorph_diff hS hc h0 hsurf hd hy
  refine ⟨(hi.isEmbedding.homeomorphImage _).trans ((Homeomorph.setCongr ?_).trans e)⟩
  rw [image_preimage_eq_inter_range, hr, sdiff_eq]

end Band

section Tori

variable {M X : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [CompactSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [TopologicalSpace X] {𝒯 : Set (Set M)}
  {c : ↥(⋃₀ 𝒯) × ℝ → M} {i : X → M} (hfin : 𝒯.Finite) (hdis : 𝒯.PairwiseDisjoint id)
  (hinc : ∀ T ∈ 𝒯, IsIncompressibleTorus (𝓡∂ 3) T) (hc : IsOpenEmbedding c)
  (h0 : ∀ x, c (x, 0) = x) (hint : range c ⊆ (𝓡∂ 3).interior M) (hi : IsOpenEmbedding i)
  (hr : range i = (TopManifold.boundary 3 M)ᶜ)

/-- A family of subsets of a manifold `M` read in the interior `i : X → M`. -/
def interiorFamily (i : X → M) (𝒯 : Set (Set M)) : Set (Set X) := (i ⁻¹' ·) '' 𝒯

omit [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [TopologicalSpace X] in
/-- The union of the family in the interior. -/
theorem sUnion_interiorFamily : ⋃₀ interiorFamily i 𝒯 = i ⁻¹' ⋃₀ 𝒯 := by
  rw [interiorFamily, sUnion_image, preimage_sUnion]

omit [T2Space M] [SecondCountableTopology M] [CompactSpace M] in
include h0 hint in
/-- The tori lie in the interior. -/
theorem subset_compl_boundary {T : Set M} (hT : T ∈ 𝒯) : T ⊆ (TopManifold.boundary 3 M)ᶜ := by
  intro z hz
  have h := hint ⟨(⟨z, T, hT, hz⟩, 0), h0 _⟩
  rw [TopManifold.boundary_eq_modelBoundary, ModelWithCorners.compl_boundary]
  exact h

omit [SecondCountableTopology M] [CompactSpace M] in
include hfin hdis hinc hc h0 hint hi hr in
/-- The tori are two-sided incompressible tori in the interior. -/
theorem torus_interiorFamily (hX : TopManifold.IsTopologicalManifold 3 X)
    (hb : TopManifold.boundary 3 X = ∅) {T : Set M} (hT : T ∈ 𝒯) :
    Nonempty (↥(i ⁻¹' T) ≃ₜ Circle × Circle) ∧ IsTwoSided (i ⁻¹' T) ∧
      IsIncompressible (i ⁻¹' T) := by
  have hTr : T ⊆ range i := hr ▸ subset_compl_boundary h0 hint hT
  obtain ⟨e₀⟩ := TorusFamily.nonempty_homeomorph (hinc T hT)
  let e : ↥(i ⁻¹' T) ≃ₜ ↥T := (hi.isEmbedding.homeomorphImage _).trans
    (Homeomorph.setCongr (image_preimage_eq_of_subset hTr))
  have he : ∀ z, (e z : M) = i z := fun _ => rfl
  refine ⟨⟨e.trans e₀.symm⟩, ?_, ?_⟩
  · -- the band about the torus, carried to the interior
    have hcr : ∀ p, c p ∈ range i := fun p => by
      have h := hint ⟨p, rfl⟩
      rw [hr, TopManifold.boundary_eq_modelBoundary, ModelWithCorners.compl_boundary]
      exact h
    choose d hdc using hcr
    let j : T → ↥(⋃₀ 𝒯) := Set.inclusion (subset_sUnion_of_mem hT)
    have hj : IsOpenEmbedding j := TorusFamily.isOpenEmbedding_inclusion hfin hdis hinc hT
    have hd : IsOpenEmbedding (d ∘ Prod.map j id) := by
      refine IsOpenEmbedding.of_comp _ hi ?_
      rw [show i ∘ (d ∘ Prod.map j id) = c ∘ Prod.map j (id : ℝ → ℝ) from funext fun p => hdc _]
      exact hc.comp (hj.prodMap IsOpenEmbedding.id)
    have h := isTwoSided_of_isOpenEmbedding_real_of_disjoint hd
      (by rw [hb]; exact disjoint_bot_right)
    convert h using 1
    ext z
    constructor
    · intro hz
      exact ⟨⟨i z, hz⟩, hi.injective ((hdc _).trans (h0 _))⟩
    · rintro ⟨x, rfl⟩
      show i (d (j x, 0)) ∈ T
      rw [hdc, h0]
      exact x.2
  · have hinj : IsPi1Injective (i ⁻¹' T) := by
      intro x a b hab
      have h : ∀ a, FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(T, M)) (e x)
          (FundamentalGroup.map (e : C(↥(i ⁻¹' T), T)) x a) =
            FundamentalGroup.map (⟨i, hi.continuous⟩ : C(X, M)) x.1 (FundamentalGroup.map
              (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(i ⁻¹' T), X)) x a) := fun a =>
        (FundamentalGroup.map_comp_apply _ _ x a).symm.trans (FundamentalGroup.map_comp_apply
          (⟨i, hi.continuous⟩ : C(X, M)) ⟨Subtype.val, continuous_subtype_val⟩ x a)
      exact (FundamentalGroup.map_homeomorph_bijective e x).1
        (TorusFamily.isPi1Injective (hinc T hT) (e x)
          ((h a).trans ((congrArg _ hab).trans (h b).symm)))
    exact hinj.isLoopContractible.isIncompressible_of_torus hX ⟨e.trans e₀.symm⟩

/-- The pieces of the cut manifold with a complete hyperbolic structure of finite volume on the
interior. -/
def hyperbolicCutPieces (c : ↥(⋃₀ 𝒯) × ℝ → M) : Set (Set M) :=
  {P | (∃ y ∈ (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ,
      P = connectedComponentIn (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ y) ∧
    ∃ H : Hyperbolic.CompleteStructure ↥(TopManifold.boundary 3 ↥P)ᶜ, H.volume ≠ ⊤}

include hfin hdis hinc hc h0 hint hi hr in
/-- **The geometric decomposition of the interior.**  If every piece is Seifert fibred or has a
complete hyperbolic structure of finite volume on its interior, the tori are a geometric
decomposition of the interior. -/
theorem isGeometricDecomposition_interiorFamily (hX : TopManifold.IsTopologicalManifold 3 X)
    (hb : TopManifold.boundary 3 X = ∅)
    (hpiece : ∀ y ∈ (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ,
      Nonempty (SeifertFibration ↥(connectedComponentIn (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ y)) ∨
      ∃ H : Hyperbolic.CompleteStructure ↥(TopManifold.boundary 3
        ↥(connectedComponentIn (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ y))ᶜ, H.volume < ⊤) :
    IsGeometricDecomposition (interiorFamily i 𝒯) := by
  have hS : IsCompact (⋃₀ 𝒯) := hfin.isCompact_sUnion fun F hF => TorusFamily.isCompact (hinc F hF)
  have hsurf := TorusUniqueness.manifoldInterior_sUnion_tori hfin hdis hinc
  have hd : Disjoint (range c) (TopManifold.boundary 3 M) := by
    rw [TopManifold.boundary_eq_modelBoundary, ← ModelWithCorners.compl_interior]
    exact disjoint_compl_right.mono_left hint
  refine ⟨hfin.image _, ?_, ?_, fun x hx => ?_⟩
  · rintro _ ⟨T, hT, rfl⟩ _ ⟨T', hT', rfl⟩ hne
    exact (hdis hT hT' fun h => hne (congrArg _ h)).preimage i
  · rintro _ ⟨T, hT, rfl⟩
    exact torus_interiorFamily hfin hdis hinc hc h0 hint hi hr hX hb hT
  · rw [sUnion_interiorFamily] at hx ⊢
    obtain ⟨y, hy, hxy⟩ := exists_mem_cut_component_eq hc h0 (x := i x) hx
    have hxC : i x ∈ connectedComponentIn (⋃₀ 𝒯)ᶜ y := hxy ▸ mem_connectedComponentIn hx
    rw [connectedComponentIn_preimage hS hc h0 hsurf hd hi hr hy hxC]
    obtain ⟨e⟩ := nonempty_homeomorph_preimage hS hc h0 hsurf hd hi hr hy
    rcases hpiece y hy with ⟨⟨F⟩⟩ | ⟨H, hH⟩
    · obtain ⟨_, _, hP⟩ := isTopologicalManifold_piece hS hc hsurf hy
      have hcl := TopManifold.isClosed_boundary_of_forall_exists_chart fun z =>
        hP.exists_halfSpace_chart z
      exact .inl ⟨(F.restrictCompl _ hcl fun a ha b hab => F.mem_boundary_of_rel ha
        (F.fibres.symm hab)).map e.symm⟩
    · refine .inr ⟨H.transport ((Homeomorph.setCongr ?_).trans e), .inl ?_⟩
      · rw [hb, sdiff_empty]
      · rwa [Hyperbolic.CompleteStructure.transport_volume]

include hfin hdis hinc hc h0 hint hi hr in
/-- **The volumes of the pieces.**  The hyperbolic volumes of the pieces of the interior add up to
those of the interiors of the pieces of the cut manifold. -/
theorem tsum_volume_interiorFamily (hb : TopManifold.boundary 3 X = ∅) :
    ∑' Q : hyperbolicPieces (interiorFamily i 𝒯), Hyperbolic.volume ↥Q.1 =
      ∑' P : hyperbolicCutPieces c, Hyperbolic.volume ↥(TopManifold.boundary 3 ↥P.1)ᶜ := by
  have hS : IsCompact (⋃₀ 𝒯) := hfin.isCompact_sUnion fun F hF => TorusFamily.isCompact (hinc F hF)
  have hsurf := TorusUniqueness.manifoldInterior_sUnion_tori hfin hdis hinc
  have hd : Disjoint (range c) (TopManifold.boundary 3 M) := by
    rw [TopManifold.boundary_eq_modelBoundary, ← ModelWithCorners.compl_interior]
    exact disjoint_compl_right.mono_left hint
  set N : Set M := (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ with hN
  have hcomp : ∀ {y y' : M}, y ∈ N → y' ∈ N →
      connectedComponentIn N y = connectedComponentIn N y' →
        connectedComponentIn (⋃₀ 𝒯)ᶜ y = connectedComponentIn (⋃₀ 𝒯)ᶜ y' := fun {y y'} hy hy' h =>
    connectedComponentIn_eq (connectedComponentIn_mono y (cut_subset_compl h0)
      (h ▸ mem_connectedComponentIn hy'))
  have hmem : ∀ {y : M}, y ∈ N → ∃ x, i x ∈ connectedComponentIn (⋃₀ 𝒯)ᶜ y := fun {y} hy => by
    obtain ⟨z, hz, hzb⟩ := (isConnected_diff hS hc h0 hsurf hd hy).nonempty
    obtain ⟨x, rfl⟩ := hr.symm.subset hzb
    exact ⟨x, hz⟩
  have hiff : ∀ {y : M}, y ∈ N →
      (i ⁻¹' connectedComponentIn (⋃₀ 𝒯)ᶜ y ∈ hyperbolicPieces (interiorFamily i 𝒯) ↔
        ∃ H : Hyperbolic.CompleteStructure ↥(TopManifold.boundary 3 ↥(connectedComponentIn N y))ᶜ,
          H.volume ≠ ⊤) := fun {y} hy => by
    obtain ⟨e⟩ := nonempty_homeomorph_preimage hS hc h0 hsurf hd hi hr hy
    obtain ⟨x, hx⟩ := hmem hy
    have hP : i ⁻¹' connectedComponentIn (⋃₀ 𝒯)ᶜ y ∈
        Canon.decompositionPieces (interiorFamily i 𝒯) := by
      refine ⟨x, ?_, ?_⟩
      · rw [sUnion_interiorFamily]
        exact fun h => connectedComponentIn_subset (⋃₀ 𝒯)ᶜ y hx h
      · rw [sUnion_interiorFamily]
        exact connectedComponentIn_preimage hS hc h0 hsurf hd hi hr hy hx
    rw [hyperbolicPieces, mem_ofPred_eq, and_iff_right hP, ← exists_completeStructure_iff hb]
    have e' := (Homeomorph.setCongr (show i ⁻¹' connectedComponentIn (⋃₀ 𝒯)ᶜ y \
        TopManifold.boundary 3 X = i ⁻¹' connectedComponentIn (⋃₀ 𝒯)ᶜ y by
      rw [hb, sdiff_empty])).trans e
    constructor
    · rintro ⟨H, hH⟩
      exact ⟨H.transport e'.symm, by
        rw [Hyperbolic.CompleteStructure.transport_volume]; exact hH.ne⟩
    · rintro ⟨H, hH⟩
      exact ⟨H.transport e', by
        rw [Hyperbolic.CompleteStructure.transport_volume]; exact hH.lt_top⟩
  -- the component that contains a piece
  have hpt : ∀ P : hyperbolicCutPieces c, ∃ y ∈ N, P.1 = connectedComponentIn N y := fun P => P.2.1
  choose y hy hPy using hpt
  let f : hyperbolicCutPieces c → hyperbolicPieces (interiorFamily i 𝒯) := fun P =>
    ⟨i ⁻¹' connectedComponentIn (⋃₀ 𝒯)ᶜ (y P), (hiff (hy P)).2 (hPy P ▸ P.2.2)⟩
  have hf : Function.Bijective f := by
    constructor
    · intro P P' h
      obtain ⟨x, hx⟩ := hmem (hy P)
      have hx' : i x ∈ connectedComponentIn (⋃₀ 𝒯)ᶜ (y P') :=
        (congrArg Subtype.val h : i ⁻¹' _ = i ⁻¹' _).subset hx
      refine Subtype.ext ((hPy P).trans (Eq.trans ?_ (hPy P').symm))
      exact piece_eq_of_component_eq hS hc h0 (hy P) (hy P')
        ((connectedComponentIn_eq hx).trans (connectedComponentIn_eq hx').symm)
    · rintro ⟨Q, ⟨x, hx, rfl⟩, hQ⟩
      have hx' : i x ∉ ⋃₀ 𝒯 := by rwa [sUnion_interiorFamily] at hx
      obtain ⟨z, hz, hxz⟩ := exists_mem_cut_component_eq hc h0 hx'
      have hxC : i x ∈ connectedComponentIn (⋃₀ 𝒯)ᶜ z := hxz ▸ mem_connectedComponentIn hx'
      have hQz : connectedComponentIn (⋃₀ interiorFamily i 𝒯)ᶜ x =
          i ⁻¹' connectedComponentIn (⋃₀ 𝒯)ᶜ z := by
        rw [sUnion_interiorFamily]
        exact connectedComponentIn_preimage hS hc h0 hsurf hd hi hr hz hxC
      let P : hyperbolicCutPieces c := ⟨connectedComponentIn N z, ⟨z, hz, rfl⟩,
        (hiff hz).1 (hQz ▸ ⟨⟨x, hx, rfl⟩, hQ⟩)⟩
      refine ⟨P, Subtype.ext (Eq.trans ?_ hQz.symm)⟩
      exact congrArg (i ⁻¹' ·) (hcomp (hy P) hz (hPy P).symm)
  refine ((Equiv.ofBijective f hf).tsum_eq _).symm.trans (tsum_congr fun P => ?_)
  obtain ⟨e⟩ := nonempty_homeomorph_preimage hS hc h0 hsurf hd hi hr (hy P)
  refine (Hyperbolic.CompleteStructure.iInf_volume_congr e).trans ?_
  rw [← hN, ← hPy P]
  rfl

end Tori

end Manifold3.OpenPieces

end
