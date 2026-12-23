/-
The geometric decomposition of the interior of a compact 3-manifold.
-/
import Canon.Bridge.Proofs.JSJ.Convert
import Canon.Lemmas.Manifold3.ClopenPiece
import Canon.Lemmas.TopManifold.CollarInterior
import Canon.Lemmas.TopManifold.Double
import Canon.Manifold3.GeometricDecomposition.Proofs.Transfer

/-!
# The interior of a manifold cut along tori

Let `f : X → M` be an embedding onto the interior of a compact 3-manifold `M`, and let a family of
incompressible tori with a collar cut `M` into pieces.  The components of the complement of the
tori in `X` are the interiors of the pieces.  So if every piece is Seifert fibred or hyperbolic of
finite volume, the tori are a geometric decomposition of `X`, and its hyperbolic pieces have the
volumes of the hyperbolic pieces of `M`.

## Main results

* `RefinedNotions.isGeometricDecomposition_preimage`
* `RefinedNotions.tsum_volume_hyperbolicPieces_preimage`
-/

noncomputable section

open Set Topology NormalSurfaces Manifold3
open scoped Manifold ContDiff ENNReal

namespace RefinedNotions

variable {M X : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [TopologicalSpace X] {𝒯 : Set (Set M)}
  {c : ↥(⋃₀ 𝒯) × ℝ → M} {f : X → M} (hfin : 𝒯.Finite) (hdis : 𝒯.PairwiseDisjoint id)
  (hinc : ∀ T ∈ 𝒯, IsIncompressibleTorus (𝓡∂ 3) T) (hc : IsOpenEmbedding c)
  (h0 : ∀ x, c (x, 0) = x) (hint : range c ⊆ (𝓡∂ 3).interior M) (hf : IsOpenEmbedding f)
  (hr : range f = (TopManifold.boundary 3 M)ᶜ)

include hfin hdis hinc hc h0 hint hf hr in
/-- The tori are two-sided incompressible tori of the interior. -/
private theorem torus_preimage {T : Set M} (hT : T ∈ 𝒯) :
    Nonempty (↥(f ⁻¹' T) ≃ₜ Circle × Circle) ∧ IsTwoSided (f ⁻¹' T) ∧
      IsIncompressible (f ⁻¹' T) := by
  have hcr : range c ⊆ range f := by
    rwa [hr, TopManifold.boundary_eq_modelBoundary, ModelWithCorners.compl_boundary]
  have hfT : f '' (f ⁻¹' T) = T := image_preimage_eq_of_subset fun x hx =>
    hcr ⟨(⟨x, T, hT, hx⟩, 0), h0 _⟩
  obtain ⟨φ⟩ := TorusFamily.nonempty_homeomorph (hinc T hT)
  refine ⟨⟨(hf.isEmbedding.homeomorphImage _).trans ((Homeomorph.setCongr hfT).trans φ.symm)⟩, ?_,
    IsIncompressible.of_image_of_isOpenEmbedding (hfT.symm ▸
      GeometricDecompositionTransfer.isIncompressible_of_isIncompressibleTorus (hinc T hT)) hf⟩
  let i : T → ↥(⋃₀ 𝒯) := Set.inclusion (subset_sUnion_of_mem hT)
  choose g hg using fun p : T × ℝ => hcr (mem_range_self (i p.1, p.2))
  have hgo : IsOpenEmbedding g := .of_comp g hf <| by
    rw [show f ∘ g = c ∘ Prod.map i id from funext hg]
    exact hc.comp ((TorusFamily.isOpenEmbedding_inclusion hfin hdis hinc hT).prodMap .id)
  convert isTwoSided_range_of_isOpenEmbedding_real hgo using 1
  ext x
  constructor
  · intro hx
    exact ⟨⟨f x, hx⟩, hf.injective ((hg _).trans (h0 _))⟩
  · rintro ⟨t, rfl⟩
    rw [mem_preimage, hg, h0]
    exact t.2

omit [T2Space M] [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace 3) M] in
include hf hr in
/-- The interior has no boundary points. -/
private theorem boundary_eq_empty : TopManifold.boundary 3 X = ∅ := eq_empty_of_forall_notMem fun z hz =>
  hr.subset (mem_range_self z) ((TopManifold.mem_boundary_iff_of_isOpenEmbedding hf z).2 hz)

variable [CompactSpace M]

include hfin hdis hinc hc h0 hint hf hr in
/-- **The components in the interior** are the interiors of the pieces. -/
private theorem piece_preimage {y : M} (hy : y ∈ (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ) :
    TopManifold.IsTopologicalManifold 3
        ↥(connectedComponentIn (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ y) ∧
      Nonempty (↥(f ⁻¹' connectedComponentIn (⋃₀ 𝒯)ᶜ y) ≃ₜ ↥(TopManifold.boundary 3
        ↥(connectedComponentIn (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ y))ᶜ) ∧
      ∀ x, f x ∈ connectedComponentIn (⋃₀ 𝒯)ᶜ y →
        connectedComponentIn (f ⁻¹' ⋃₀ 𝒯)ᶜ x = f ⁻¹' connectedComponentIn (⋃₀ 𝒯)ᶜ y := by
  have hS := hfin.isCompact_sUnion fun T hT => TorusFamily.isCompact (hinc T hT)
  have hsurf := TorusUniqueness.manifoldInterior_sUnion_tori hfin hdis hinc
  obtain ⟨h, hmove⟩ := exists_homeomorph_piece hS hc h0 hy
  obtain ⟨e⟩ := GeometricDecompositionTransfer.nonempty_homeomorph_interior hS hc hsurf (by
    rw [TopManifold.boundary_eq_modelBoundary, ← ModelWithCorners.compl_interior]
    exact disjoint_compl_right.mono_left hint) hy h hmove
  have hcut : IsClosed (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ :=
    (hc.isOpenMap _ (isOpen_Ioo.preimage continuous_snd)).isClosed_compl
  have hK := TopManifold.IsTopologicalManifold.ofOther
    (TorusUniqueness.isTopologicalManifoldWithBoundary_piece hS hc hy hsurf)
  set K := connectedComponentIn (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ y with hKdef
  have : CompactSpace K := by
    rw [← isCompact_iff_compactSpace, hKdef, connectedComponentIn_eq_image hy]
    exact (hcut.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_connectedComponent).isCompact
  have : ConnectedSpace K :=
    isConnected_iff_connectedSpace.1 (isConnected_connectedComponentIn_iff.2 hy)
  let e' : ↥(f ⁻¹' connectedComponentIn (⋃₀ 𝒯)ᶜ y) ≃ₜ ↥(TopManifold.boundary 3 K)ᶜ :=
    (hf.isEmbedding.homeomorphImage _).trans ((Homeomorph.setCongr
      (by rw [image_preimage_eq_inter_range, hr]; rfl)).trans e)
  refine ⟨hK, ⟨e'⟩, fun x hx => ?_⟩
  have hpre : IsPreconnected (f ⁻¹' connectedComponentIn (⋃₀ 𝒯)ᶜ y) := by
    have := isPreconnected_iff_preconnectedSpace.1 (TopManifold.isPreconnected_compl_boundary hK)
    have h := isPreconnected_range (continuous_subtype_val.comp e'.symm.continuous)
    rwa [range_comp, e'.symm.surjective.range_eq, image_univ, Subtype.range_coe] at h
  refine subset_antisymm ?_ (hpre.subset_connectedComponentIn hx
    (preimage_mono (connectedComponentIn_subset _ _)))
  rw [← image_subset_iff, connectedComponentIn_eq hx]
  exact (isPreconnected_connectedComponentIn.image f
    hf.continuous.continuousOn).subset_connectedComponentIn
    (mem_image_of_mem _ (mem_connectedComponentIn (connectedComponentIn_subset _ _ hx :)))
    (image_subset_iff.2 (connectedComponentIn_subset _ _))

include hfin hdis hinc hc h0 hint hf hr in
/-- **The tori are a geometric decomposition of the interior** when every piece is Seifert fibred
or hyperbolic of finite volume. -/
theorem isGeometricDecomposition_preimage (hpiece : ∀ y ∈ (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ,
      Nonempty (SeifertFibration ↥(connectedComponentIn (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ y)) ∨
      ∃ H : Hyperbolic.CompleteStructure ↥(TopManifold.boundary 3
        ↥(connectedComponentIn (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ y))ᶜ, H.volume ≠ ⊤) :
    IsGeometricDecomposition (preimage f '' 𝒯) := by
  refine ⟨hfin.image _, ?_, forall_mem_image.2 fun T hT =>
    torus_preimage hfin hdis hinc hc h0 hint hf hr hT, fun x hx => ?_⟩
  · rintro _ ⟨T, hT, rfl⟩ _ ⟨T', hT', rfl⟩ hne
    exact (hdis hT hT' fun h => hne (h ▸ rfl)).preimage f
  rw [sUnion_image, ← preimage_sUnion] at hx ⊢
  obtain ⟨y, hy, hxy⟩ := exists_mem_connectedComponentIn_compl hc h0 hx
  obtain ⟨hK, ⟨e⟩, hcomp⟩ := piece_preimage hfin hdis hinc hc h0 hint hf hr hy
  rw [hcomp x (connectedComponentIn_eq hxy ▸ mem_connectedComponentIn hx)]
  rcases hpiece y hy with ⟨⟨F⟩⟩ | ⟨H, hH⟩
  · exact .inl ⟨(F.restrictCompl _ (TopManifold.isClosed_boundary_of_forall_exists_chart
      fun z => hK.exists_halfSpace_chart z) fun a ha b hab =>
        F.mem_boundary_of_rel ha (F.fibres.symm hab)).map e.symm⟩
  · let e' : ↥(f ⁻¹' connectedComponentIn (⋃₀ 𝒯)ᶜ y \ TopManifold.boundary 3 X) ≃ₜ
        ↥(f ⁻¹' connectedComponentIn (⋃₀ 𝒯)ᶜ y) :=
      Homeomorph.setCongr (by rw [boundary_eq_empty hf hr, sdiff_empty])
    exact .inr ⟨H.transport (e'.trans e), .inl (by rwa [H.transport_volume, lt_top_iff_ne_top])⟩

include hfin hdis hinc hc h0 hint hf hr in
/-- **The hyperbolic pieces** of the interior have the volumes of those of the manifold. -/
theorem tsum_volume_hyperbolicPieces_preimage :
    ∑' P : hyperbolicPieces (preimage f '' 𝒯), Hyperbolic.volume ↥P.1 =
      ∑' P : {P : Set M | (∃ y ∈ (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ,
          P = connectedComponentIn (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ y) ∧
          ∃ H : Hyperbolic.CompleteStructure ↥(TopManifold.boundary 3 ↥P)ᶜ, H.volume ≠ ⊤},
        Hyperbolic.volume ↥(TopManifold.boundary 3 ↥P.1)ᶜ := by
  have hS := hfin.isCompact_sUnion fun T hT => TorusFamily.isCompact (hinc T hT)
  have hpiece := fun {y} => piece_preimage hfin hdis hinc hc h0 hint hf hr (y := y)
  have hinter := fun {y} => connectedComponentIn_compl_inter hS hc h0 (y := y)
  have hmeet := fun {x} => exists_mem_connectedComponentIn_compl hc h0 (x := x)
  set N := (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ
  let Φ : Set M → Set X := fun P => f ⁻¹' ⋃ y ∈ P, connectedComponentIn (⋃₀ 𝒯)ᶜ y
  have hΦ : ∀ {y}, y ∈ N → Φ (connectedComponentIn N y) =
      f ⁻¹' connectedComponentIn (⋃₀ 𝒯)ᶜ y := fun {y} hy => by
    refine congrArg (preimage f) (subset_antisymm (iUnion₂_subset fun z hz => ?_)
      (subset_biUnion_of_mem (u := fun y => connectedComponentIn (⋃₀ 𝒯)ᶜ y)
        (mem_connectedComponentIn hy)))
    rw [← hinter hy] at hz
    exact (connectedComponentIn_eq hz.1).ge
  have hne : ∀ {y}, y ∈ N → (∃ H : Hyperbolic.CompleteStructure
      ↥(TopManifold.boundary 3 ↥(connectedComponentIn N y))ᶜ, H.volume ≠ ⊤) →
      (f ⁻¹' connectedComponentIn (⋃₀ 𝒯)ᶜ y).Nonempty := fun hy ⟨H, _⟩ =>
    let ⟨e⟩ := (hpiece hy).2.1
    let ⟨w⟩ := H.connectedSpace.toNonempty
    ⟨_, (e.symm w).2⟩
  have hvol : ∀ {y}, y ∈ N →
      ((∃ v : ℝ, Canon.HasHyperbolicVolume (f ⁻¹' connectedComponentIn (⋃₀ 𝒯)ᶜ y) v) ↔
        ∃ H : Hyperbolic.CompleteStructure
          ↥(TopManifold.boundary 3 ↥(connectedComponentIn N y))ᶜ, H.volume ≠ ⊤) := fun {y} hy => by
    obtain ⟨e⟩ := (hpiece hy).2.1
    let e' := (Homeomorph.setCongr (show f ⁻¹' connectedComponentIn (⋃₀ 𝒯)ᶜ y \
      TopManifold.boundary 3 X = _ by rw [boundary_eq_empty hf hr, sdiff_empty])).trans e
    rw [← exists_completeStructure_iff (boundary_eq_empty hf hr)]
    exact ⟨fun ⟨H, hH⟩ => ⟨H.transport e'.symm, hH.ne⟩,
      fun ⟨H, hH⟩ => ⟨H.transport e', hH.lt_top⟩⟩
  have hB : hyperbolicPieces (preimage f '' 𝒯) =
      Φ '' {P : Set M | (∃ y ∈ N, P = connectedComponentIn N y) ∧
        ∃ H : Hyperbolic.CompleteStructure ↥(TopManifold.boundary 3 ↥P)ᶜ, H.volume ≠ ⊤} := by
    ext Q
    rw [hyperbolicPieces, mem_ofPred_eq, mem_decompositionPieces_iff, sUnion_image,
      ← preimage_sUnion]
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hv⟩
      obtain ⟨y, hy, hxy⟩ := hmeet hx
      have hxy' := (hpiece hy).2.2 x (connectedComponentIn_eq hxy ▸ mem_connectedComponentIn hx)
      rw [hxy'] at hv ⊢
      exact ⟨_, ⟨⟨y, hy, rfl⟩, (hvol hy).1 hv⟩, hΦ hy⟩
    · rintro ⟨_, ⟨⟨y, hy, rfl⟩, hH⟩, rfl⟩
      rw [hΦ hy]
      obtain ⟨x, hx⟩ := hne hy hH
      exact ⟨⟨x, connectedComponentIn_subset _ _ hx, ((hpiece hy).2.2 x hx).symm⟩, (hvol hy).2 hH⟩
  rw [hB, tsum_image (fun Q : Set X => Hyperbolic.volume ↥Q)]
  · refine tsum_congr ?_
    rintro ⟨_, ⟨y, hy, rfl⟩, -⟩
    obtain ⟨e⟩ := (hpiece hy).2.1
    exact Hyperbolic.CompleteStructure.iInf_volume_congr ((Homeomorph.setCongr (hΦ hy)).trans e)
  · rintro _ ⟨⟨y, hy, rfl⟩, hH⟩ _ ⟨⟨y', hy', rfl⟩, -⟩ h
    obtain ⟨x, hx⟩ := hne hy hH
    have hx' : x ∈ Φ (connectedComponentIn N y') := h ▸ (hΦ hy).symm ▸ hx
    rw [hΦ hy'] at hx'
    rw [← hinter hy, ← hinter hy', connectedComponentIn_eq hx, connectedComponentIn_eq hx']

end RefinedNotions

end
