/-
The geometrization theorem from connected manifolds in the lowest universe.
-/
import Canon.Hyperbolic.Manifold
import Canon.Lemmas.Knot.AmbientIsotopicGlue
import Canon.Lemmas.Manifold.HomeomorphPullbackDiffeomorph
import Canon.Lemmas.Manifold.Orientation.ModelChange
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold.SmallCompact
import Canon.Lemmas.Manifold3.ClopenPiece
import Canon.Lemmas.Manifold3.SeifertFibred.Basic
import Canon.Lemmas.TopManifold.Basic
import Canon.Manifold.Orientation
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Order.Minimal

/-!
# Geometric decompositions of the components of a manifold

A compact manifold is the disjoint sum of finitely many connected ones, each of which has a model
in `Type`.  A family of tori has geometric pieces exactly when its restrictions to all these models
have them, so the existence of such a family and the uniqueness of the minimal ones follow from the
connected case.

## Main results

* `Manifold3.GeometricDecompositionReduction.exists_and_ambientIsotopic_of_connected`
-/

noncomputable section

open Set Topology
open scoped Manifold ContDiff

namespace Manifold3.GeometricDecompositionReduction

universe u v

/-- The component of `x` outside `A` is Seifert fibred or its part off the boundary of `M` is
hyperbolic. -/
def IsGeometricAt {M : Type*} [TopologicalSpace M] (A : Set M) (x : M) : Prop :=
  Nonempty (SeifertFibration ↥(connectedComponentIn Aᶜ x)) ∨
    Nonempty (Hyperbolic.CompleteStructure
      ↥(connectedComponentIn Aᶜ x \ TopManifold.boundary 3 M))

/-- Finitely many disjoint two-sided incompressible tori with geometric components of the
complement. -/
def IsGeometricFamily {M : Type*} [TopologicalSpace M] (𝒯 : Set (Set M)) : Prop :=
  𝒯.Finite ∧ 𝒯.PairwiseDisjoint id ∧
    (∀ T ∈ 𝒯, Nonempty (T ≃ₜ Circle × Circle) ∧ IsTwoSided T ∧ IsIncompressible T) ∧
    ∀ x ∉ ⋃₀ 𝒯, IsGeometricAt (⋃₀ 𝒯) x

/-- Every component of the boundary is a torus. -/
def HasToralBoundary (M : Type*) [TopologicalSpace M] : Prop :=
  ∀ x ∈ TopManifold.boundary 3 M,
    Nonempty (↥(connectedComponentIn (TopManifold.boundary 3 M) x) ≃ₜ Circle × Circle)

/-- The components outside `A` without Seifert fibrations have finite volume. -/
def HasFiniteVolumeOff {M : Type*} [TopologicalSpace M] (A : Set M) : Prop :=
  ∀ x ∉ A, IsEmpty (SeifertFibration ↥(connectedComponentIn Aᶜ x)) →
    ∃ H : Hyperbolic.CompleteStructure
        ↥(connectedComponentIn Aᶜ x \ TopManifold.boundary 3 M), H.volume < ⊤

section Piece

variable {M : Type u} [TopologicalSpace M] {N : Type v} [TopologicalSpace N] {f : N → M}

/-- An open embedding with closed range carries the component of a point in a preimage onto the
component of the image point. -/
theorem image_connectedComponentIn_preimage (hf : IsOpenEmbedding f) (hcl : IsClosed (range f))
    {A : Set M} {x : N} (hx : f x ∈ A) :
    f '' connectedComponentIn (f ⁻¹' A) x = connectedComponentIn A (f x) := by
  rw [image_connectedComponentIn_of_isEmbedding hf.isEmbedding hx, image_preimage_eq_inter_range]
  refine (connectedComponentIn_mono _ inter_subset_left).antisymm
    (isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hx) ?_)
  exact subset_inter (connectedComponentIn_subset _ _)
    (isPreconnected_connectedComponentIn.subset_isClopen ⟨hcl, hf.isOpen_range⟩
      ⟨f x, mem_connectedComponentIn hx, mem_range_self x⟩)

variable (hf : IsOpenEmbedding f) (hcl : IsClosed (range f)) {A : Set M} {x : N}

include hf hcl in
/-- The component outside `A` and its part off the boundary, seen in the piece. -/
theorem exists_homeomorph_component (hx : f x ∉ A) :
    Nonempty (↥(connectedComponentIn (f ⁻¹' A)ᶜ x) ≃ₜ ↥(connectedComponentIn Aᶜ (f x))) ∧
      Nonempty (↥(connectedComponentIn (f ⁻¹' A)ᶜ x \ TopManifold.boundary 3 N) ≃ₜ
        ↥(connectedComponentIn Aᶜ (f x) \ TopManifold.boundary 3 M)) := by
  have h : f '' connectedComponentIn (f ⁻¹' A)ᶜ x = connectedComponentIn Aᶜ (f x) := by
    rw [← preimage_compl]
    exact image_connectedComponentIn_preimage hf hcl hx
  have h' : f '' (connectedComponentIn (f ⁻¹' A)ᶜ x \ TopManifold.boundary 3 N) =
      connectedComponentIn Aᶜ (f x) \ TopManifold.boundary 3 M := by
    rw [← show f ⁻¹' TopManifold.boundary 3 M = TopManifold.boundary 3 N from
      Set.ext fun z => TopManifold.mem_boundary_iff_of_isOpenEmbedding hf z,
      image_sdiff_preimage, h]
  exact ⟨⟨(hf.isEmbedding.homeomorphImage _).trans (Homeomorph.setCongr h)⟩,
    ⟨(hf.isEmbedding.homeomorphImage _).trans (Homeomorph.setCongr h')⟩⟩

include hf hcl in
/-- A piece sees whether the component outside a set is geometric. -/
theorem isGeometricAt_iff (hx : f x ∉ A) :
    IsGeometricAt A (f x) ↔ IsGeometricAt (f ⁻¹' A) x := by
  obtain ⟨⟨e⟩, ⟨e'⟩⟩ := exists_homeomorph_component hf hcl hx
  exact or_congr ⟨fun ⟨F⟩ => ⟨F.map e.symm⟩, fun ⟨F⟩ => ⟨F.map e⟩⟩
    ⟨fun ⟨H⟩ => ⟨{ H with homeomorph := e'.trans H.homeomorph }⟩,
      fun ⟨H⟩ => ⟨{ H with homeomorph := e'.symm.trans H.homeomorph }⟩⟩

include hf hcl in
/-- The finite volume is read in a piece. -/
theorem exists_volume_lt_top_of_preimage (hx : f x ∉ A)
    (h : HasFiniteVolumeOff (f ⁻¹' A))
    (hF : IsEmpty (SeifertFibration ↥(connectedComponentIn Aᶜ (f x)))) :
    ∃ H : Hyperbolic.CompleteStructure
      ↥(connectedComponentIn Aᶜ (f x) \ TopManifold.boundary 3 M), H.volume < ⊤ := by
  obtain ⟨⟨e⟩, ⟨e'⟩⟩ := exists_homeomorph_component hf hcl hx
  obtain ⟨H, hH⟩ := h x hx ⟨fun F => hF.false (F.map e)⟩
  exact ⟨{ H with homeomorph := e'.symm.trans H.homeomorph }, hH⟩

include hf hcl in
/-- A piece of a manifold with toral boundary has toral boundary. -/
theorem HasToralBoundary.of_isOpenEmbedding (h : HasToralBoundary M) : HasToralBoundary N := by
  intro z hz
  have hpre : f ⁻¹' TopManifold.boundary 3 M = TopManifold.boundary 3 N :=
    Set.ext fun w => TopManifold.mem_boundary_iff_of_isOpenEmbedding hf w
  rw [← hpre] at hz ⊢
  obtain ⟨φ⟩ := h (f z) hz
  exact ⟨(hf.isEmbedding.homeomorphImage _).trans
    ((Homeomorph.setCongr (image_connectedComponentIn_preimage hf hcl hz)).trans φ)⟩

end Piece

section Glue

variable {M : Type u} [TopologicalSpace M] {ι : Type u} {N : ι → Type v}
  [∀ i, TopologicalSpace (N i)] {f : ∀ i, N i → M} (hf : ∀ i, IsOpenEmbedding (f i))
  {π : M → ι} (hrange : ∀ i, range (f i) = π ⁻¹' {i}) (hcl : ∀ i, IsClosed (range (f i)))

omit [∀ i, TopologicalSpace (N i)] [TopologicalSpace M] in
include hrange in
/-- A point is the image of a point of its piece. -/
theorem exists_eq_apply (x : M) : ∃ i y, f i y = x :=
  ⟨π x, (hrange (π x)).symm.subset rfl⟩

/-- The members of a family of subsets that lie in a piece, seen in the piece. -/
def pieceFamily (i : ι) (𝒯 : Set (Set M)) : Set (Set (N i)) :=
  image (f i) ⁻¹' 𝒯

variable {𝒯 : Set (Set M)}

include hf hcl in
/-- A torus that meets a piece lies in it. -/
theorem subset_range_of_mem (htori : ∀ T ∈ 𝒯, Nonempty (T ≃ₜ Circle × Circle)) {T : Set M}
    (hT : T ∈ 𝒯) {i : ι} {y : N i} (hy : f i y ∈ T) : T ⊆ range (f i) := by
  obtain ⟨e⟩ := htori T hT
  have : PreconnectedSpace T := e.symm.surjective.denseRange.preconnectedSpace e.symm.continuous
  exact (isPreconnected_iff_preconnectedSpace.2 this).subset_isClopen
    ⟨hcl i, (hf i).isOpen_range⟩ ⟨f i y, hy, mem_range_self y⟩

include hf hcl in
/-- The union of the restricted family is the preimage of the union. -/
theorem sUnion_pieceFamily (htori : ∀ T ∈ 𝒯, Nonempty (T ≃ₜ Circle × Circle)) (i : ι) :
    ⋃₀ (pieceFamily (f := f) i 𝒯) = f i ⁻¹' ⋃₀ 𝒯 := by
  ext y
  refine ⟨fun ⟨S, hS, hy⟩ => ⟨f i '' S, hS, mem_image_of_mem _ hy⟩, fun ⟨T, hT, hy⟩ => ?_⟩
  refine ⟨f i ⁻¹' T, ?_, hy⟩
  show f i '' (f i ⁻¹' T) ∈ 𝒯
  rwa [image_preimage_eq_of_subset (subset_range_of_mem hf hcl htori hT hy)]

include hf hcl in
/-- The restriction of a geometric family to a piece is geometric. -/
theorem IsGeometricFamily.pieceFamily (h : IsGeometricFamily 𝒯) (i : ι) :
    IsGeometricFamily (pieceFamily (f := f) i 𝒯) := by
  obtain ⟨hfin, hdis, htori, hgeo⟩ := h
  refine ⟨hfin.preimage (image_injective.2 (hf i).injective).injOn, fun S hS S' hS' hne => ?_,
    fun S hS => ?_, fun y hy => ?_⟩
  · exact disjoint_image_iff (hf i).injective |>.1
      (hdis hS hS' fun h => hne (image_injective.2 (hf i).injective h))
  · obtain ⟨⟨e⟩, h2, hincomp⟩ := htori _ hS
    exact ⟨⟨((hf i).isEmbedding.homeomorphImage S).trans e⟩,
      h2.of_image_of_isOpenEmbedding (hf i) (hcl i),
      hincomp.of_image_of_isOpenEmbedding (hf i)⟩
  · rw [sUnion_pieceFamily hf hcl (fun T hT => (htori T hT).1) i] at hy ⊢
    exact (isGeometricAt_iff (hf i) (hcl i) hy).1 (hgeo _ hy)

include hf hrange hcl in
/-- A family of tori is geometric when its restrictions to the pieces are. -/
theorem isGeometricFamily_of_pieceFamily (hfin : 𝒯.Finite) (hdis : 𝒯.PairwiseDisjoint id)
    (htori : ∀ T ∈ 𝒯, Nonempty (T ≃ₜ Circle × Circle) ∧ IsTwoSided T ∧ IsIncompressible T)
    (h : ∀ i, IsGeometricFamily (pieceFamily (f := f) i 𝒯)) : IsGeometricFamily 𝒯 := by
  refine ⟨hfin, hdis, htori, fun x hx => ?_⟩
  obtain ⟨i, y, rfl⟩ := exists_eq_apply hrange x
  have hu := sUnion_pieceFamily hf hcl (fun T hT => (htori T hT).1) i
  have := (h i).2.2.2 y (by rw [hu]; exact hx)
  rw [hu] at this
  exact (isGeometricAt_iff (hf i) (hcl i) hx).2 this

include hf hrange hcl in
/-- Geometric families on the pieces make one on the whole. -/
theorem exists_of_pieces [Finite ι] (hM : TopManifold.IsTopologicalManifold 3 M)
    (h : ∀ i, ∃ 𝒮 : Set (Set (N i)),
      IsGeometricFamily 𝒮 ∧ (HasToralBoundary (N i) → HasFiniteVolumeOff (⋃₀ 𝒮))) :
    ∃ 𝒯 : Set (Set M),
      IsGeometricFamily 𝒯 ∧ (HasToralBoundary M → HasFiniteVolumeOff (⋃₀ 𝒯)) := by
  choose 𝒮 h𝒮 hvol using h
  let 𝒯 : Set (Set M) := ⋃ i, image (f i) '' 𝒮 i
  have hne : ∀ i, ∀ S ∈ 𝒮 i, S.Nonempty := fun i S hS =>
    IsIncompressible.nonempty ((h𝒮 i).2.2.1 S hS).2.2
  have hmeet : ∀ i j, ∀ a b, f i a = f j b → i = j := fun i j a b hab => by
    have hi : π (f i a) = i := (hrange i).subset (mem_range_self a)
    have hj : π (f j b) = j := (hrange j).subset (mem_range_self b)
    rw [← hi, ← hj, hab]
  have hpiece : ∀ i, pieceFamily (f := f) i 𝒯 = 𝒮 i := by
    intro i
    ext S
    refine ⟨fun hS => ?_, fun hS => mem_iUnion.2 ⟨i, S, hS, rfl⟩⟩
    obtain ⟨j, S', hS', he⟩ := mem_iUnion.1 hS
    obtain ⟨b, hb⟩ := hne j S' hS'
    obtain ⟨a, -, hab⟩ := he.subset (mem_image_of_mem (f j) hb)
    obtain rfl := hmeet i j a b hab
    exact image_injective.2 (hf i).injective he ▸ hS'
  have htori : ∀ T ∈ 𝒯, Nonempty (T ≃ₜ Circle × Circle) ∧ IsTwoSided T ∧ IsIncompressible T := by
    intro T hT
    obtain ⟨i, S, hS, rfl⟩ := mem_iUnion.1 hT
    obtain ⟨⟨e⟩, h2, hincomp⟩ := (h𝒮 i).2.2.1 S hS
    exact ⟨⟨((hf i).isEmbedding.homeomorphImage S).symm.trans e⟩,
      h2.image_of_isOpenEmbedding (hf i),
      hincomp.image_of_isOpenEmbedding (hf i) (hcl i) hM⟩
  have hfam : IsGeometricFamily 𝒯 := by
    refine isGeometricFamily_of_pieceFamily hf hrange hcl
      (finite_iUnion fun i => (h𝒮 i).1.image _) ?_ htori fun i => hpiece i ▸ h𝒮 i
    intro T hT T' hT' hne'
    obtain ⟨i, S, hS, rfl⟩ := mem_iUnion.1 hT
    obtain ⟨j, S', hS', rfl⟩ := mem_iUnion.1 hT'
    rw [Function.onFun, id, id, disjoint_left]
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    obtain rfl := hmeet i j a b hab.symm
    obtain rfl := (hf i).injective hab
    exact disjoint_left.1 ((h𝒮 i).2.1 hS hS' fun h => hne' (by rw [h])) ha hb
  refine ⟨𝒯, hfam, fun hb x hx hF => ?_⟩
  obtain ⟨i, y, rfl⟩ := exists_eq_apply hrange x
  refine exists_volume_lt_top_of_preimage (hf i) (hcl i) hx ?_ hF
  rw [← sUnion_pieceFamily hf hcl (fun T hT => (htori T hT).1) i, hpiece i]
  exact hvol i (hb.of_isOpenEmbedding (hf i) (hcl i))

include hf hrange hcl in
/-- The restriction of a minimal geometric family to a piece is minimal. -/
theorem minimal_pieceFamily (h : Minimal IsGeometricFamily 𝒯) (i : ι) :
    Minimal IsGeometricFamily (pieceFamily (f := f) i 𝒯) := by
  refine ⟨h.1.pieceFamily hf hcl i, fun 𝒮 h𝒮 hsub S hS => ?_⟩
  let 𝒯' : Set (Set M) := {T ∈ 𝒯 | T ⊆ range (f i) → f i ⁻¹' T ∈ 𝒮}
  have hsub' : 𝒯' ⊆ 𝒯 := fun T hT => hT.1
  have hfam : IsGeometricFamily 𝒯' := by
    refine isGeometricFamily_of_pieceFamily hf hrange hcl (h.1.1.subset hsub')
      (h.1.2.1.subset hsub') (fun T hT => h.1.2.2.1 T (hsub' hT)) fun j => ?_
    rcases eq_or_ne j i with rfl | hj
    · convert h𝒮
      ext R
      refine ⟨fun hR => ?_, fun hR => ⟨hsub hR, fun _ => ?_⟩⟩
      · simpa [(hf j).injective.preimage_image] using hR.2 (image_subset_range _ _)
      · rwa [(hf j).injective.preimage_image]
    · convert h.1.pieceFamily hf hcl j using 1
      ext R
      refine ⟨fun hR => hR.1, fun hR => ⟨hR, fun hRi => ?_⟩⟩
      obtain ⟨_, b, hb, rfl⟩ := IsIncompressible.nonempty (h.1.2.2.1 _ hR).2.2
      exact absurd (((hrange j).subset (mem_range_self b) : π (f j b) = j).symm.trans
        ((hrange i).subset (hRi (mem_image_of_mem _ hb)))) hj
  have := (h.2 hfam hsub' hS).2 (image_subset_range _ _)
  rwa [(hf i).injective.preimage_image] at this

include hf hrange hcl in
/-- Minimal geometric families are ambient isotopic when they are so on the pieces. -/
theorem ambientIsotopic_of_pieces
    (h : ∀ i, ∀ 𝒮 𝒮' : Set (Set (N i)), Minimal IsGeometricFamily 𝒮 →
      Minimal IsGeometricFamily 𝒮' → Knot.AmbientIsotopic (⋃₀ 𝒮) (⋃₀ 𝒮'))
    {𝒯' : Set (Set M)} (h₁ : Minimal IsGeometricFamily 𝒯)
    (h₂ : Minimal IsGeometricFamily 𝒯') : Knot.AmbientIsotopic (⋃₀ 𝒯) (⋃₀ 𝒯') := by
  refine Knot.ambientIsotopic_of_isOpenEmbedding hf π hrange fun i => ?_
  rw [← sUnion_pieceFamily hf hcl (fun T hT => (h₁.1.2.2.1 T hT).1) i,
    ← sUnion_pieceFamily hf hcl (fun T hT => (h₂.1.2.2.1 T hT).1) i]
  exact h i _ _ (minimal_pieceFamily hf hrange hcl h₁ i) (minimal_pieceFamily hf hrange hcl h₂ i)

end Glue

section Model

variable {M : Type u} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]

/-- A clopen connected subset of `M` has a model in `Type`. -/
theorem exists_model (hM : Manifold.IsOrientableB (𝓡∂ 3) M) (hirr : IsIrreducible M) {C : Set M}
    (hC : IsClopen C) (hCc : IsConnected C) :
    ∃ (N : Type) (_ : TopologicalSpace N) (_ : T2Space N) (_ : SecondCountableTopology N)
      (_ : ChartedSpace (EuclideanHalfSpace 3) N) (_ : IsManifold (𝓡∂ 3) ∞ N)
      (_ : CompactSpace N) (_ : ConnectedSpace N) (f : N → M),
      IsOpenEmbedding f ∧ range f = C ∧
        Manifold.IsOrientableB (𝓡∂ 3) N ∧ IsIrreducible N := by
  let U : TopologicalSpace.Opens M := ⟨C, hC.isOpen⟩
  have hUcompact : CompactSpace U := isCompact_iff_compactSpace.1 hC.isClosed.isCompact
  have hUsmall : Small.{0} U :=
    Manifold.small_of_compactSpace_chartedSpace (EuclideanHalfSpace 3) U
  have hUconn : ConnectedSpace U := isConnected_iff_connectedSpace.1 hCc
  let e : Shrink.{0} U ≃ₜ U := (Shrink.homeomorph U).symm
  let hch : ChartedSpace (EuclideanHalfSpace 3) (Shrink.{0} U) := e.chartedSpacePullback
  have hman : IsManifold (𝓡∂ 3) ∞ (Shrink.{0} U) := e.isManifold_pullback (𝓡∂ 3) ∞
  have hone : IsManifold (𝓡∂ 3) 1 (Shrink.{0} U) := .of_le (n := ∞) (by simp)
  have honeM : IsManifold (𝓡∂ 3) 1 M := .of_le (n := ∞) (by simp)
  have honeU : IsManifold (𝓡∂ 3) 1 U := .of_le (n := ∞) (by simp)
  let d : Shrink.{0} U ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ U := e.diffeomorphPullback (𝓡∂ 3) ∞
  obtain ⟨o⟩ := hM
  have hU : Manifold.IsOrientableB (𝓡∂ 3) U := ⟨o.restrictOpens U⟩
  have hf : IsOpenEmbedding (Subtype.val ∘ e : Shrink.{0} U → M) :=
    hC.isOpen.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding
  have hr : range (Subtype.val ∘ e : Shrink.{0} U → M) = C := by
    rw [e.surjective.range_comp]
    exact Subtype.range_coe
  exact ⟨Shrink.{0} U, inferInstance, e.symm.t2Space, e.secondCountableTopology, hch, hman,
    e.symm.compactSpace, e.symm.surjective.connectedSpace e.symm.continuous, _, hf, hr,
    hU.of_diffeomorph (n := ∞) (by simp) d.symm,
    hirr.of_isOpenEmbedding_of_isClosed_range hf (hr ▸ hC.isClosed)⟩

end Model

/-- **Reduction.**  The existence of geometric families and the ambient isotopy of the minimal
ones on connected manifolds in `Type` give both on all manifolds. -/
theorem exists_and_ambientIsotopic_of_connected
    (hex : ∀ (N : Type) [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
      [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N] [CompactSpace N]
      [ConnectedSpace N], Manifold.IsOrientableB (𝓡∂ 3) N → IsIrreducible N →
      ∃ 𝒯 : Set (Set N),
        IsGeometricFamily 𝒯 ∧ (HasToralBoundary N → HasFiniteVolumeOff (⋃₀ 𝒯)))
    (huniq : ∀ (N : Type) [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
      [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N] [CompactSpace N]
      [ConnectedSpace N], Manifold.IsOrientableB (𝓡∂ 3) N → IsIrreducible N →
      ∀ 𝒯 𝒯' : Set (Set N), Minimal IsGeometricFamily 𝒯 → Minimal IsGeometricFamily 𝒯' →
        Knot.AmbientIsotopic (⋃₀ 𝒯) (⋃₀ 𝒯'))
    (M : Type u) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
    (hM : Manifold.IsOrientableB (𝓡∂ 3) M) (hirr : IsIrreducible M) :
    (∃ 𝒯 : Set (Set M),
        IsGeometricFamily 𝒯 ∧ (HasToralBoundary M → HasFiniteVolumeOff (⋃₀ 𝒯))) ∧
      ∀ 𝒯 𝒯' : Set (Set M), Minimal IsGeometricFamily 𝒯 → Minimal IsGeometricFamily 𝒯' →
        Knot.AmbientIsotopic (⋃₀ 𝒯) (⋃₀ 𝒯') := by
  have hlc : LocallyConnectedSpace M :=
    ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 3) M
  have hdisc : DiscreteTopology (ConnectedComponents M) :=
    discreteTopology_iff_isOpen_singleton.2 fun i => by
      obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe i
      rw [← ConnectedComponents.isQuotientMap_coe.isOpen_preimage,
        connectedComponents_preimage_singleton]
      exact isOpen_connectedComponent
  have hfinite : Finite (ConnectedComponents M) := finite_of_compact_of_discrete
  have hcomp : ∀ i : ConnectedComponents M,
      IsClopen ((↑) ⁻¹' {i} : Set M) ∧ IsConnected ((↑) ⁻¹' {i} : Set M) := by
    intro i
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe i
    rw [connectedComponents_preimage_singleton]
    exact ⟨⟨isClosed_connectedComponent, isOpen_connectedComponent⟩, isConnected_connectedComponent⟩
  choose N hTop hT2 hSC hCh hMan hCpt hConn f hf hrange horient hirrN using
    fun i => exists_model hM hirr (hcomp i).1 (hcomp i).2
  have hcl : ∀ i, IsClosed (range (f i)) := fun i => hrange i ▸ (hcomp i).1.isClosed
  exact ⟨exists_of_pieces hf hrange hcl TopManifold.IsTopologicalManifold.of_chartedSpace
      fun i => hex (N i) (horient i) (hirrN i),
    fun 𝒯 𝒯' h₁ h₂ => ambientIsotopic_of_pieces hf hrange hcl
      (fun i => huniq (N i) (horient i) (hirrN i)) h₁ h₂⟩

end Manifold3.GeometricDecompositionReduction

end
