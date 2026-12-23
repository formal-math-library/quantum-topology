import Canon.Manifold3.TorusDecomposition.Proofs.CommonCollar
import Canon.Manifold3.TorusDecomposition.Proofs.LeastPosition.Setting
import Canon.Manifold3.TorusDecomposition.Proofs.LeastPosition.Tori
import Canon.Other.Proofs.Lemmas.Manifold.Torus.TimesInterval

/-!
# The tori of a decomposition in the interior

Along an open embedding onto the interior the union of the tori of a decomposition pulls back to
a two-sided surface without boundary whose path components are the tori.

* `NormalSurfaces.TorusUniqueness.manifoldInterior_preimage_tori`: a surface without boundary.
* `NormalSurfaces.TorusUniqueness.isTwoSided_preimage_tori`: it is two-sided.
* `NormalSurfaces.TorusUniqueness.nonempty_homeomorph_pathComponentIn_tori`: its path components
  are tori.
-/

noncomputable section

open Set Topology Function
open scoped Manifold ContDiff
open Manifold3 (IsTorusDecomposition)

namespace NormalSurfaces.TorusUniqueness

/-- The preimage of a part of the range of an embedding is that part. -/
def preimageHomeomorph {N M : Type*} [TopologicalSpace N] [TopologicalSpace M] {ι : N → M}
    (hι : IsEmbedding ι) {A : Set M} (hA : A ⊆ range ι) : ↥(ι ⁻¹' A) ≃ₜ A :=
  (hι.homeomorphImage _).trans (Homeomorph.setCongr (image_preimage_eq_of_subset hA))

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  {𝒯 : Set (Set M)} {N : Type*} [TopologicalSpace N] {ι : N → M}

/-- A set homeomorphic to the torus is a surface without boundary. -/
theorem manifoldInterior_eq_univ_of_torus {Y : Type*} [TopologicalSpace Y]
    (e : Circle × Circle ≃ₜ Y) : Canon.manifoldInterior 2 Y = univ := by
  rw [← Canon.image_manifoldInterior e, show Canon.manifoldInterior 2 (Circle × Circle) = univ from
    Canon.manifoldInterior_torus, image_univ_of_surjective e.surjective]

variable (hι : IsOpenEmbedding ι) (hr : range ι = Canon.manifoldInterior 3 M)

include hr in
omit [TopologicalSpace N] in
/-- The tori lie in the range. -/
theorem sUnion_tori_subset_range (h : IsTorusDecomposition (𝓡∂ 3) 𝒯) : ⋃₀ 𝒯 ⊆ range ι :=
  hr ▸ fun _ hx => mem_manifoldInterior ((isCompact_sUnion_tori h).2 hx)

include hι hr

/-- The preimage of the tori is compact. -/
theorem isCompact_preimage_tori (h : IsTorusDecomposition (𝓡∂ 3) 𝒯) :
    IsCompact (ι ⁻¹' ⋃₀ 𝒯) := by
  have := isCompact_iff_compactSpace.1 (isCompact_sUnion_tori h).1
  exact isCompact_iff_compactSpace.2
    (preimageHomeomorph hι.isEmbedding (sUnion_tori_subset_range hr h)).symm.compactSpace

/-- The preimage of the tori is two-sided. -/
theorem isTwoSided_preimage_tori (h : IsTorusDecomposition (𝓡∂ 3) 𝒯) :
    Canon.IsTwoSided (ι ⁻¹' ⋃₀ 𝒯) := by
  have hsub := sUnion_tori_subset_range hr h
  obtain ⟨c, hc, hc0, -⟩ := TorusFamily.exists_collar h
  obtain ⟨c', hc', hc'0, hc'r⟩ := exists_collar_range_subset (isCompact_sUnion_tori h).1 hc hc0
    hι.isOpen_range hsub
  let e := preimageHomeomorph hι.isEmbedding hsub
  let k : N ≃ₜ range ι := hι.isEmbedding.toHomeomorph
  have hval : ∀ y, ι (k.symm y) = y := fun y => congrArg Subtype.val (k.apply_symm_apply y)
  refine ⟨fun q => k.symm ⟨c' (e q.1, q.2), hc'r ⟨_, rfl⟩⟩, k.symm.isOpenEmbedding.comp
    (IsOpenEmbedding.of_comp _ hι.isOpen_range.isOpenEmbedding_subtypeVal (hc'.comp
      (e.isOpenEmbedding.prodMap isOpen_Ioo.isOpenEmbedding_subtypeVal))),
    fun x => hι.injective ((hval _).trans (hc'0 _))⟩

/-- The path components of the preimage of the tori are tori. -/
theorem nonempty_homeomorph_pathComponentIn_tori (h : IsTorusDecomposition (𝓡∂ 3) 𝒯) :
    ∀ s ∈ ι ⁻¹' ⋃₀ 𝒯, Nonempty (pathComponentIn (ι ⁻¹' ⋃₀ 𝒯) s ≃ₜ Circle × Circle) := by
  intro s hs
  obtain ⟨T, hT, hsT⟩ := hs
  obtain ⟨e⟩ := TorusFamily.nonempty_homeomorph (TorusFamily.isIncompressibleTorus_of_mem h hT)
  have hTr : T ⊆ range ι := (subset_sUnion_of_mem hT).trans (sUnion_tori_subset_range hr h)
  let e' : Circle × Circle ≃ₜ ↥(ι ⁻¹' T) := e.trans (preimageHomeomorph hι.isEmbedding hTr).symm
  have := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  have : PathConnectedSpace Circle := Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous
  have hTp : IsPathConnected (ι ⁻¹' T) := isPathConnected_iff_pathConnectedSpace.2
    (e'.surjective.pathConnectedSpace e'.continuous)
  have heq : pathComponentIn (ι ⁻¹' ⋃₀ 𝒯) s = ι ⁻¹' T := by
    refine Subset.antisymm (fun y hy => ?_)
      (hTp.subset_pathComponentIn hsT (preimage_mono (subset_sUnion_of_mem hT)))
    obtain ⟨γ, hγ⟩ := hy
    show ι y ∈ T
    rw [← TorusFamily.connectedComponentIn_sUnion_tori h hT hsT]
    exact (isPreconnected_range (hι.continuous.comp γ.continuous)).subset_connectedComponentIn
      ⟨0, by simp⟩ (range_subset_iff.2 hγ) ⟨1, by simp⟩
  exact ⟨(Homeomorph.setCongr heq).trans e'.symm⟩

/-- The preimage of the tori is a surface without boundary. -/
theorem manifoldInterior_preimage_tori (h : IsTorusDecomposition (𝓡∂ 3) 𝒯) :
    Canon.manifoldInterior 2 ↥(ι ⁻¹' ⋃₀ 𝒯) = univ := by
  refine eq_univ_of_forall fun x => ?_
  obtain ⟨T, hT, hxT⟩ := x.2
  obtain ⟨e⟩ := TorusFamily.nonempty_homeomorph (TorusFamily.isIncompressibleTorus_of_mem h hT)
  have hTr : T ⊆ range ι := (subset_sUnion_of_mem hT).trans (sUnion_tori_subset_range hr h)
  let e' : Circle × Circle ≃ₜ ↥(ι ⁻¹' T) := e.trans (preimageHomeomorph hι.isEmbedding hTr).symm
  have ho : IsOpen (Subtype.val ⁻¹' (ι ⁻¹' T) : Set ↥(ι ⁻¹' ⋃₀ 𝒯)) := by
    have hrest : IsClosed (⋃₀ (𝒯 \ {T})) :=
      ((TorusFamily.finite h).sdiff.isCompact_sUnion fun S hS => TorusFamily.isCompact
        (TorusFamily.isIncompressibleTorus_of_mem h hS.1)).isClosed
    convert ((hrest.preimage hι.continuous).preimage
      (continuous_subtype_val (p := (· ∈ ι ⁻¹' ⋃₀ 𝒯)))).isOpen_compl using 1
    ext y
    refine ⟨fun hy ⟨R, hR, hyR⟩ => disjoint_left.1
      (TorusFamily.pairwiseDisjoint h hT hR.1 fun e => hR.2 e.symm) hy hyR, fun hy => ?_⟩
    obtain ⟨R, hR, hyR⟩ := y.2
    by_cases e : R = T
    · exact show ι y ∈ T from e ▸ hyR
    · exact absurd ⟨R, ⟨hR, e⟩, hyR⟩ hy
  let j : ↥(ι ⁻¹' T) → ↥(ι ⁻¹' ⋃₀ 𝒯) := inclusion (preimage_mono (subset_sUnion_of_mem hT))
  have hj : IsOpenEmbedding j := ⟨IsEmbedding.inclusion _, by rwa [range_inclusion]⟩
  have : Nonempty ↥(ι ⁻¹' T) := ⟨⟨x, hxT⟩⟩
  exact (Canon.OpenPartialHomeomorph.mem_manifoldInterior_iff (hj.toOpenPartialHomeomorph j)
    (x := ⟨x, hxT⟩) (mem_univ _)).1 (manifoldInterior_eq_univ_of_torus e' ▸ mem_univ _)

/-- The preimage of the tori has plane charts. -/
theorem hasPlaneCharts_preimage_tori (h : IsTorusDecomposition (𝓡∂ 3) 𝒯) :
    Canon.HasPlaneCharts ↥(ι ⁻¹' ⋃₀ 𝒯 ∩ univ) := by
  refine Canon.hasPlaneCharts_of_manifoldInterior_eq_univ ?_
  rw [inter_univ]
  exact manifoldInterior_preimage_tori hι hr h

end NormalSurfaces.TorusUniqueness
