/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Links.Proofs.Manifold3.EmbeddedSeifertSurface

/-!
# Boundary links and their surfaces

The components of a boundary link bound disjoint surfaces.  It does not matter whether these are
connected: the component of a compact oriented surface that contains its boundary circle is a
Seifert surface.

## Main results

* `Knot.Link.isBoundaryLink_iff_exists_surfaces`: the surfaces may be disconnected.
-/

open Set Topology TopologicalSpace Published.Links.SeifertSurface
open scoped Manifold ContDiff

namespace Knot.Link

/-- **The surfaces of a boundary link may be disconnected.**  A link is a boundary link exactly when
its components are the boundaries of compact oriented surfaces that are smoothly embedded and
pairwise disjoint. -/
theorem isBoundaryLink_iff_exists_surfaces {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {n : ℕ}
    (L : Link (𝓡 3) M n) : L.IsBoundaryLink ↔ ∃ S : Fin n → Set M,
      (Pairwise fun i j => Disjoint (S i) (S j)) ∧
        ∀ i, ∃ (F : Type) (_ : TopologicalSpace F) (_ : ChartedSpace (EuclideanHalfSpace 2) F)
          (_ : IsManifold (𝓡∂ 2) ∞ F) (_ : T2Space F) (_ : CompactSpace F)
          (_ : Manifold.Orientation (𝓡∂ 2) F) (f : F → M),
          IsEmbedding f ∧ ContMDiff (𝓡∂ 2) (𝓡 3) ∞ f ∧
            (∀ x, Function.Injective (mfderiv (𝓡∂ 2) (𝓡 3) f x)) ∧
            range f = S i ∧ f '' (𝓡∂ 2).boundary F = range (L i) := by
  constructor
  · rintro ⟨S, hS, hd⟩
    refine ⟨S, hd, fun i => ?_⟩
    obtain ⟨⟨g, hg⟩, hS, hC⟩ := hS i
    obtain ⟨_, _, hval, hinj, hbd⟩ := exists_smoothStructure hS hC
    have := hg.compactSpace
    have := hg.t2Space
    have := hg.connectedSpace
    obtain ⟨o⟩ : Nonempty (Manifold.Orientation (𝓡∂ 2) (S i)) := hg.isOrientable
    refine ⟨S i, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, o,
      Subtype.val, IsEmbedding.subtypeVal, hval, hinj, Subtype.range_coe, ?_⟩
    rw [← carrier_component]
    exact Subset.antisymm (fun _ ⟨x, hx, hxy⟩ => hxy ▸ (hbd x).1 hx)
      fun y hy => ⟨⟨y, (hC y hy).mem hy⟩, (hbd _).2 hy, rfl⟩
  · rintro ⟨S, hd, hS⟩
    have key : ∀ i, ∃ S' ⊆ S i, IsSeifertSurface (L.component i) S' := fun i => by
      obtain ⟨F, _, _, _, _, _, o, f, hf, hfs, hinj, hr, hb⟩ := hS i
      have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) F
      obtain ⟨x, hx, -⟩ := hb.ge (mem_range_self 0)
      let U : Opens F := ⟨connectedComponent x, isOpen_connectedComponent⟩
      have : CompactSpace U := isCompact_iff_compactSpace.1 isClosed_connectedComponent.isCompact
      have : ConnectedSpace U := isConnected_iff_connectedSpace.1 isConnected_connectedComponent
      have hU : (𝓡∂ 2).boundary F ⊆ U := by
        refine IsPreconnected.subset_connectedComponent ?_ hx
        rw [← hf.isInducing.isPreconnected_image, hb]
        exact (isConnected_range (L.contMDiff i).continuous).isPreconnected
      refine ⟨range (f ∘ Subtype.val), (range_comp_subset_range _ _).trans hr.subset,
        isSeifertSurface_range (o.restrictOpens U) (hf.comp .subtypeVal)
          (hfs.comp contMDiff_subtype_val) (fun y => ?_) ?_⟩
      · rw [mfderiv_comp y (hfs.mdifferentiableAt (by simp))
          (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp)),
          Manifold.mfderiv_opens_subtype_val]
        exact hinj y
      · rw [carrier_component, ← hb, image_comp]
        refine congrArg (f '' ·) (Subset.antisymm ?_ fun y hy => ⟨⟨y, hU hy⟩, hy, rfl⟩)
        rintro _ ⟨y, hy, rfl⟩
        exact hy
    choose S' hS' h using key
    exact ⟨S', h, fun i j hij => (hd hij).mono (hS' i) (hS' j)⟩

end Knot.Link
