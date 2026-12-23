/-
The disjoint union of two marked surfaces with boundary edges.
-/
import Canon.Skein.BoundaryEdgeSurface
import Canon.Lemmas.Manifold.Orientation.Sum

/-!
# The disjoint union of two marked surfaces with boundary edges

For two compact oriented surfaces `S`, `S'` the disjoint union `S ⊕ S'`, oriented by
`Manifold.Orientation.sum`, is a compact oriented surface, and the boundary edges of `S` and of
`S'`, carried into the union by the two inclusions, are boundary edges of the union.

## Main statements

* `Skein.IsOrientedHalfDisc.inl`, `Skein.IsOrientedHalfDisc.inr`: an orientation-preserving
  chart at the boundary of a summand is one of the disjoint union.
* `Skein.connectedComponent_sum_inl`, `Skein.connectedComponent_sum_inr`: the connected
  components of a disjoint union are the images of the connected components of the summands.
* `Skein.BoundaryEdgeSurface.exists_sum`: the disjoint union of two marked surfaces with
  boundary edges is a marked surface with boundary edges.
-/

open Set
open scoped Manifold ContDiff

namespace Skein

variable {S S' : Type*} [TopologicalSpace S] [TopologicalSpace S']
  [ChartedSpace (EuclideanHalfSpace 2) S] [ChartedSpace (EuclideanHalfSpace 2) S']
  [IsManifold (𝓡∂ 2) ∞ S] [IsManifold (𝓡∂ 2) ∞ S']

/-- An orientation-preserving chart at the boundary of the left summand of a disjoint union of
oriented surfaces, followed by the inclusion, is an orientation-preserving chart at the boundary
of the union. -/
theorem IsOrientedHalfDisc.inl {o : Manifold.Orientation (𝓡∂ 2) S}
    (o' : Manifold.Orientation (𝓡∂ 2) S') {ψ : EuclideanHalfSpace 2 → S}
    (h : IsOrientedHalfDisc o ψ) : IsOrientedHalfDisc (o.sum o') (Sum.inl ∘ ψ) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨ContMDiff.inl.comp h1,
    (Manifold.Orientation.preserves_inl_comp_iff o o' _ ψ).2 h2,
    fun x hx y hy e => h3 hx hy (Sum.inl_injective e), fun x => ?_⟩
  rw [← h4 x, ModelWithCorners.boundary_disjointUnion]
  simp

/-- An orientation-preserving chart at the boundary of the right summand of a disjoint union of
oriented surfaces, followed by the inclusion, is an orientation-preserving chart at the boundary
of the union. -/
theorem IsOrientedHalfDisc.inr (o : Manifold.Orientation (𝓡∂ 2) S)
    {o' : Manifold.Orientation (𝓡∂ 2) S'} {ψ : EuclideanHalfSpace 2 → S'}
    (h : IsOrientedHalfDisc o' ψ) : IsOrientedHalfDisc (o.sum o') (Sum.inr ∘ ψ) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨ContMDiff.inr.comp h1,
    (Manifold.Orientation.preserves_inr_comp_iff o o' _ ψ).2 h2,
    fun x hx y hy e => h3 hx hy (Sum.inr_injective e), fun x => ?_⟩
  rw [← h4 x, ModelWithCorners.boundary_disjointUnion]
  simp

/-- The connected component of a point of the left summand of a disjoint union is the image of
its connected component in the summand. -/
theorem connectedComponent_sum_inl {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (x : X) : connectedComponent (Sum.inl x : X ⊕ Y) = Sum.inl '' connectedComponent x := by
  refine Subset.antisymm ?_ ((isConnected_connectedComponent.image _
    continuous_inl.continuousOn).isPreconnected.subset_connectedComponent
      (mem_image_of_mem _ mem_connectedComponent))
  rcases Sum.isConnected_iff.1 (isConnected_connectedComponent (x := (Sum.inl x : X ⊕ Y)))
    with ⟨t, ht, e⟩ | ⟨t, ht, e⟩
  · rw [e]
    have hx : Sum.inl x ∈ (Sum.inl '' t : Set (X ⊕ Y)) := e ▸ mem_connectedComponent
    obtain ⟨x', hx', e'⟩ := hx
    exact image_mono (ht.isPreconnected.subset_connectedComponent (Sum.inl_injective e' ▸ hx'))
  · have hx : Sum.inl x ∈ (Sum.inr '' t : Set (X ⊕ Y)) := e ▸ mem_connectedComponent
    obtain ⟨_, _, e'⟩ := hx
    exact absurd e' Sum.inr_ne_inl

/-- The connected component of a point of the right summand of a disjoint union is the image of
its connected component in the summand. -/
theorem connectedComponent_sum_inr {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (y : Y) : connectedComponent (Sum.inr y : X ⊕ Y) = Sum.inr '' connectedComponent y := by
  refine Subset.antisymm ?_ ((isConnected_connectedComponent.image _
    continuous_inr.continuousOn).isPreconnected.subset_connectedComponent
      (mem_image_of_mem _ mem_connectedComponent))
  rcases Sum.isConnected_iff.1 (isConnected_connectedComponent (x := (Sum.inr y : X ⊕ Y)))
    with ⟨t, ht, e⟩ | ⟨t, ht, e⟩
  · have hy : Sum.inr y ∈ (Sum.inl '' t : Set (X ⊕ Y)) := e ▸ mem_connectedComponent
    obtain ⟨_, _, e'⟩ := hy
    exact absurd e' Sum.inl_ne_inr
  · rw [e]
    have hy : Sum.inr y ∈ (Sum.inr '' t : Set (X ⊕ Y)) := e ▸ mem_connectedComponent
    obtain ⟨y', hy', e'⟩ := hy
    exact image_mono (ht.isPreconnected.subset_connectedComponent (Sum.inr_injective e' ▸ hy'))

variable [T2Space S] [CompactSpace S] [T2Space S'] [CompactSpace S']

/-- **The disjoint union of two marked surfaces.**  The disjoint union of two marked surfaces
with boundary edges, with the orientation that restricts to the given ones, is a marked surface
whose boundary edges are the images of the boundary edges of the two surfaces. -/
theorem BoundaryEdgeSurface.exists_sum {A : Set (Set S)} {A' : Set (Set S')}
    (M : BoundaryEdgeSurface S A) (M' : BoundaryEdgeSurface S' A') :
    ∃ N : BoundaryEdgeSurface (S ⊕ S') (image Sum.inl '' A ∪ image Sum.inr '' A'),
      N.orientation = M.orientation.sum M'.orientation := by
  have key : ∀ b : ↥(image Sum.inl '' A ∪ image Sum.inr '' A'),
      ∃ p : unitInterval → S ⊕ S', range p = b.1 ∧ ∃ ψ : EuclideanHalfSpace 2 → S ⊕ S',
        IsOrientedHalfDisc (M.orientation.sum M'.orientation) ψ ∧
          ∀ t : unitInterval, p t = ψ ⟨!₂[0, -(t : ℝ)], by simp⟩ := by
    rintro ⟨b, ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩⟩
    · obtain ⟨ψ, hψ, hp⟩ := M.isOrientedEmbedding_param ⟨a, ha⟩
      refine ⟨Sum.inl ∘ M.param ⟨a, ha⟩, ?_, Sum.inl ∘ ψ, hψ.inl _,
        fun t => congrArg Sum.inl (hp t)⟩
      rw [range_comp, M.range_param]
    · obtain ⟨ψ, hψ, hp⟩ := M'.isOrientedEmbedding_param ⟨a, ha⟩
      refine ⟨Sum.inr ∘ M'.param ⟨a, ha⟩, ?_, Sum.inr ∘ ψ, hψ.inr _,
        fun t => congrArg Sum.inr (hp t)⟩
      rw [range_comp, M'.range_param]
  choose p hp1 hp2 using key
  refine ⟨⟨M.orientation.sum M'.orientation, (M.finite.image _).union (M'.finite.image _), p,
    hp1, hp2, ?_⟩, rfl⟩
  rintro _ (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩) _ (⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩) hne
  · exact (disjoint_image_iff Sum.inl_injective).2
      (M.pairwiseDisjoint ha hb fun h => hne (by rw [h]))
  · exact disjoint_left.2 fun x ⟨_, _, hx⟩ ⟨_, _, hy⟩ => Sum.inl_ne_inr (hx.trans hy.symm)
  · exact disjoint_left.2 fun x ⟨_, _, hx⟩ ⟨_, _, hy⟩ => Sum.inr_ne_inl (hx.trans hy.symm)
  · exact (disjoint_image_iff Sum.inr_injective).2
      (M'.pairwiseDisjoint ha hb fun h => hne (by rw [h]))

end Skein
