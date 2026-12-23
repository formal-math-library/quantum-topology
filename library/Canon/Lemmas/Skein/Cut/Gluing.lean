/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Cut.GluingMaps
import Canon.Lemmas.Skein.Cut.Pieces
import Canon.Lemmas.Skein.SummandTransverse
import Canon.Lemmas.Skein.TangleDisjointSum
import Canon.Lemmas.Surface.IdealRealization.Hausdorff
import Canon.Skein.TangleGluing

/-!
# Cutting a tangle along the glued edge of a gluing of triangulated surfaces

A stated tangle of a triangulated surface that is vertically transverse to the edge along which
the surface was glued is cut there into a stated tangle of the surface before the gluing
(`Skein.StatedTangle.IsSelfGluing`), or into stated tangles of the two surfaces that were glued
(`Skein.StatedTangle.IsGluing`); if the tangle is vertically transverse to all the interior
edges at once, so are all the stated tangles into which it is cut.  The gluing maps are asked to
be smooth with injective differentials.

## Main statements

* `Surface.IdealTriangulation.SelfGluing.exists_isSelfGluing`: a tangle that is vertically
  transverse to the glued edge can be cut along it.
* `Surface.IdealTriangulation.SelfGluing.isJointlyVerticallyTransverse_of_isSelfGluing`: the cut
  tangle is transverse to the preimages of the further curves to which the tangle is transverse.
* `Surface.IdealTriangulation.SelfGluing.isJointlyVerticallyTransverse_interiorEdges`: a tangle
  transverse to all the interior edges is cut into a tangle transverse to all the interior
  edges.
* `Surface.IdealTriangulation.Gluing.exists_isGluing`,
  `Surface.IdealTriangulation.Gluing.isJointlyVerticallyTransverse_interiorEdges`: the same for
  a gluing of two triangulated surfaces.
-/

open scoped Manifold ContDiff Topology
open Set

universe u v w

namespace Surface

namespace IdealTriangulation

/-- An interior edge of a triangulated surface does not meet the boundary. -/
theorem disjoint_edgeSet_boundary {S : Type u} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] {F : Type v} {E : Type w}
    {T : IdealTriangulation S F E} {e : E} (he : ¬ T.IsBoundaryEdge e) :
    Disjoint (T.edgeSet e) ((𝓡∂ 2).boundary S) := by
  rw [Set.disjoint_left]
  intro s hs hb
  obtain ⟨e', he', hs'⟩ := mem_boundary_iff.1 hb
  have hne : e ≠ e' := fun h => he (h ▸ he')
  exact Set.disjoint_left.1 (T.edgeSet_disjoint hne) hs hs'

namespace SelfGluing

variable {S₁ S : Type u} [TopologicalSpace S₁] [TopologicalSpace S] {F₁ F : Type v}
  {E₁ E : Type w} {T₁ : IdealTriangulation S₁ F₁ E₁} {T : IdealTriangulation S F E}
  (G : SelfGluing T₁ T)

include G

/-- The points that a self-gluing sends to an edge other than the glued one are the points of
the corresponding edge. -/
theorem preimage_edgeSet {e : E₁} (h₁ : e ≠ G.edge₁) (h₂ : e ≠ G.edge₂) :
    G.map ⁻¹' T.edgeSet (G.edgeMap e) = T₁.edgeSet e := by
  ext x
  rw [mem_preimage, ← G.image_edgeSet]
  constructor
  · rintro ⟨y, hy, hyx⟩
    rcases G.eq_or_mem_of_map_eq hyx with rfl | ⟨hy₁, -⟩ | ⟨hy₂, -⟩
    · exact hy
    · exact absurd hy₁ (Set.disjoint_left.1 (T₁.edgeSet_disjoint h₁) hy)
    · exact absurd hy₂ (Set.disjoint_left.1 (T₁.edgeSet_disjoint h₂) hy)
  · exact fun hx => mem_image_of_mem _ hx

variable [ChartedSpace (EuclideanHalfSpace 2) S₁] [IsManifold (𝓡∂ 2) ∞ S₁]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]

/-- **A transverse tangle can be cut along the glued edge.**  For a self-gluing of triangulated
surfaces whose map is smooth with injective differentials, a stated tangle of the glued surface
that is vertically transverse to the glued edge is cut along this edge into a stated tangle of
the surface before the gluing. -/
theorem exists_isSelfGluing (hsm : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ G.map)
    (hd : ∀ x, Function.Injective (mfderiv (𝓡∂ 2) (𝓡∂ 2) G.map x))
    {K : Skein.StatedSurfaceTangle (𝓡∂ 2) S}
    (hK : K.IsVerticallyTransverse (T.edgeSet (G.edgeMap G.edge₁))) :
    ∃ K₁ : Skein.StatedSurfaceTangle (𝓡∂ 2) S₁, Skein.StatedTangle.IsSelfGluing G.map K K₁ := by
  have := T₁.t2Space
  obtain ⟨K₁, h1, h2, h3⟩ := (G.isCutMap hsm hd).exists_lift hK
  exact ⟨K₁, G.boundarySelfGluing, h1, h2, h3⟩

/-- **The cut tangle is transverse to the other curves.**  For a self-gluing of triangulated
surfaces whose map is smooth with injective differentials, let the stated tangle `K` of the
glued surface be vertically transverse to the curves `c k` at once, the glued edge being one of
them.  Every stated tangle into which `K` is cut along the glued edge is vertically transverse,
at once, to the preimages of the curves `c k` that meet neither the glued edge nor the
boundary. -/
theorem isJointlyVerticallyTransverse_of_isSelfGluing (hsm : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ G.map)
    (hd : ∀ x, Function.Injective (mfderiv (𝓡∂ 2) (𝓡∂ 2) G.map x)) {ι : Type*}
    {c : ι → Set S} {k₀ : ι} (hk₀ : c k₀ = T.edgeSet (G.edgeMap G.edge₁))
    {K : Skein.StatedSurfaceTangle (𝓡∂ 2) S} (hK : K.IsJointlyVerticallyTransverse c)
    {K₁ : Skein.StatedSurfaceTangle (𝓡∂ 2) S₁}
    (h : Skein.StatedTangle.IsSelfGluing G.map K K₁) :
    K₁.IsJointlyVerticallyTransverse
      (fun k : {k : ι // Disjoint (c k) (T.edgeSet (G.edgeMap G.edge₁)) ∧
        Disjoint (c k) ((𝓡∂ 2).boundary S)} => G.map ⁻¹' c k.1) := by
  have := T₁.t2Space
  exact (G.isCutMap hsm hd).isJointlyVerticallyTransverse_of_eq_preimage hk₀ hK h.2.1

/-- **The cut tangle is transverse to the interior edges.**  For a self-gluing of triangulated
surfaces whose map is smooth with injective differentials, every stated tangle into which a
stated tangle that is vertically transverse to all the interior edges of the glued surface at
once is cut along the glued edge is vertically transverse to all the interior edges of the
surface before the gluing at once. -/
theorem isJointlyVerticallyTransverse_interiorEdges (hsm : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ G.map)
    (hd : ∀ x, Function.Injective (mfderiv (𝓡∂ 2) (𝓡∂ 2) G.map x))
    {K : Skein.StatedSurfaceTangle (𝓡∂ 2) S}
    (hK : K.IsJointlyVerticallyTransverse
      fun e : {e : E // ¬ T.IsBoundaryEdge e} => T.edgeSet e.1)
    {K₁ : Skein.StatedSurfaceTangle (𝓡∂ 2) S₁}
    (h : Skein.StatedTangle.IsSelfGluing G.map K K₁) :
    K₁.IsJointlyVerticallyTransverse
      fun e : {e : E₁ // ¬ T₁.IsBoundaryEdge e} => T₁.edgeSet e.1 := by
  refine (G.isJointlyVerticallyTransverse_of_isSelfGluing hsm hd
    (k₀ := ⟨G.edgeMap G.edge₁, G.not_isBoundaryEdge_glued⟩) rfl hK h).of_range_subset ?_
  rintro _ ⟨⟨e, he⟩, rfl⟩
  have h₁ : e ≠ G.edge₁ := fun h' => he (h' ▸ G.isBoundaryEdge₁)
  have h₂ : e ≠ G.edge₂ := fun h' => he (h' ▸ G.isBoundaryEdge₂)
  have hint : ¬ T.IsBoundaryEdge (G.edgeMap e) := fun hb =>
    he ((G.isBoundaryEdge_edgeMap_iff e).1 hb).1
  have hne : G.edgeMap e ≠ G.edgeMap G.edge₁ := by
    intro heq
    rcases (G.edgeMap_eq_iff _ _).1 heq with h' | ⟨h', -⟩ | ⟨h', -⟩
    · exact h₁ h'
    · exact h₁ h'
    · exact h₂ h'
  exact ⟨⟨⟨G.edgeMap e, hint⟩, T.edgeSet_disjoint hne, disjoint_edgeSet_boundary hint⟩,
    G.preimage_edgeSet h₁ h₂⟩

end SelfGluing

/-- The part over the first summand of a union of a set over the first summand and a set over
the second summand of a disjoint union is the first set. -/
theorem _root_.Skein.preimage_prodMap_inl_union {α β : Type*} (A₁ : Set (α × ℝ))
    (A₂ : Set (β × ℝ)) :
    Prod.map Sum.inl (id : ℝ → ℝ) ⁻¹' (Prod.map Sum.inl (id : ℝ → ℝ) '' A₁ ∪
      Prod.map Sum.inr (id : ℝ → ℝ) '' A₂) = A₁ := by
  ext p
  constructor
  · rintro (⟨q, hq, h⟩ | ⟨q, -, h⟩)
    · have h1 : q.1 = p.1 := Sum.inl_injective (congrArg Prod.fst h)
      have h2 : q.2 = p.2 := congrArg (fun x : (α ⊕ β) × ℝ => x.2) h
      rw [← Prod.ext h1 h2]
      exact hq
    · exact absurd (congrArg Prod.fst h) Sum.inr_ne_inl
  · exact fun hp => Or.inl ⟨p, hp, rfl⟩

/-- The part over the second summand of a union of a set over the first summand and a set over
the second summand of a disjoint union is the second set. -/
theorem _root_.Skein.preimage_prodMap_inr_union {α β : Type*} (A₁ : Set (α × ℝ))
    (A₂ : Set (β × ℝ)) :
    Prod.map Sum.inr (id : ℝ → ℝ) ⁻¹' (Prod.map Sum.inl (id : ℝ → ℝ) '' A₁ ∪
      Prod.map Sum.inr (id : ℝ → ℝ) '' A₂) = A₂ := by
  ext p
  constructor
  · rintro (⟨q, -, h⟩ | ⟨q, hq, h⟩)
    · exact absurd (congrArg Prod.fst h) Sum.inl_ne_inr
    · have h1 : q.1 = p.1 := Sum.inr_injective (congrArg Prod.fst h)
      have h2 : q.2 = p.2 := congrArg (fun x : (α ⊕ β) × ℝ => x.2) h
      rw [← Prod.ext h1 h2]
      exact hq
  · exact fun hp => Or.inr ⟨p, hp, rfl⟩

namespace Gluing

variable {S₁ S₂ S : Type u} [TopologicalSpace S₁] [TopologicalSpace S₂] [TopologicalSpace S]
  {F₁ F₂ F : Type v} {E₁ E₂ E : Type w} {T₁ : IdealTriangulation S₁ F₁ E₁}
  {T₂ : IdealTriangulation S₂ F₂ E₂} {T : IdealTriangulation S F E} (G : Gluing T₁ T₂ T)
  [ChartedSpace (EuclideanHalfSpace 2) S₁] [IsManifold (𝓡∂ 2) ∞ S₁]
  [ChartedSpace (EuclideanHalfSpace 2) S₂] [IsManifold (𝓡∂ 2) ∞ S₂]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]

include G

/-- **A transverse tangle can be cut along the glued edge.**  For a gluing of two oriented
triangulated surfaces whose maps are smooth with injective differentials, a stated tangle of the
glued surface that is vertically transverse to the glued edge is cut along this edge into a
stated tangle of the first surface and a stated tangle of the second. -/
theorem exists_isGluing (o₁ : Manifold.Orientation (𝓡∂ 2) S₁)
    (o₂ : Manifold.Orientation (𝓡∂ 2) S₂) (hsm₁ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ G.map₁)
    (hsm₂ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ G.map₂)
    (hd₁ : ∀ x, Function.Injective (mfderiv (𝓡∂ 2) (𝓡∂ 2) G.map₁ x))
    (hd₂ : ∀ x, Function.Injective (mfderiv (𝓡∂ 2) (𝓡∂ 2) G.map₂ x))
    {K : Skein.StatedSurfaceTangle (𝓡∂ 2) S}
    (hK : K.IsVerticallyTransverse (T.edgeSet (G.edgeMap₁ G.edge₁))) :
    ∃ (K₁ : Skein.StatedSurfaceTangle (𝓡∂ 2) S₁) (K₂ : Skein.StatedSurfaceTangle (𝓡∂ 2) S₂),
      Skein.StatedTangle.IsGluing G.map₁ G.map₂ K K₁ K₂ := by
  obtain ⟨x₁, -⟩ := T₁.edgeSet_nonempty G.edge₁
  obtain ⟨x₂, -⟩ := T₂.edgeSet_nonempty G.edge₂
  have : Nonempty S₁ := ⟨x₁⟩
  have : Nonempty S₂ := ⟨x₂⟩
  have := (T₁.sum T₂).t2Space
  obtain ⟨K', hB, hE, hS⟩ := (G.isCutMap_sumElim hsm₁ hsm₂ hd₁ hd₂).exists_lift hK
  obtain ⟨K₁, K₂, hB', hE'⟩ := Skein.StatedTangle.exists_sum_parts_boundary o₁ o₂ K'
  have hB₁ : K₁.1.1 = Prod.map Sum.inl (id : ℝ → ℝ) ⁻¹' K'.1.1 := by
    rw [hB', Skein.preimage_prodMap_inl_union]
  have hB₂ : K₂.1.1 = Prod.map Sum.inr (id : ℝ → ℝ) ⁻¹' K'.1.1 := by
    rw [hB', Skein.preimage_prodMap_inr_union]
  have hE₁ : ∀ l, K₁.1.2 l = Prod.map Sum.inl (id : ℝ → ℝ) ⁻¹' K'.1.2 l := fun l => by
    rw [hE' l, Skein.preimage_prodMap_inl_union]
  have hE₂ : ∀ l, K₂.1.2 l = Prod.map Sum.inr (id : ℝ → ℝ) ⁻¹' K'.1.2 l := fun l => by
    rw [hE' l, Skein.preimage_prodMap_inr_union]
  refine ⟨K₁, K₂, G.boundaryGluing, ?_, ?_, fun l p hp => ?_, fun l p hp => ?_,
    fun l p₁ p₂ h12 h2 => ?_⟩
  · rw [hB₁, hB]
    rfl
  · rw [hB₂, hB]
    rfl
  · rw [hE₁ l]
    exact hE l (Sum.inl p.1, p.2) hp
  · rw [hE₂ l]
    exact hE l (Sum.inr p.1, p.2) hp
  · rw [hE₁ l, hE₂ l]
    exact hS l (Sum.inl p₁.1, p₁.2) (Sum.inr p₂.1, p₂.2) h12 h2

/-- **The cut tangles are transverse to the interior edges.**  For a gluing of two oriented
triangulated surfaces whose maps are smooth with injective differentials, the two stated tangles
into which a stated tangle that is vertically transverse to all the interior edges of the glued
surface at once is cut along the glued edge are vertically transverse to all the interior edges
of the first surface, and of the second, at once. -/
theorem isJointlyVerticallyTransverse_interiorEdges (o₁ : Manifold.Orientation (𝓡∂ 2) S₁)
    (o₂ : Manifold.Orientation (𝓡∂ 2) S₂) (hsm₁ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ G.map₁)
    (hsm₂ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ G.map₂)
    (hd₁ : ∀ x, Function.Injective (mfderiv (𝓡∂ 2) (𝓡∂ 2) G.map₁ x))
    (hd₂ : ∀ x, Function.Injective (mfderiv (𝓡∂ 2) (𝓡∂ 2) G.map₂ x))
    {K : Skein.StatedSurfaceTangle (𝓡∂ 2) S}
    (hK : K.IsJointlyVerticallyTransverse
      fun e : {e : E // ¬ T.IsBoundaryEdge e} => T.edgeSet e.1)
    {K₁ : Skein.StatedSurfaceTangle (𝓡∂ 2) S₁} {K₂ : Skein.StatedSurfaceTangle (𝓡∂ 2) S₂}
    (h : Skein.StatedTangle.IsGluing G.map₁ G.map₂ K K₁ K₂) :
    (K₁.IsJointlyVerticallyTransverse
        fun e : {e : E₁ // ¬ T₁.IsBoundaryEdge e} => T₁.edgeSet e.1) ∧
      K₂.IsJointlyVerticallyTransverse
        fun e : {e : E₂ // ¬ T₂.IsBoundaryEdge e} => T₂.edgeSet e.1 := by
  obtain ⟨x₁, -⟩ := T₁.edgeSet_nonempty G.edge₁
  obtain ⟨x₂, -⟩ := T₂.edgeSet_nonempty G.edge₂
  have : Nonempty S₁ := ⟨x₁⟩
  have : Nonempty S₂ := ⟨x₂⟩
  have := T₁.t2Space
  have := T₂.t2Space
  have hcut := G.isCutMap_sumElim hsm₁ hsm₂ hd₁ hd₂
  set k₀ : {e : E // ¬ T.IsBoundaryEdge e} := ⟨G.edgeMap₁ G.edge₁, G.not_isBoundaryEdge_glued⟩
  obtain ⟨K', hB, -, -⟩ := hcut.exists_lift (hK.isVerticallyTransverse k₀)
  have hK' := hcut.isJointlyVerticallyTransverse_of_eq_preimage (k₀ := k₀) rfl hK hB
  have hcb : ∀ k : {k : {e : E // ¬ T.IsBoundaryEdge e} //
      Disjoint (T.edgeSet k.1) (T.edgeSet (G.edgeMap₁ G.edge₁)) ∧
        Disjoint (T.edgeSet k.1) ((𝓡∂ 2).boundary S)},
      Disjoint (Sum.elim G.map₁ G.map₂ ⁻¹' T.edgeSet k.1.1) ((𝓡∂ 2).boundary (S₁ ⊕ S₂)) := by
    intro k
    rw [Set.disjoint_left]
    intro x hx hxb
    rcases (hcut.mem_boundary_iff x).1 hxb with hb | hw
    · exact Set.disjoint_left.1 k.2.2 hx hb
    · exact Set.disjoint_left.1 k.2.1 hx hw
  constructor
  · have hB₁ : K₁.1.1 = Prod.map Sum.inl (id : ℝ → ℝ) ⁻¹' K'.1.1 := by
      rw [h.2.1, hB]
      rfl
    refine ((Skein.isSummand_inl o₁ o₂).isJointlyVerticallyTransverse_of_eq_preimage
      Skein.preimage_inl_boundary_sum hcb hK' hB₁).of_range_subset ?_
    rintro _ ⟨⟨e, he⟩, rfl⟩
    have hint : ¬ T.IsBoundaryEdge (G.edgeMap₁ e) := fun hb =>
      he ((G.isBoundaryEdge_edgeMap₁_iff e).1 hb).1
    have hne : G.edgeMap₁ e ≠ G.edgeMap₁ G.edge₁ := fun heq =>
      he (G.edgeMap₁_injective heq ▸ G.isBoundaryEdge₁)
    refine ⟨⟨⟨G.edgeMap₁ e, hint⟩, T.edgeSet_disjoint hne, disjoint_edgeSet_boundary hint⟩, ?_⟩
    show G.map₁ ⁻¹' T.edgeSet (G.edgeMap₁ e) = T₁.edgeSet e
    rw [← G.image_edgeSet₁, preimage_image_eq _ G.isClosedEmbedding_map₁.injective]
  · have hB₂ : K₂.1.1 = Prod.map Sum.inr (id : ℝ → ℝ) ⁻¹' K'.1.1 := by
      rw [h.2.2.1, hB]
      rfl
    refine ((Skein.isSummand_inr o₁ o₂).isJointlyVerticallyTransverse_of_eq_preimage
      Skein.preimage_inr_boundary_sum hcb hK' hB₂).of_range_subset ?_
    rintro _ ⟨⟨e, he⟩, rfl⟩
    have hint : ¬ T.IsBoundaryEdge (G.edgeMap₂ e) := fun hb =>
      he ((G.isBoundaryEdge_edgeMap₂_iff e).1 hb).1
    have hne : G.edgeMap₂ e ≠ G.edgeMap₁ G.edge₁ := fun heq =>
      he (((G.edgeMap_eq_iff _ _).1 heq.symm).2 ▸ G.isBoundaryEdge₂)
    refine ⟨⟨⟨G.edgeMap₂ e, hint⟩, T.edgeSet_disjoint hne, disjoint_edgeSet_boundary hint⟩, ?_⟩
    show G.map₂ ⁻¹' T.edgeSet (G.edgeMap₂ e) = T₂.edgeSet e
    rw [← G.image_edgeSet₂, preimage_image_eq _ G.isClosedEmbedding_map₂.injective]

end Gluing

end IdealTriangulation

end Surface
