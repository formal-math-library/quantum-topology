/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.Composite
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Components.Colours

/-!
# Graphs on the components of a manifold

Ribbon graphs in manifolds that are the components of a manifold form a ribbon graph in it, with
ends on the boundary where they have them.  The same holds for `G`-graphs.

## Main definitions

* `Supplements.GraphHQFT.joinGraph`: the ribbon graph.
* `Supplements.GraphHQFT.join`: the `G`-graph.
-/

open Set Function HQFT RibbonGraphB
open scoped Manifold ContDiff

noncomputable section

namespace Supplements.GraphHQFT

open FurtherTheory.GraphHQFT
open FieldTheoryResults.SurgeryHQFT (box)

/-- An inclusion of components carries thickened strata to thickened strata. -/
theorem isThick_comp {V W : HQFT.Cobordism.{0} 2} {u : V.W → W.W} (hu : IsInclusion u)
    {F : Set Bool} {f : ℝ × ℝ × ℝ → V.W} (hf : IsThick V F f) : IsThick W F (u ∘ f) :=
  FurtherTheorems.GraphHQFT.isThick_comp hf isOpen_univ hu.isLocalDiffeomorph.contMDiff.contMDiffOn
    (fun v _ => (V.orientation.preservesAt_toOrientation_iff W.orientation v).2 (hu.isPreserving v))
    hu.injective.injOn (fun v _ => hu.mem_boundary_iff v) (mapsTo_univ _ _)

section Graph

variable {ι : Type} [Fintype ι] {V : ι → HQFT.Cobordism.{0} 2} (Γ : ∀ i, RibbonGraph (V i))
  {W : HQFT.Cobordism.{0} 2} {j : ∀ i, (V i).W → W.W} (hj : ∀ i, IsInclusion (j i))
  (hd : Pairwise fun i i' => Disjoint (range (j i)) (range (j i')))

/-- An end of an arc is on no coupon of the union if it is on none of its own graph. -/
theorem forall_notMem_unionLegs_iff (b : Σ i, Fin (Γ i).arcs) (e : Bool) :
    (∀ c top, ((arcEquiv Γ).symm b, e) ∉ unionLegs Γ (couponEquiv Γ c) top) ↔
      ∀ c top, (b.2, e) ∉ (Γ b.1).legs c top := by
  refine ⟨fun h c top hm => h ((couponEquiv Γ).symm ⟨_, c⟩) top ?_, fun h c top hm => ?_⟩
  · rw [Equiv.apply_symm_apply]
    exact List.mem_map.2 ⟨_, hm, rfl⟩
  · obtain ⟨⟨a, e'⟩, ha, he⟩ := List.mem_map.1 hm
    obtain ⟨he, rfl⟩ := Prod.ext_iff.1 he
    obtain rfl := (arcEquiv Γ).symm.injective he
    exact h _ _ ha

/-- The image of a thickened stratum of one of the graphs. -/
def imagePlace {κ : ι → Type*} (j : ∀ i, (V i).W → W.W) (f : ∀ i, κ i → ℝ × ℝ × ℝ → (V i).W)
    (b : Σ i, κ i) : ℝ × ℝ × ℝ → W.W :=
  j b.1 ∘ f b.1 b.2

include hj hd

omit [Fintype ι] in
/-- The images of different strata of one kind are disjoint. -/
theorem disjoint_imagePlace {κ : ι → Type*} (f : ∀ i, κ i → ℝ × ℝ × ℝ → (V i).W)
    (hf : ∀ i a a', a ≠ a' → Disjoint (f i a '' box) (f i a' '' box)) {b b' : Σ i, κ i}
    (hb : b ≠ b') : Disjoint (imagePlace j f b '' box) (imagePlace j f b' '' box) := by
  obtain ⟨i, a⟩ := b
  obtain ⟨i', a'⟩ := b'
  rw [imagePlace, imagePlace, image_comp, image_comp]
  by_cases hi : i = i'
  · subst hi
    exact disjoint_image_of_injective (hj i).injective (hf i a a' fun ha => hb (by rw [ha]))
  · exact (hd hi).mono (image_subset_range _ _) (image_subset_range _ _)

/-- **The ribbon graph formed by graphs on the components.** -/
def joinGraph : RibbonGraph W where
  arcs := Nat.card (Σ i, Fin (Γ i).arcs)
  coupons := Nat.card (Σ i, Fin (Γ i).coupons)
  legs c := unionLegs Γ (couponEquiv Γ c)
  arc r := imagePlace j (fun i => (Γ i).arc) (arcEquiv Γ r)
  coupon c := imagePlace j (fun i => (Γ i).coupon) (couponEquiv Γ c)
  isThick_arc r := by
    obtain ⟨b, rfl⟩ := (arcEquiv Γ).symm.surjective r
    simp only [forall_notMem_unionLegs_iff, Equiv.apply_symm_apply]
    exact isThick_comp (hj _) ((Γ b.1).isThick_arc b.2)
  isThick_coupon c := isThick_comp (hj _) ((Γ _).isThick_coupon _)
  arc_eq_coupon c top i := by
    let d := couponEquiv Γ c
    have hl : (unionLegs Γ d top).length = ((Γ d.1).legs d.2 top).length := List.length_map _
    obtain ⟨δ, hδ, H⟩ := (Γ d.1).arc_eq_coupon d.2 top (i.cast hl)
    refine ⟨δ, hδ, fun s hs z hz t ht => ?_⟩
    have hi : (unionLegs Γ d top).get i = _ := get_map _ _ i
    rw [hi, Prod.map_fst, Equiv.apply_symm_apply]
    exact (congrArg (j d.1) (H s hs z hz t ht)).trans
      (congrArg (fun n => j d.1 ((Γ d.1).coupon d.2 (joint n i _ top s t z))) hl.symm)
  coupon_disjoint c c' hc := disjoint_imagePlace hj hd (fun i => (Γ i).coupon)
    (fun i => (Γ i).coupon_disjoint) ((couponEquiv Γ).injective.ne hc)
  arc_disjoint r r' hr := disjoint_imagePlace hj hd (fun i => (Γ i).arc)
    (fun i => (Γ i).arc_disjoint) ((arcEquiv Γ).injective.ne hr)
  arc_coupon r c p hp q hq he := by
    obtain ⟨⟨i, a⟩, rfl⟩ := (arcEquiv Γ).symm.surjective r
    obtain ⟨⟨i', d⟩, rfl⟩ := (couponEquiv Γ).symm.surjective c
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at he
    rw [Equiv.apply_symm_apply]
    by_cases hi : i = i'
    · subst hi
      obtain ⟨e, top, hm, hl⟩ := (Γ i).arc_coupon a d p hp q hq ((hj i).injective he)
      exact ⟨e, top, List.mem_map.2 ⟨_, hm, rfl⟩, hl⟩
    · exact ((hd hi).ne_of_mem (mem_range_self _) (mem_range_self _) he).elim
  end_notMem r e hr h := by
    obtain ⟨b, rfl⟩ := (arcEquiv Γ).symm.surjective r
    rw [Equiv.apply_symm_apply] at h
    exact (Γ b.1).end_notMem b.2 e ((forall_notMem_unionLegs_iff Γ b e).1 hr)
      (((hj b.1).mem_boundaryPoints _).1 h)

/-- The points of the union are those of the images. -/
theorem support_joinGraph : (joinGraph Γ hj hd).support = ⋃ i, j i '' (Γ i).support := by
  ext w
  constructor
  · rintro (hw | hw) <;> obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 hw
    · exact mem_iUnion.2 ⟨_, _, .inl (mem_iUnion.2 ⟨_, q, hq, rfl⟩), rfl⟩
    · exact mem_iUnion.2 ⟨_, _, .inr (mem_iUnion.2 ⟨_, q, hq, rfl⟩), rfl⟩
  · intro hw
    obtain ⟨i, _, hi, rfl⟩ := mem_iUnion.1 hw
    rcases hi with hi | hi <;> obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 hi
    · exact .inl (mem_iUnion.2 ⟨(couponEquiv Γ).symm ⟨i, c⟩, q, hq,
        congrFun (congrArg (imagePlace j fun i => (Γ i).coupon)
          ((couponEquiv Γ).apply_symm_apply _)) q⟩)
    · exact .inr (mem_iUnion.2 ⟨(arcEquiv Γ).symm ⟨i, c⟩, q, hq,
        congrFun (congrArg (imagePlace j fun i => (Γ i).arc) ((arcEquiv Γ).apply_symm_apply _)) q⟩)

end Graph

section Join

variable {X : Type*} [TopologicalSpace X] {x : X} {ι : Type} [Fintype ι] (P : ι → MappedGraph X x)
  {W : HQFT.Cobordism.{0} 2} {j : ∀ i, (P i).space.W → W.W} (hj : ∀ i, IsInclusion (j i))
  (hd : Pairwise fun i i' => Disjoint (range (j i)) (range (j i'))) (hc : ⋃ i, range (j i) = univ)
  (g : C(↥(⋃ i, j i '' (P i).graph.support)ᶜ, X))
  (hg : ∀ i w h h', g ⟨j i w, h'⟩ = (P i).map ⟨w, h⟩)

omit [Fintype ι] in
include hj hd in
/-- Points of a component belong to a union exactly if they belong to the set of this component. -/
theorem mem_iUnion_image_iff {A : ∀ i, Set (P i).space.W} {i : ι} {w : (P i).space.W} :
    j i w ∈ ⋃ i, j i '' A i ↔ w ∈ A i := by
  refine ⟨fun h => ?_, fun h => mem_iUnion.2 ⟨i, w, h, rfl⟩⟩
  obtain ⟨i', w', hw', he⟩ := mem_iUnion.1 h
  obtain rfl : i' = i := by
    by_contra hi
    exact (hd hi).ne_of_mem (mem_range_self _) (mem_range_self _) he
  exact (hj i').injective he ▸ hw'

/-- **The `G`-graph formed by `G`-graphs on the components.** -/
abbrev join : MappedGraph X x where
  space := W
  graph := joinGraph (fun i => (P i).graph) hj hd
  points := ⋃ i, j i '' (P i).points
  point_mem := by
    intro q hq
    obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hq
    obtain ⟨h₁, h₂, y, hy, hy'⟩ := (P i).point_mem p hp
    rw [support_joinGraph, mem_iUnion_image_iff P hj hd, (hj i).disjoint_boundary_iff,
      ← (hj i).image_connectedComponent]
    exact ⟨h₁, h₂, _, mem_image_of_mem _ hy, mem_iUnion.2 ⟨i, y, hy', rfl⟩⟩
  existsUnique_point := by
    rw [support_joinGraph]
    intro v hv hb
    obtain ⟨i, w, hw, rfl⟩ := mem_iUnion.1 hv
    rw [(hj i).disjoint_boundary_iff] at hb
    obtain ⟨p, ⟨hp, hpw⟩, H⟩ := (P i).existsUnique_point w hw hb
    rw [← (hj i).image_connectedComponent]
    refine ⟨j i p, ⟨mem_iUnion.2 ⟨i, p, hp, rfl⟩, mem_image_of_mem _ hpw⟩, ?_⟩
    rintro _ ⟨hq, q, hqw, rfl⟩
    exact congrArg (j i) (H q ⟨(mem_iUnion_image_iff P hj hd).1 hq, hqw⟩)
  map := g.comp ⟨fun w => ⟨w, support_joinGraph (fun i => (P i).graph) hj hd ▸ w.2⟩,
    continuous_subtype_val.subtype_mk _⟩
  map_basepoint := by
    rintro ⟨w, hw⟩ hp
    obtain ⟨i, v, rfl⟩ := mem_iUnion.1 (hc.ge (mem_univ w))
    have hv : v ∉ (P i).graph.support := fun h =>
      hw (support_joinGraph (fun i => (P i).graph) hj hd ▸ mem_iUnion.2 ⟨i, v, h, rfl⟩)
    exact (hg i v hv _).trans ((P i).map_basepoint ⟨v, hv⟩
      (hp.imp ((hj i).mem_boundaryPoints v).1 (mem_iUnion_image_iff P hj hd).1))
  mapClass := _
  mk_map := rfl

/-- The graphs on the components are carried into the union. -/
def joinEmbedding (i : ι) : (P i).Embedding (join P hj hd hc g hg) (j i) where
  isClosedEmbedding := ⟨(hj i).isOpenEmbedding.isEmbedding, (hj i).isClopen_range.1⟩
  contMDiff := (hj i).isLocalDiffeomorph.contMDiff
  isPreserving := (hj i).isPreserving
  arc r := (arcEquiv fun i => (P i).graph).symm ⟨i, r⟩
  coupon c := (couponEquiv fun i => (P i).graph).symm ⟨i, c⟩
  legs_eq _ top := congrArg (unionLegs (fun i => (P i).graph) · top) (Equiv.apply_symm_apply _ _)
  arc_eq _ p _ := congrFun (congrArg (imagePlace j fun i => (P i).graph.arc)
    (Equiv.apply_symm_apply _ _)) p
  coupon_eq _ p _ := congrFun (congrArg (imagePlace j fun i => (P i).graph.coupon)
    (Equiv.apply_symm_apply _ _)) p
  map_eq w _ hw := (congrArg g (Subtype.ext hw)).trans (hg i w w.2
    fun h => w.2 ((mem_iUnion_image_iff P hj hd).1 h))

/-- The strata of the union are those of the graphs on the components. -/
theorem bijective_joinEmbedding : Bijective fun e : Σ i, (P i).graph.Stratum =>
    (joinEmbedding P hj hd hc g hg e.1).stratum e.2 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨i, r | c⟩ ⟨i', r' | c'⟩ he
    · cases (arcEquiv fun i => (P i).graph).symm.injective (Sum.inl_injective he)
      rfl
    · exact (Sum.inl_ne_inr he).elim
    · exact (Sum.inr_ne_inl he).elim
    · cases (couponEquiv fun i => (P i).graph).symm.injective (Sum.inr_injective he)
      rfl
  · rintro (r | c)
    · exact ⟨⟨(arcEquiv (fun i => (P i).graph) r).1, .inl (arcEquiv (fun i => (P i).graph) r).2⟩,
        congrArg Sum.inl (Equiv.symm_apply_apply _ _)⟩
    · exact ⟨⟨(couponEquiv (fun i => (P i).graph) c).1,
        .inr (couponEquiv (fun i => (P i).graph) c).2⟩,
        congrArg Sum.inr (Equiv.symm_apply_apply _ _)⟩

end Join

end Supplements.GraphHQFT

end
