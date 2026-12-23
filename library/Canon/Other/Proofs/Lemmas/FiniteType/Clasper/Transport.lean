import Canon.Other.Proofs.FiniteType.Clasper.Surgery
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.Squeeze
import Canon.Other.Proofs.Lemmas.Manifold.OpenPush

/-!
# Carrying a graph clasper by a map defined near it

An injective orientation-preserving local diffeomorphism of an open set around the region of a
graph clasper, as is the gluing map of a surgery on a link away from it, carries the clasper to
one with the same constituents and edges, and its links to links of the new clasper. The charts
are squeezed into the open set first.

## Main definitions

* `Canon.GraphClasper.transport`
-/

noncomputable section

open Set Topology Module
open scoped Manifold ContDiff

namespace Canon

open Clasper
open UnknotTube (V)

variable {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H'] {J : ModelWithCorners ℝ V H}
  {J' : ModelWithCorners ℝ V H'} {M N : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold J ∞ M] [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J' ∞ N]
  {o : ManifoldOrientation J M} {o' : ManifoldOrientation J' N} {U : Set M} {f : M → N}

/-- A positive embedding into the set, followed by the map, is a positive embedding. -/
theorem IsOpenPush.isPositiveEmbeddingOn_comp (h : IsOpenPush o o' U f) {D : Set V} {e : V → M}
    (hD : IsOpen D) (he : IsPositiveEmbeddingOn o D e) (hmap : MapsTo e D U) :
    IsPositiveEmbeddingOn o' D (f ∘ e) := by
  have hin : IsOpenEmbedding fun p : D => (⟨e p, hmap p.2⟩ : U) :=
    IsOpenEmbedding.of_comp _ h.isOpen.isOpenEmbedding_subtypeVal he.1
  refine ⟨h.isOpenEmbedding.comp hin, fun p hp => ?_, finrank_euclideanSpace_fin, fun p hp => ?_⟩
  · exact ((h.isLocalDiffeomorphAt _ (hmap hp)).contMDiffAt.comp p
      (he.contMDiffAt hD hp)).contMDiffWithinAt
  · exact isPositiveFrame_differential_single
      ((h.preservesOrientationAt _ (hmap hp)).comp (he.preservesOrientationAt hp)
        ((h.isLocalDiffeomorphAt _ (hmap hp)).mdifferentiableAt (by simp))
        ((he.contMDiffAt hD hp).mdifferentiableAt (by simp)))

/-- The map takes interior points of a part of its set to interior points of the image. -/
theorem IsOpenPush.image_interior_subset (h : IsOpenPush o o' U f) {S : Set M} (hS : S ⊆ U) :
    f '' interior S ⊆ interior (f '' S) := by
  refine interior_maximal (image_mono interior_subset) ?_
  have e : f '' interior S = U.domRestrict f '' (Subtype.val ⁻¹' interior S) := by
    ext x
    simp only [mem_image, domRestrict, mem_preimage, Subtype.exists]
    exact ⟨fun ⟨p, hp, hx⟩ => ⟨p, hS (interior_subset hp), hp, hx⟩,
      fun ⟨p, _, hp, hx⟩ => ⟨p, hp, hx⟩⟩
  rw [e]
  exact h.isOpenEmbedding.isOpenMap _ (isOpen_interior.preimage continuous_subtype_val)

namespace GraphClasper

variable (G : GraphClasper o)

/-- The hairpin and its framing plane, turned to an end of a constituent, lie in its region. -/
theorem turn_model_mem (v : Fin G.numConstituents) (j : Fin (G.kind v).numEnds) {p : V}
    (hp : p ∈ hairpin ∪ framingPlane ∪ joint) :
    (G.kind v).turn j p ∈ (G.kind v).region := by
  have hs : p ∈ slab ∧ 1 / 4 ≤ p 0 ^ 2 + p 1 ^ 2 := by
    rcases hp with (h | h) | h
    · have h0 := Clasper.neg_three_half_le_of_mem h
      obtain ⟨h6, h1, h2⟩ := h
      refine ⟨⟨⟨by linarith, h6⟩, abs_le.1 ?_, by simp [h2]⟩, ?_⟩
      · exact abs_le_of_sq_le_sq (by linarith [profile_le_one (p 0)]) (by norm_num)
      · by_cases hq : -1 ≤ p 0
        · linarith [half_le_profile hq, sq_nonneg (p 0)]
        · nlinarith [sq_nonneg (p 1)]
    · exact ⟨h.1, h.2.2⟩
    · obtain ⟨⟨a, a'⟩, hb, hc⟩ := h
      exact ⟨⟨⟨by linarith, a'⟩, hb, hc⟩, by nlinarith [sq_nonneg (p 1)]⟩
  exact ((G.kind v).turn_mem j hs.1 hs.2).1

/-- The hairpin and its framing plane, turned into an edge, lie in its region. -/
theorem edgeTurn_model_mem (b : Bool) {p : V} (hp : p ∈ hairpin ∪ framingPlane) :
    edgeTurn b p ∈ edgeRegion := by
  refine mem_iUnion.2 ⟨b, p, ?_, rfl⟩
  rcases hp with h | h
  · have h0 := Clasper.neg_three_half_le_of_mem h
    obtain ⟨h6, h1, h2⟩ := h
    exact ⟨⟨by linarith, h6⟩, abs_le.1
      (abs_le_of_sq_le_sq (by linarith [profile_le_one (p 0)]) (by norm_num)), by simp [h2]⟩
  · exact h.1

variable {G}

/-- A half edge of the model lies in the region of the clasper. -/
theorem halfEdgeImage_subset {S : Set V} (hS : S ⊆ hairpin ∪ framingPlane)
    (i : Fin G.numEdges × Bool) : G.halfEdgeImage i S ⊆ G.region := by
  rintro _ (⟨_, ⟨p, hp, rfl⟩, rfl⟩ | ⟨_, ⟨p, hp, rfl⟩, rfl⟩)
  · exact .inl (mem_iUnion.2 ⟨_, _, G.turn_model_mem _ _ (.inl (hS hp)), rfl⟩)
  · exact .inr (mem_iUnion.2 ⟨_, _, edgeTurn_model_mem _ (hS hp), rfl⟩)

variable (G) (hf : IsOpenPush o o' U f) (hG : G.region ⊆ U)
include hf hG

theorem exists_squeeze_constituent (v : Fin G.numConstituents) :
    ∃ φ : V → V, IsPositiveEmbeddingOn (standardOrientation 3) (G.kind v).domain φ ∧
      (∀ p ∈ (G.kind v).domain, φ p ∈ (G.kind v).domain ∩ G.constituentChart v ⁻¹' U) ∧
      (∀ p ∈ (G.kind v).region, φ p = p) ∧ (U = univ → φ = id) := by
  by_cases hU : U = univ
  · exact ⟨id, isPositiveEmbeddingOn_of_det_pos (G.kind v).isOpen_chartDomain contDiffOn_id
      (injOn_id _) (fun p _ => ⟨.id ℝ V, hasFDerivAt_id p, by simp⟩),
      fun p hp => ⟨hp, hU ▸ mem_univ _⟩, fun _ _ => rfl, fun _ => rfl⟩
  obtain ⟨φ, h₁, h₂, h₃⟩ := (G.kind v).exists_squeeze
    ((G.constituentChart_isPositiveEmbeddingOn v).2.1.continuousOn.isOpen_inter_preimage
      (G.kind v).isOpen_chartDomain hf.isOpen)
    fun p hp => ⟨(G.kind v).region_subset_domain hp,
      hG (.inl (mem_iUnion.2 ⟨v, p, hp, rfl⟩))⟩
  exact ⟨φ, h₁, h₂, h₃, fun h => absurd h hU⟩

theorem exists_squeeze_edgeChart (e : Fin G.numEdges) :
    ∃ φ : V → V, IsPositiveEmbeddingOn (standardOrientation 3) univ φ ∧
      (∀ p, φ p ∈ G.edgeChart e ⁻¹' U) ∧ ∀ p ∈ edgeRegion, φ p = p :=
  exists_squeeze_edge
    (hf.isOpen.preimage (continuousOn_univ.1
      (G.edgeChart_isPositiveEmbeddingOn e).2.1.continuousOn))
    fun p hp => hG (.inr (mem_iUnion.2 ⟨e, p, hp, rfl⟩))

/-- The chart of a constituent squeezed into the set and pushed by the map. -/
def pushedConstituent (v : Fin G.numConstituents) : V → N :=
  f ∘ G.constituentChart v ∘ (G.exists_squeeze_constituent hf hG v).choose

/-- A map defined everywhere pushes the charts of the constituents as they are. -/
theorem pushedConstituent_of_eq_univ (hU : U = univ) (v : Fin G.numConstituents) :
    G.pushedConstituent hf hG v = f ∘ G.constituentChart v := by
  rw [pushedConstituent, (G.exists_squeeze_constituent hf hG v).choose_spec.2.2.2 hU,
    Function.comp_id]

/-- The chart of an edge squeezed into the set and pushed by the map. -/
def pushedEdge (e : Fin G.numEdges) : V → N :=
  f ∘ G.edgeChart e ∘ (G.exists_squeeze_edgeChart hf hG e).choose

theorem image_pushedConstituent {v : Fin G.numConstituents} {S : Set V}
    (hS : S ⊆ (G.kind v).region) :
    G.pushedConstituent hf hG v '' S = f '' (G.constituentChart v '' S) := by
  rw [image_image]
  exact image_congr fun p hp => by
    simp only [pushedConstituent, Function.comp_apply]
    rw [(G.exists_squeeze_constituent hf hG v).choose_spec.2.2.1 p (hS hp)]

theorem image_pushedEdge {e : Fin G.numEdges} {S : Set V} (hS : S ⊆ edgeRegion) :
    G.pushedEdge hf hG e '' S = f '' (G.edgeChart e '' S) := by
  rw [image_image]
  exact image_congr fun p hp => by
    simp only [pushedEdge, Function.comp_apply]
    rw [(G.exists_squeeze_edgeChart hf hG e).choose_spec.2.2 p (hS hp)]

/-- The graph clasper carried by a map defined near it. -/
def transport : GraphClasper o' where
  numConstituents := G.numConstituents
  numEdges := G.numEdges
  kind := G.kind
  endEquiv := G.endEquiv
  constituentChart := G.pushedConstituent hf hG
  edgeChart := G.pushedEdge hf hG
  constituentChart_isPositiveEmbeddingOn v :=
    have h := (G.exists_squeeze_constituent hf hG v).choose_spec
    hf.isPositiveEmbeddingOn_comp (G.kind v).isOpen_chartDomain
      (h.1.comp_on (G.kind v).isOpen_chartDomain (G.kind v).isOpen_chartDomain
        (fun p hp => (h.2.1 p hp).1) (G.constituentChart_isPositiveEmbeddingOn v))
      fun p hp => (h.2.1 p hp).2
  edgeChart_isPositiveEmbeddingOn e :=
    have h := (G.exists_squeeze_edgeChart hf hG e).choose_spec
    hf.isPositiveEmbeddingOn_comp isOpen_univ
      (h.1.comp_on isOpen_univ isOpen_univ (fun p _ => mem_univ _)
        (G.edgeChart_isPositiveEmbeddingOn e))
      fun p _ => h.2.1 p
  constituents_disjoint v w hvw := by
    show Disjoint _ _
    rw [G.image_pushedConstituent hf hG subset_rfl, G.image_pushedConstituent hf hG subset_rfl]
    exact Disjoint.image (G.constituents_disjoint hvw) hf.injOn
      (fun p hp => hG (.inl (mem_iUnion.2 ⟨v, hp⟩)))
      (fun p hp => hG (.inl (mem_iUnion.2 ⟨w, hp⟩)))
  edges_disjoint e e' hee := by
    show Disjoint _ _
    rw [G.image_pushedEdge hf hG subset_rfl, G.image_pushedEdge hf hG subset_rfl]
    exact Disjoint.image (G.edges_disjoint hee) hf.injOn
      (fun p hp => hG (.inr (mem_iUnion.2 ⟨e, hp⟩)))
      (fun p hp => hG (.inr (mem_iUnion.2 ⟨e', hp⟩)))
  joined x := by
    obtain ⟨s, hs⟩ := G.joined x
    refine ⟨s, fun p hp => ?_⟩
    have he : edgeTurn (G.endEquiv x).2 (joinMap s p) ∈ edgeRegion := by
      refine mem_iUnion.2 ⟨_, _, ?_, rfl⟩
      obtain ⟨⟨a, a'⟩, ⟨b, b'⟩, c, c'⟩ := hp
      cases s <;> simp [slab, joinMap] <;> refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
    simp only [pushedConstituent, pushedEdge, Function.comp_apply]
    rw [(G.exists_squeeze_constituent hf hG x.1).choose_spec.2.2.1 _
        (G.turn_model_mem x.1 x.2 (.inr hp)),
      (G.exists_squeeze_edgeChart hf hG _).choose_spec.2.2 _ he, hs p hp]
  inter_subset v e := by
    rw [G.image_pushedConstituent hf hG subset_rfl, G.image_pushedEdge hf hG subset_rfl,
      ← hf.injOn.image_inter (fun p hp => hG (.inl (mem_iUnion.2 ⟨v, hp⟩)))
        (fun p hp => hG (.inr (mem_iUnion.2 ⟨e, hp⟩)))]
    refine (image_mono (G.inter_subset v e)).trans ?_
    simp only [image_iUnion]
    refine iUnion_mono fun j => iUnion_mono fun _ => ?_
    rw [G.image_pushedConstituent hf hG]
    rintro _ ⟨p, hp, rfl⟩
    exact G.turn_model_mem v j (.inr hp)

/-- The region of the carried clasper is the image of the region. -/
theorem transport_region : (G.transport hf hG).region = f '' G.region := by
  show (⋃ v, G.pushedConstituent hf hG v '' (G.kind v).region) ∪
    ⋃ e, G.pushedEdge hf hG e '' edgeRegion = _
  simp only [fun v => G.image_pushedConstituent hf hG (v := v) subset_rfl,
    fun e => G.image_pushedEdge hf hG (e := e) subset_rfl, region, image_union, image_iUnion]

/-- The half edges of the carried clasper are the images of the half edges. -/
theorem transport_halfEdgeImage {S : Set V} (hS : S ⊆ hairpin ∪ framingPlane)
    (i : Fin G.numEdges × Bool) :
    (G.transport hf hG).halfEdgeImage i S = f '' G.halfEdgeImage i S := by
  show G.pushedConstituent hf hG (G.endEquiv.symm i).1 '' _ ∪ G.pushedEdge hf hG i.1 '' _ = _
  rw [G.image_pushedConstituent hf hG, G.image_pushedEdge hf hG, ← image_union]
  · rfl
  · rintro _ ⟨p, hp, rfl⟩
    exact edgeTurn_model_mem _ (hS hp)
  · rintro _ ⟨p, hp, rfl⟩
    exact G.turn_model_mem _ _ (.inl (hS hp))

/-- The map carries a link of the clasper to a link of the carried clasper. -/
theorem isSurgeryLink_transport {τ : Fin G.numEdges × Bool → Circle × ℂ → M}
    (hτ : G.IsSurgeryLink τ) : (G.transport hf hG).IsSurgeryLink fun i => f ∘ τ i := by
  obtain ⟨⟨ht, hd, hfin⟩, hp⟩ := hτ
  have hU : ∀ i, range (τ i) ⊆ U := fun i => (hp i).1.trans (interior_subset.trans hG)
  refine ⟨⟨fun i => (ht i).comp_of_subset (hU i) hf.injOn hf.isLocalDiffeomorphAt
    hf.preservesOrientationAt, fun (i j : Fin G.numEdges × Bool) hij => ?_, hfin⟩,
    fun (i : Fin G.numEdges × Bool) => ?_⟩
  · show Disjoint (range (f ∘ τ i)) (range (f ∘ τ j))
    rw [range_comp, range_comp]
    exact Disjoint.image (hd hij) hf.injOn (hU i) (hU j)
  obtain ⟨hi, hc, hfr⟩ := hp i
  refine ⟨?_, ?_, fun z t ht => ?_⟩
  · rw [range_comp, transport_region]
    exact (image_mono hi).trans (hf.image_interior_subset hG)
  · exact (range_comp f fun z => τ i (z, 0)).trans
      ((congrArg (f '' ·) hc).trans (G.transport_halfEdgeImage hf hG subset_union_left i).symm)
  · exact (G.transport_halfEdgeImage hf hG subset_union_right i).symm ▸
      mem_image_of_mem f (hfr z t ht)

/-- The carried clasper is connected when the clasper is. -/
theorem isConnected_transport (h : G.IsConnected) : (G.transport hf hG).IsConnected := h

/-- The carried clasper is allowable when the clasper is. -/
theorem isAllowable_transport (h : G.IsAllowable) : (G.transport hf hG).IsAllowable := h

/-- The carried clasper has the same number of nodes. -/
theorem numNodes_transport : (G.transport hf hG).numNodes = G.numNodes := rfl

/-- A disk-leaf of the carried clasper meets the image of a set in the same points of its disc. -/
theorem diskLeafMeets_transport {γ : Set M} (hγ : γ ⊆ U) {v : Fin G.numConstituents}
    (hk : G.kind v = .diskLeaf) {P : Finset (ℝ × ℝ)} (hP : G.DiskLeafMeets γ v P) :
    (G.transport hf hG).DiskLeafMeets (f '' γ) v P := by
  refine ⟨hP.1, fun p hp => ?_⟩
  have hr : p ∈ (G.kind v).region := by rw [hk]; exact hp
  show G.pushedConstituent hf hG v p ∈ _ ↔ _
  rw [pushedConstituent, Function.comp_apply, Function.comp_apply,
    (G.exists_squeeze_constituent hf hG v).choose_spec.2.2.1 p hr,
    hf.injOn.mem_image_iff hγ (hG (.inl (mem_iUnion.2 ⟨v, p, hr, rfl⟩)))]
  exact hP.2 p hp

/-- The carried clasper is a clasper for the image of a link of the clasper, and simple for it
when the clasper is simple. -/
theorem isFor_transport {γ : Set M} (hγ : γ ⊆ U) :
    (G.IsFor γ → (G.transport hf hG).IsFor (f '' γ)) ∧
      (G.IsSimpleFor γ → (G.transport hf hG).IsSimpleFor (f '' γ)) := by
  have key : G.IsFor γ → (G.transport hf hG).IsFor (f '' γ) := fun h => by
    refine ⟨fun (e : Fin G.numEdges) => ?_,
      fun (v : Fin G.numConstituents) => ⟨fun hk => ?_, fun hk => ?_⟩⟩
    · show Disjoint (G.pushedEdge hf hG e '' edgeRegion) _
      rw [G.image_pushedEdge hf hG subset_rfl]
      exact (h.1 e).image hf.injOn (fun p hp => hG (.inr (mem_iUnion.2 ⟨e, hp⟩))) hγ
    · obtain ⟨P, hP⟩ := (h.2 v).1 hk
      exact ⟨P, G.diskLeafMeets_transport hf hG hγ hk hP⟩
    · show Disjoint (G.pushedConstituent hf hG v '' (G.kind v).region) _
      rw [G.image_pushedConstituent hf hG subset_rfl]
      exact ((h.2 v).2 hk).image hf.injOn (fun p hp => hG (.inl (mem_iUnion.2 ⟨v, hp⟩))) hγ
  refine ⟨key, fun h => ⟨key h.1, fun (v : Fin G.numConstituents) hk => ?_⟩⟩
  obtain ⟨P, hP, hc⟩ := h.2 v hk
  exact ⟨P, G.diskLeafMeets_transport hf hG hγ hk hP, hc⟩

end GraphClasper

end Canon
