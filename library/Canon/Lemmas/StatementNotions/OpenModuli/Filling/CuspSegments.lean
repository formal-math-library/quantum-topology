/-
Regions meet each cusp in one segment of the boundary.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Filling.ArcCusps
import Canon.Lemmas.StatementNotions.OpenModuli.Filling.BoundaryCusp
import Canon.Lemmas.StatementNotions.OpenModuli.Filling.Segments

/-!
# Segments at cusps

The cusps of the universal cover of a surface are the lines over its boundary. Every segment of a
line belongs to one of the regions between the lifts of disjoint arcs, and a region has at most one
segment at each cusp if no arc cuts off a region with one segment.

## Main results

* `StatementNotions.OpenModuli.IsCuspedCover.mem_closure_of_joinedIn`
* `StatementNotions.OpenModuli.IsCuspedCover.mem_connectedComponentIn_of_mem_closure`
* `StatementNotions.OpenModuli.IsCuspedCover.joinedIn_segments_of_cusp_eq`
-/

open Filter Topology Set FareySet Manifold
open scoped unitInterval ContDiff

noncomputable section

namespace StatementNotions.OpenModuli

variable {S W E X G C ι : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [TopologicalSpace W] [TopologicalSpace E] [TopologicalSpace X] [Group G] [MulAction G E]
  [MulAction G X] {P : Set W} {p : E → {x : W // x ∉ P}} {q : X → W} {e : E → X} {j : S → W}
  {cusp : C → Filter E} {k : X → C} {κ : ι → Strip S} {δ : I}

namespace IsCuspedCover

variable (h : IsCuspedCover (G := G) p q e j cusp k)

include h

/-- Points of `S` at one cusp are joined over the boundary of `S`. -/
theorem joinedIn_boundary [CircularOrder C] [MulAction G C] [SimplyConnectedSpace E]
    [SimplyConnectedSpace X] {ι' : Type*} (T : IdealTriangulation G p cusp ι') {x y : X}
    (hx : q x ∈ j '' (𝓡∂ 2).boundary S) (hy : q y ∈ j '' (𝓡∂ 2).boundary S)
    (hxy : JoinedIn (q ⁻¹' range j) x y) (hk : k x = k y) :
    JoinedIn (q ⁻¹' (j '' (𝓡∂ 2).boundary S)) x y := by
  have hq := h.isQuotientCoveringMap.isCoveringMap
  have hj := h.isOpenEmbedding_surface
  obtain ⟨f, hf⟩ := hxy
  choose g hg using hf
  have hgc : Continuous g := by
    rw [hj.isInducing.continuous_iff, show j ∘ g = q ∘ f from funext hg]
    exact hq.continuous.comp f.continuous
  let γ : Arcs ((𝓡∂ 2).boundary S) := ⟨⟨g, hgc⟩,
    hj.injective.mem_set_image.1 (by simpa [hg] using hx),
    hj.injective.mem_set_image.1 (by simpa [hg] using hy)⟩
  obtain ⟨b, hb⟩ := (h.mem_constantArcs_iff T).2 ⟨k x, γ, f, rfl, fun t => (hg t).symm,
    congrArg k f.source, (congrArg k f.target).trans hk.symm⟩
  obtain ⟨Γ⟩ : Joined γ _ := Quotient.exact hb.symm
  let H : C(I × I, W) := ⟨fun z => j ((Γ z.1).1 z.2), hj.continuous.comp (by fun_prop)⟩
  let L := hq.liftHomotopy H f fun t => by simp [H, γ, hg]
  have hL0 : ∀ t, L (0, t) = f t := fun t => hq.liftHomotopy_zero _ _ _ _
  have hL : ∀ s t, q (L (s, t)) = j ((Γ s).1 t) := fun s t =>
    congrFun (hq.liftHomotopy_lifts _ _ _) (s, t)
  have hL1 : ∀ t, L (1, t) = L (1, 0) := congrFun (hq.eq_of_comp_eq (g₁ := fun t => L (1, t))
    (g₂ := fun _ => L (1, 0)) (by fun_prop) (by fun_prop) (funext fun t => by simp [hL]) 0 rfl)
  have key : ∀ t, (∀ s, (Γ s).1 t ∈ (𝓡∂ 2).boundary S) →
      JoinedIn (q ⁻¹' (j '' (𝓡∂ 2).boundary S)) (f t) (L (1, 0)) := fun t ht =>
    ⟨⟨⟨fun s => L (s, t), by fun_prop⟩, hL0 t, hL1 t⟩, fun s => ⟨_, ht s, (hL s t).symm⟩⟩
  have h0 := key 0 fun s => (Γ s).2.1
  have h1 := key 1 fun s => (Γ s).2.2
  rw [f.source] at h0
  rw [f.target] at h1
  exact h0.trans h1.symm

variable [ChartedSpace (EuclideanHalfSpace 2) W] [IsManifold (𝓡∂ 2) 1 W] [T2Space W]
  [CompactSpace W] [Finite ι] (hP : P ⊆ (𝓡∂ 2).boundary W)

include hP

/-- The regions of `E` are parts of the regions of `X`. -/
theorem mem_connectedComponentIn_iff {v w : E} (hv : v ∈ offArcs p j κ) :
    w ∈ connectedComponentIn (offArcs p j κ) v ↔
      e w ∈ connectedComponentIn (regions q j κ) (e v) := by
  have h1 : ∀ v, v ∈ offArcs p j κ ↔ e v ∈ regions q j κ := fun v => by
    rw [regions, mem_preimage, h.proj_eq]
    rfl
  have := h.locallyPathConnectedSpace
  constructor
  · intro hw
    refine (isPreconnected_connectedComponentIn.image e
      h.isOpenEmbedding.continuous.continuousOn).subset_connectedComponentIn
      ⟨v, mem_connectedComponentIn hv, rfl⟩ ?_ ⟨w, hw, rfl⟩
    rintro _ ⟨u, hu, rfl⟩
    exact (h1 u).1 (connectedComponentIn_subset _ _ hu)
  · intro hw
    refine (h.isPreconnected_preimage hP (isOpen_regions h.isQuotientCoveringMap.isCoveringMap
      h.isOpenEmbedding_surface).connectedComponentIn
      isPreconnected_connectedComponentIn).subset_connectedComponentIn
      (mem_connectedComponentIn ((h1 v).1 hv)) ?_ hw
    exact fun u hu => (h1 u).2 (connectedComponentIn_subset _ _ hu)

/-- A point of a region of `X` is in the closure of the region of `E`. -/
theorem mem_closure_iff {v : E} {x : X} (hx : x ∈ regions q j κ) :
    x ∈ closure (e '' connectedComponentIn (offArcs p j κ) v) ↔
      v ∈ offArcs p j κ ∧ e v ∈ connectedComponentIn (regions q j κ) x := by
  have := h.locallyPathConnectedSpace
  constructor
  · intro hxc
    obtain ⟨_, w, hw, -⟩ := closure_nonempty_iff.1 ⟨x, hxc⟩
    have hv : v ∈ offArcs p j κ := connectedComponentIn_nonempty_iff.1 ⟨w, hw⟩
    have h1 : IsPreconnected (insert x (e '' connectedComponentIn (offArcs p j κ) v)) :=
      (isPreconnected_connectedComponentIn.image e
        h.isOpenEmbedding.continuous.continuousOn).subset_closure (subset_insert _ _)
        (insert_subset hxc subset_closure)
    refine ⟨hv, h1.subset_connectedComponentIn (mem_insert _ _) (insert_subset hx ?_)
      (mem_insert_of_mem _ ⟨v, mem_connectedComponentIn hv, rfl⟩)⟩
    rintro _ ⟨u, hu, rfl⟩
    exact connectedComponentIn_subset _ _ ((h.mem_connectedComponentIn_iff hP hv).1 hu)
  · rintro ⟨hv, hvx⟩
    refine closure_mono ?_ ((h.denseRange hP).open_subset_closure_inter
      (isOpen_regions h.isQuotientCoveringMap.isCoveringMap
        h.isOpenEmbedding_surface).connectedComponentIn (mem_connectedComponentIn hx))
    rintro _ ⟨hw, w, rfl⟩
    exact ⟨w, (h.mem_connectedComponentIn_iff hP hv).2 (connectedComponentIn_eq hvx ▸ hw), rfl⟩

variable {v w : E} {x y : X}

/-- A region has all of a segment or nothing of it in its closure. -/
theorem mem_closure_of_joinedIn (hxy : JoinedIn (segments q j κ) x y)
    (hx : x ∈ closure (e '' connectedComponentIn (offArcs p j κ) v)) :
    y ∈ closure (e '' connectedComponentIn (offArcs p j κ) v) := by
  rw [h.mem_closure_iff hP (segments_subset_regions hxy.target_mem)]
  rw [h.mem_closure_iff hP (segments_subset_regions hxy.source_mem)] at hx
  rwa [← connectedComponentIn_eq_of_joinedIn segments_subset_regions hxy]

/-- A point of a segment is in the closure of one region. -/
theorem mem_connectedComponentIn_of_mem_closure (hx : x ∈ segments q j κ)
    (hv : x ∈ closure (e '' connectedComponentIn (offArcs p j κ) v))
    (hw : x ∈ closure (e '' connectedComponentIn (offArcs p j κ) w)) :
    w ∈ connectedComponentIn (offArcs p j κ) v := by
  rw [h.mem_closure_iff hP (segments_subset_regions hx)] at hv hw
  rw [h.mem_connectedComponentIn_iff hP hv.1, ← connectedComponentIn_eq hv.2]
  exact hw.2

/-- **A region has at most one segment at each cusp**, provided that no segment joins the two ends
of an arc on one side. -/
theorem joinedIn_segments_of_cusp_eq [CircularOrder C] [MulAction G C] [SimplyConnectedSpace E]
    [SimplyConnectedSpace X] [IsManifold (𝓡∂ 2) ∞ S] {ι' : Type*}
    (T : IdealTriangulation G p cusp ι') (hδ : δ ≠ 0)
    (hκ : ∀ i i' z, (κ i).toFun (stripPoint δ z) ∈ range (κ i').arc.1 → i = i')
    (hmono : ∀ i, ∀ s ∈ ({-1 / 2, 1 / 2} : Set ℝ),
      ¬ JoinedIn ((𝓡∂ 2).boundary S \ ⋃ i, range (κ i).arc.1)
        ((κ i).toFun (stripPoint δ (s, 0))) ((κ i).toFun (stripPoint δ (s, 1))))
    (hx : x ∈ segments q j κ) (hy : y ∈ segments q j κ)
    (hxv : x ∈ closure (e '' connectedComponentIn (offArcs p j κ) v))
    (hyv : y ∈ closure (e '' connectedComponentIn (offArcs p j κ) v)) (hk : k x = k y) :
    JoinedIn (segments q j κ) x y := by
  have := h.locallyPathConnectedSpace
  have hq := h.isQuotientCoveringMap.isCoveringMap
  have hj := h.isOpenEmbedding_surface
  rw [h.mem_closure_iff hP (segments_subset_regions hx)] at hxv
  rw [h.mem_closure_iff hP (segments_subset_regions hy)] at hyv
  have h1 := (connectedComponentIn_eq hxv.2).trans (connectedComponentIn_eq hyv.2).symm
  have h2 : IsPathConnected (connectedComponentIn (regions q j κ) x) :=
    (isOpen_regions hq hj).connectedComponentIn.isConnected_iff_isPathConnected.1
      (isConnected_connectedComponentIn_iff.2 (segments_subset_regions hx))
  refine joinedIn_segments_of_joinedIn hq hj hδ hκ hmono hx hy h1 (h.joinedIn_boundary T
    (image_mono sdiff_subset hx) (image_mono sdiff_subset hy) ((h2.joinedIn _
      (mem_connectedComponentIn (segments_subset_regions hx)) _
      (h1 ▸ mem_connectedComponentIn (segments_subset_regions hy))).mono ?_) hk)
  exact (connectedComponentIn_subset _ _).trans (preimage_mono (image_subset_range _ _))

end IsCuspedCover

end StatementNotions.OpenModuli
