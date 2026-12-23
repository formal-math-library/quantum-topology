/-
The segments of the boundary of the regions between arcs.
-/
import Canon.Geometry.Manifold.Euclidean.Boundary.Orientation.Charts
import Canon.Lemmas.Covering.FiniteCoveringManifold
import Canon.Lemmas.Covering.SimplyConnectedCover
import Canon.Lemmas.StatementNotions.OpenModuli.Filling.AnnulusCut
import Canon.Lemmas.StatementNotions.OpenModuli.Filling.StripLifts
import Canon.Lemmas.StatementNotions.OpenModuli.Filling.Walks
import Canon.Lemmas.StatementNotions.OpenModuli.StripArcs

/-!
# Segments of regions

Disjoint arcs of a surface lift to its universal cover and cut it into regions. The boundary of a
region consists of segments of the boundary of the cover and of lifted arcs. If no arc cuts off a
region with one segment, a region has at most one segment on each line of the boundary.

## Main definitions

* `StatementNotions.OpenModuli.segments`: the points over the boundary off the arcs.
* `StatementNotions.OpenModuli.regions`: the points over the surface off the arcs.

## Main results

* `StatementNotions.OpenModuli.joinedIn_segments_of_joinedIn`: segments of one region.
* `StatementNotions.OpenModuli.exists_joinedIn_corner_of_ne`: segments of two regions.
-/

open Filter Topology Set Manifold HalfPlanePolar
open scoped unitInterval ContDiff

noncomputable section

namespace StatementNotions.OpenModuli

/-- The coordinates of a thin strip with its ends are an open embedding. -/
theorem isOpenEmbedding_stripPoint {δ : I} (hδ : δ ≠ 0) :
    IsOpenEmbedding fun z : ↥(Ioo (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) => stripPoint δ z := by
  have hδ' : (0 : ℝ) < δ := unitInterval.pos_iff_ne_zero.2 hδ
  have hd := continuous_direction
  obtain ⟨L, hL, h1, h2, hL2⟩ : ∃ L : halfAnnulus → ℝ × ℝ, Continuous L ∧
      (∀ z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, L (stripPoint δ z) = z) ∧
      (∀ w, L w ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 → stripPoint δ (L w) = w) ∧
      ∀ w, (L w).2 ∈ Icc (0 : ℝ) 1 := by
    refine ⟨fun w => ((‖w.1.1‖ - 3) / δ, direction w), by fun_prop, fun z hz => ?_, fun w hw => ?_,
      fun w => polar_fst_mem w.1.2⟩
    · have h2 : (stripPoint δ z).1.1 = point (z.2, 3 + δ * z.1) := by
        simp only [stripPoint, projIcc_of_mem _ hz.1, projIcc_of_mem _ hz.2]
      refine Prod.ext ?_ ?_
      · simp [norm_stripPoint, projIcc_of_mem _ hz.1, hδ'.ne']
      · show (polar _).1 = _
        rw [h2, polar_point hz.2 (by nlinarith [hz.1.1, δ.2.1, δ.2.2])]
    · refine Subtype.ext (Subtype.ext ?_)
      simp only [stripPoint, projIcc_of_mem _ hw.1, projIcc_of_mem _ hw.2]
      rw [mul_div_cancel₀ _ hδ'.ne', add_sub_cancel]
      exact point_polar _
  have hK : Ioo (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ⊆ Icc (-1) 1 ×ˢ Icc 0 1 :=
    prod_mono Ioo_subset_Icc_self subset_rfl
  refine ⟨.of_comp ((continuous_stripPoint δ).comp continuous_subtype_val) hL ?_, ?_⟩
  · rw [show (L ∘ fun z : ↥(Ioo (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) => stripPoint δ z) = Subtype.val from
      funext fun z => h1 z (hK z.2)]
    exact .subtypeVal
  · convert! (isOpen_Ioo (a := (-1 : ℝ)) (b := 1)).preimage (continuous_fst.comp hL) with w
    ext w
    constructor
    · rintro ⟨z, rfl⟩
      simpa only [mem_preimage, Function.comp_apply, h1 z (hK z.2)] using z.2.1
    · exact fun hw => ⟨⟨L w, hw, hL2 w⟩, h2 w (hK ⟨hw, hL2 w⟩)⟩

section Components

variable {X : Type*} [TopologicalSpace X] {F Z : Set X} {x y : X}

/-- Points of a connected part lie in one component. -/
theorem connectedComponentIn_eq_of_isPreconnected (hZ : IsPreconnected Z) (hF : Z ⊆ F) (hx : x ∈ Z)
    (hy : y ∈ Z) : connectedComponentIn F x = connectedComponentIn F y :=
  connectedComponentIn_eq (hZ.subset_connectedComponentIn hx hF hy)

/-- Components of a part lie in components of the whole. -/
theorem connectedComponentIn_eq_of_subset (hF : Z ⊆ F) (hy : y ∈ Z)
    (h : connectedComponentIn Z x = connectedComponentIn Z y) :
    connectedComponentIn F x = connectedComponentIn F y := by
  have h1 := h ▸ mem_connectedComponentIn hy
  exact connectedComponentIn_eq_of_isPreconnected isPreconnected_connectedComponentIn
    ((connectedComponentIn_subset _ _).trans hF)
    (mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨y, h1⟩)) h1

/-- Joined points lie in one component. -/
theorem connectedComponentIn_eq_of_joinedIn (hF : Z ⊆ F) (h : JoinedIn Z x y) :
    connectedComponentIn F x = connectedComponentIn F y :=
  connectedComponentIn_eq_of_isPreconnected
    (isPathConnected_pathComponentIn h.source_mem).isConnected.isPreconnected
    (pathComponentIn_subset.trans hF) (mem_pathComponentIn_self h.source_mem) h

end Components

variable {S W X ι : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {q : X → W} {j : S → W} {κ : ι → Strip S} {δ : I}

/-- The points over the boundary off the arcs. -/
def segments (q : X → W) (j : S → W) (κ : ι → Strip S) : Set X :=
  q ⁻¹' (j '' ((𝓡∂ 2).boundary S \ ⋃ i, range (κ i).arc.1))

/-- The points over the surface off the arcs. -/
def regions (q : X → W) (j : S → W) (κ : ι → Strip S) : Set X :=
  q ⁻¹' (j '' (⋃ i, range (κ i).arc.1)ᶜ)

theorem segments_subset_regions : segments q j κ ⊆ regions q j κ :=
  preimage_mono (image_mono fun _ hx => hx.2)

variable [TopologicalSpace X]

namespace StripLift

/-- The point next to an end of a lifted arc on one of its sides. -/
def corner (l : StripLift q j κ δ) (ε t : Bool) : X :=
  l.2.1 (bif ε then -1 / 2 else 1 / 2, bif t then 1 else 0)

/-- The regions do not meet the lifted arcs. -/
theorem notMem_regions (hj : Function.Injective j) (l : StripLift q j κ δ) (u : ℝ) :
    l.2.1 (0, u) ∉ regions q j κ := by
  rintro ⟨s, hs, hsx⟩
  rw [l.2.2] at hsx
  refine hs (mem_iUnion.2 ⟨l.1, projIcc 0 1 zero_le_one u, ?_⟩)
  rw [← StripLift.arc_projIcc (δ := δ)]
  exact (hj hsx).symm

section Disjoint

variable (hδ : δ ≠ 0)
  (hκ : ∀ i i' z, (κ i).toFun (stripPoint δ z) ∈ range (κ i').arc.1 → i = i')

include hδ hκ

/-- The points of a lifted strip off the middle line are in the regions. -/
theorem apply_mem_regions (l : StripLift q j κ δ) {z : ℝ × ℝ}
    (hz : z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) (h0 : z.1 ≠ 0) : l.2.1 z ∈ regions q j κ :=
  ⟨_, StripLift.notMem_arcs hδ hκ l.1 hz h0, (l.2.2 z).symm⟩

/-- The points of an end of a lifted strip off the middle line are in the segments. -/
theorem apply_mem_segments (l : StripLift q j κ δ) {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) (h0 : s ≠ 0)
    (t : Bool) : l.2.1 (s, bif t then 1 else 0) ∈ segments q j κ := by
  have ht : (bif t then 1 else 0 : ℝ) ∈ Icc (0 : ℝ) 1 := by cases t <;> norm_num
  refine ⟨_, ⟨?_, StripLift.notMem_arcs hδ hκ l.1 ⟨hs, ht⟩ h0⟩, (l.2.2 _).symm⟩
  refine ((κ l.1).isLocalDiffeomorph.preimage_boundary (by simp)).ge ?_
  exact (stripPoint_mem_boundary_iff δ ht).2 (by cases t <;> simp)

/-- The points next to the ends of a lifted arc are in the segments. -/
theorem corner_mem (l : StripLift q j κ δ) (ε t : Bool) : l.corner ε t ∈ segments q j κ :=
  l.apply_mem_segments hδ hκ (by cases ε <;> norm_num) (by cases ε <;> norm_num) t

/-- The points on one side of a lifted arc are in one region. -/
theorem connectedComponentIn_eq (l : StripLift q j κ δ) {s u v : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1)
    (h0 : s ≠ 0) (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) :
    connectedComponentIn (regions q j κ) (l.2.1 (s, u)) =
      connectedComponentIn (regions q j κ) (l.2.1 (s, v)) := by
  refine connectedComponentIn_eq_of_isPreconnected (Z := l.2.1 '' ({s} ×ˢ Icc 0 1))
    ((isPreconnected_singleton.prod isPreconnected_Icc).image _ l.2.1.continuous.continuousOn) ?_
    ⟨_, ⟨rfl, hu⟩, rfl⟩ ⟨_, ⟨rfl, hv⟩, rfl⟩
  rintro _ ⟨⟨_, w⟩, ⟨rfl, hw⟩, rfl⟩
  exact apply_mem_regions hδ hκ l ⟨hs, hw⟩ h0

/-- The points on one side of an end of a lifted arc are in one segment. -/
theorem joinedIn_segments (l : StripLift q j κ δ) {s s' : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1)
    (hs' : s' ∈ Icc (-1 : ℝ) 1) (h0 : 0 ∉ uIcc s s') (t : Bool) : JoinedIn (segments q j κ)
      (l.2.1 (s, bif t then 1 else 0)) (l.2.1 (s', bif t then 1 else 0)) := by
  refine ((JoinedIn.of_segment_subset (segment_eq_uIcc s s').le).map
    (f := fun r => l.2.1 (r, bif t then 1 else 0)) (by fun_prop)).mono ?_
  rintro _ ⟨r, hr, rfl⟩
  exact apply_mem_segments hδ hκ l (uIcc_subset_Icc hs hs' hr) (fun h => h0 (h ▸ hr)) t

/-- Near an end of a lifted arc there are two segments. -/
theorem exists_joinedIn_corner (hj : Function.Injective j) (l : StripLift q j κ δ) (t : Bool)
    {z : ℝ × ℝ} (hz : z ∈ Ioo (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) (ht : z.2 ≠ bif t then 0 else 1)
    (h : l.2.1 z ∈ segments q j κ) : ∃ ε, JoinedIn (segments q j κ) (l.2.1 z) (l.corner ε t) := by
  obtain ⟨s, u⟩ := z
  have h0 : s ≠ 0 := by
    rintro rfl
    exact l.notMem_regions hj u (segments_subset_regions h)
  obtain ⟨x, hx, hxz⟩ := h
  rw [l.2.2] at hxz
  obtain rfl := hj hxz
  obtain rfl : u = bif t then 1 else 0 := by
    have h1 := (stripPoint_mem_boundary_iff δ hz.2).1
      (((κ l.1).isLocalDiffeomorph.preimage_boundary (by simp)).le hx.1)
    cases t
    exacts [h1.resolve_right ht, h1.resolve_left ht]
  rcases h0.lt_or_gt with h0 | h0
  · exact ⟨true, l.joinedIn_segments hδ hκ (Ioo_subset_Icc_self hz.1) (by norm_num)
      (notMem_uIcc_of_gt h0 (by norm_num)) t⟩
  · exact ⟨false, l.joinedIn_segments hδ hκ (Ioo_subset_Icc_self hz.1) (by norm_num)
      (notMem_uIcc_of_lt h0 (by norm_num)) t⟩

end Disjoint

variable [TopologicalSpace W] (hq : IsCoveringMap q) (hj : IsOpenEmbedding j) (hδ : δ ≠ 0)

include hq hj hδ

/-- The lifts of strips are open embeddings. -/
theorem isOpenEmbedding (l : StripLift q j κ δ) :
    IsOpenEmbedding fun z : ↥(Ioo (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) => l.2.1 z := by
  have h1 : IsOpenEmbedding (q ∘ fun z : ↥(Ioo (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) => l.2.1 z) := by
    convert! hj.comp (((κ l.1).isLocalDiffeomorph.isLocalHomeomorph.isOpenEmbedding_of_injective
      (κ l.1).injective).comp (isOpenEmbedding_stripPoint hδ)) using 1
    exact funext fun z => l.2.2 z
  exact (IsLocalHomeomorph.of_comp h1.isLocalHomeomorph hq.isLocalHomeomorph
    (by fun_prop)).isOpenEmbedding_of_injective h1.injective.of_comp

/-- The lifts of strips meet no lifts of arcs but their own. -/
theorem eq_of_apply_eq
    (hκ : ∀ i i' z, (κ i).toFun (stripPoint δ z) ∈ range (κ i').arc.1 → i = i')
    {l m : StripLift q j κ δ} {z : ℝ × ℝ} (hz : z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (hzu : m.2.1 (0, u) = l.2.1 z) : l = m := by
  have h2 := congrArg q hzu
  rw [l.2.2, m.2.2] at h2
  have h3 := hj.injective h2
  obtain ⟨i, f, hf⟩ := l
  obtain ⟨i', f', hf'⟩ := m
  obtain rfl : i = i' := hκ i i' z ⟨projIcc 0 1 zero_le_one u, by
    rw [← StripLift.arc_projIcc (δ := δ)]
    exact h3⟩
  obtain rfl := injOn_stripPoint hδ ⟨by norm_num, hu⟩ hz ((κ i).injective h3)
  have h5 : (f' : ℝ × ℝ → X) = f := hq.eq_of_comp_eq f'.continuous f.continuous
    (funext fun w => (hf' w).trans (hf w).symm) _ hzu
  obtain rfl : f' = f := DFunLike.coe_injective h5
  rfl

end StripLift

variable [TopologicalSpace W] (hq : IsCoveringMap q) (hj : IsOpenEmbedding j)

include hq hj

/-- The points over the boundary are in segments or ends of lifted arcs. -/
theorem mem_segments_or (κ : ι → Strip S) (δ : I) {x : X} (hx : q x ∈ j '' (𝓡∂ 2).boundary S) :
    x ∈ segments q j κ ∨
      ∃ (l : StripLift q j κ δ) (t : Bool), l.2.1 (0, bif t then 1 else 0) = x := by
  obtain ⟨s, hs, hsx⟩ := hx
  by_cases hs' : s ∈ ⋃ i, range (κ i).arc.1
  · obtain ⟨i, u, rfl⟩ := mem_iUnion.1 hs'
    let F : C(ℝ × ℝ, W) := ⟨fun z => j ((κ i).toFun (stripPoint δ z)), hj.continuous.comp
      ((κ i).isLocalDiffeomorph.contMDiff.continuous.comp (continuous_stripPoint δ))⟩
    obtain ⟨f, ⟨hf0, hf⟩, -⟩ := hq.existsUnique_continuousMap_lifts F (0, (u : ℝ)) x (by
      rw [← hsx, ← projIcc_val zero_le_one u, ← StripLift.arc_projIcc (δ := δ)]
      simp [F])
    rcases ((κ i).arc_mem_boundary_iff u).1 hs with rfl | rfl
    exacts [.inr ⟨⟨i, f, congrFun hf⟩, false, hf0⟩, .inr ⟨⟨i, f, congrFun hf⟩, true, hf0⟩]
  · exact .inl ⟨s, ⟨hs, hs'⟩, hsx⟩

/-- Points of one segment lie over one segment of the surface. -/
theorem joinedIn_of_segments {x y : X} {a b : S} (h : JoinedIn (segments q j κ) x y)
    (ha : q x = j a) (hb : q y = j b) : JoinedIn ((𝓡∂ 2).boundary S \ ⋃ i, range (κ i).arc.1) a b := by
  have h1 : ∀ {x a}, x ∈ segments q j κ → q x = j a →
      a ∈ (𝓡∂ 2).boundary S \ ⋃ i, range (κ i).arc.1 := by
    rintro x a ⟨s, hs, hsx⟩ ha
    exact hj.injective (hsx.trans ha) ▸ hs
  have h2 := (h.map hq.continuous).mono (image_preimage_subset _ _)
  rwa [ha, hb, hj.isInducing.joinedIn_image (h1 h.source_mem ha) (h1 h.target_mem hb)] at h2

/-- The segments are dense in the part over the boundary. -/
theorem subset_closure_segments (hδ : δ ≠ 0)
    (hκ : ∀ i i' z, (κ i).toFun (stripPoint δ z) ∈ range (κ i').arc.1 → i = i') :
    q ⁻¹' (j '' (𝓡∂ 2).boundary S) ⊆ closure (segments q j κ) := by
  intro x hx
  rcases mem_segments_or hq hj κ δ hx with h | ⟨l, t, rfl⟩
  · exact subset_closure h
  · refine map_mem_closure (f := fun r => l.2.1 (r, bif t then 1 else 0)) (s := Ioc 0 1)
      (by fun_prop) (by simp [closure_Ioc]) fun s hs => ?_
    exact l.apply_mem_segments hδ hκ ⟨by linarith [hs.1], hs.2⟩ hs.1.ne' t

variable [T2Space W] [Finite ι]

theorem isOpen_regions : IsOpen (regions q j κ) := by
  have := hj.isEmbedding.t2Space
  exact (hj.isOpenMap _ (isClosed_iUnion_of_finite fun i =>
    (isCompact_range (κ i).arc.1.continuous).isClosed).isOpen_compl).preimage hq.continuous

variable [IsManifold (𝓡∂ 2) ∞ S]

/-- The segments are locally path connected. -/
theorem exists_forall_joinedIn_segments {b : X} (hb : b ∈ segments q j κ) :
    ∃ N ∈ 𝓝[q ⁻¹' (j '' (𝓡∂ 2).boundary S)] b,
      ∀ z ∈ N, ∀ z' ∈ N, JoinedIn (segments q j κ) z z' := by
  have : LocallyPathConnectedSpace ↥((𝓡∂ 2).boundary S) :=
    letI := BoundaryChart.boundaryChartedSpace 2 S
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin (2 - 1))) _
  have : LocallyPathConnectedSpace ↥(j '' (𝓡∂ 2).boundary S) :=
    (hj.isEmbedding.homeomorphImage _).symm.isOpenEmbedding.locallyPathConnectedSpace
  have : LocallyPathConnectedSpace ↥(q ⁻¹' (j '' (𝓡∂ 2).boundary S)) :=
    (hq.isCoveringMapOn.mono
      (subset_univ _)).isCoveringMap_restrictPreimage.isLocalHomeomorph.locallyPathConnectedSpace
  have hb' : b ∈ q ⁻¹' (j '' (𝓡∂ 2).boundary S) := image_mono sdiff_subset hb
  have hF := (isOpen_regions hq hj (κ := κ)).preimage
    (continuous_subtype_val (p := (· ∈ q ⁻¹' (j '' (𝓡∂ 2).boundary S))))
  refine ⟨Subtype.val '' pathComponentIn (Subtype.val ⁻¹' regions q j κ) ⟨b, hb'⟩, ?_, ?_⟩
  · rw [nhdsWithin_eq_map_subtype_coe hb']
    exact image_mem_map ((hF.pathComponentIn _).mem_nhds
      (mem_pathComponentIn_self (segments_subset_regions hb)))
  · rintro _ ⟨z, hz, rfl⟩ _ ⟨z', hz', rfl⟩
    refine ((hz.symm.trans hz').map continuous_subtype_val).mono ?_
    rintro _ ⟨⟨y, s, hs, hsy⟩, ⟨s', hs', hsy'⟩, rfl⟩
    obtain rfl := hj.injective (hsy.trans hsy'.symm)
    exact ⟨s, ⟨hs, hs'⟩, hsy⟩

variable (hδ : δ ≠ 0) (hκ : ∀ i i' z, (κ i).toFun (stripPoint δ z) ∈ range (κ i').arc.1 → i = i')

/-- Points over one line of the boundary are joined by a walk across the ends of lifted arcs. -/
theorem exists_isWalk {x y : segments q j κ} (h : JoinedIn (q ⁻¹' (j '' (𝓡∂ 2).boundary S)) x y) :
    ∃ w, IsWalk (fun x : segments q j κ => pathComponentIn (segments q j κ) x)
      (fun (l : StripLift q j κ δ) ε t => ⟨l.corner ε t, l.corner_mem hδ hκ ε t⟩) x w y := by
  let π : segments q j κ → Set X := fun x => pathComponentIn (segments q j κ) x
  let c : StripLift q j κ δ → Bool → Bool → segments q j κ := fun l ε t =>
    ⟨l.corner ε t, l.corner_mem hδ hκ ε t⟩
  obtain ⟨_, w, hw⟩ : ∃ (hy : y.1 ∈ segments q j κ) (w : _), IsWalk π c x w ⟨y, hy⟩ := by
    refine of_joinedIn (R := fun z => ∃ (hz : z ∈ segments q j κ) (w : _), IsWalk π c x w ⟨z, hz⟩)
      (preimage_mono (image_mono sdiff_subset)) (subset_closure_segments hq hj hδ hκ)
      (fun b hb => ?_) h x.2 y.2 ⟨x.2, [], rfl⟩
    rcases mem_segments_or hq hj κ δ hb with hb' | ⟨l, t, rfl⟩
    · obtain ⟨N, hN, h⟩ := exists_forall_joinedIn_segments hq hj hb'
      exact ⟨N, hN, fun z hz z' hz' ⟨_, w, hw⟩ =>
        ⟨hz'.2, w, hw.congr rfl (pathComponentIn_congr (h z' hz'.1 z hz.1))⟩⟩
    · refine ⟨(fun z : ↥(Ioo (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) => l.2.1 z) ''
        {z | z.1.2 ≠ bif t then 0 else 1}, mem_nhdsWithin_of_mem_nhds (((l.isOpenEmbedding hq hj
          hδ).isOpenMap _ (isOpen_ne_fun (by fun_prop) continuous_const)).mem_nhds ?_), ?_⟩
      · exact ⟨⟨(0, bif t then 1 else 0), by norm_num, by cases t <;> norm_num⟩,
          by cases t <;> simp, rfl⟩
      · rintro _ ⟨⟨z, hz, rfl⟩, hzs⟩ _ ⟨⟨z', hz', rfl⟩, hzs'⟩ ⟨_, w, hw⟩
        obtain ⟨ε, hε⟩ := l.exists_joinedIn_corner hδ hκ hj.injective t z.2 hz hzs
        obtain ⟨ε', hε'⟩ := l.exists_joinedIn_corner hδ hκ hj.injective t z'.2 hz' hzs'
        by_cases h : ε' = ε
        · subst h
          exact ⟨hzs', w, hw.congr rfl (pathComponentIn_congr (hε'.trans hε.symm))⟩
        · obtain rfl := Bool.eq_not_iff.2 h
          exact ⟨hzs', _, hw.trans (w' := [(l, ε, t)])
            ⟨pathComponentIn_congr hε.symm, pathComponentIn_congr hε'⟩⟩
  exact ⟨w, hw⟩

variable [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]

omit [Finite ι] [IsManifold (𝓡∂ 2) ∞ S] in
/-- The lifted arcs have two sides. -/
theorem hasSides (hmono : ∀ (l : StripLift q j κ δ) ε,
      ¬ JoinedIn (segments q j κ) (l.corner ε false) (l.corner ε true)) :
    HasSides (fun x : segments q j κ => pathComponentIn (segments q j κ) x)
      (fun x => connectedComponentIn (regions q j κ) x)
      (fun (l : StripLift q j κ δ) x => connectedComponentIn (l.2.1 '' ({0} ×ˢ Icc 0 1))ᶜ x)
      fun l ε t => ⟨l.corner ε t, l.corner_mem hδ hκ ε t⟩ := by
  have := hq.t2Space
  have hπ : ∀ x y : segments q j κ,
      pathComponentIn (segments q j κ) x.1 = pathComponentIn (segments q j κ) y.1 →
        JoinedIn (segments q j κ) x y := fun x y h => (h ▸ mem_pathComponentIn_self y.2 :)
  have hT : ∀ t : Bool, (bif t then 1 else 0 : ℝ) ∈ Icc (0 : ℝ) 1 := by rintro (_ | _) <;> norm_num
  have hside : ∀ (l : StripLift q j κ δ) t t',
      connectedComponentIn (l.2.1 '' ({0} ×ˢ Icc 0 1))ᶜ (l.corner true t) ≠
        connectedComponentIn (l.2.1 '' ({0} ×ˢ Icc 0 1))ᶜ (l.corner false t') := by
    intro l t t' h
    have h1 : ∀ ε t, l.corner ε t ∈ (l.2.1 '' ({0} ×ˢ Icc 0 1))ᶜ := by
      rintro ε t ⟨⟨_, u⟩, ⟨rfl, -⟩, hz⟩
      exact l.notMem_regions hj.injective u
        (hz ▸ segments_subset_regions (l.corner_mem hδ hκ ε t))
    exact notMem_of_strip (l.isOpenEmbedding hq hj hδ) isPreconnected_connectedComponentIn
      (fun u hu hz => absurd ⟨(0, u), ⟨rfl, hu⟩, rfl⟩ (connectedComponentIn_subset _ _ hz)) (hT t)
      (hT t') (mem_connectedComponentIn (h1 true t)) (h.ge (mem_connectedComponentIn (h1 false t')))
  refine ⟨fun x y h => ?_, fun l x y h => ?_, fun l m hlm ε t => ?_, fun l ε t t' => ?_,
    fun l ε t t' => ?_, fun l ε t => ?_⟩
  · exact connectedComponentIn_eq_of_joinedIn segments_subset_regions (hπ x y h)
  · refine connectedComponentIn_eq_of_subset ?_ (segments_subset_regions y.2) h
    rintro _ hz ⟨⟨_, u⟩, ⟨rfl, -⟩, rfl⟩
    exact l.notMem_regions hj.injective u hz
  · refine connectedComponentIn_eq_of_isPreconnected
      (Z := l.2.1 '' (Icc (-1 / 2) (1 / 2) ×ˢ {bif t then 1 else 0}))
      ((isPreconnected_Icc.prod isPreconnected_singleton).image _
        l.2.1.continuous.continuousOn) ?_ ⟨(_, _), ⟨?_, rfl⟩, rfl⟩ ⟨(_, _), ⟨?_, rfl⟩, rfl⟩
    · rintro _ ⟨⟨s, u⟩, ⟨hs, rfl⟩, rfl⟩ ⟨⟨_, u'⟩, ⟨rfl, hu'⟩, h⟩
      exact hlm (StripLift.eq_of_apply_eq hq hj hδ hκ ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩,
        hT t⟩ hu' h)
    all_goals cases ε <;> norm_num
  · exact l.connectedComponentIn_eq hδ hκ (by cases ε <;> norm_num) (by cases ε <;> norm_num) (hT t)
      (hT t')
  · cases ε
    exacts [(hside l t' t).symm, hside l t t']
  · cases t
    exacts [fun h => hmono l ε (hπ _ _ h), fun h => hmono l ε (hπ _ _ h).symm]

include hδ hκ

/-- **Segments of one region on one line of the boundary.** If no segment joins the two ends of an
arc on one side, two segments of one region on one line are the same. -/
theorem joinedIn_segments_of_joinedIn
    (hmono : ∀ i, ∀ s ∈ ({-1 / 2, 1 / 2} : Set ℝ),
      ¬ JoinedIn ((𝓡∂ 2).boundary S \ ⋃ i, range (κ i).arc.1)
        ((κ i).toFun (stripPoint δ (s, 0))) ((κ i).toFun (stripPoint δ (s, 1))))
    {x y : X} (hx : x ∈ segments q j κ) (hy : y ∈ segments q j κ)
    (hxy : connectedComponentIn (regions q j κ) x = connectedComponentIn (regions q j κ) y)
    (h : JoinedIn (q ⁻¹' (j '' (𝓡∂ 2).boundary S)) x y) : JoinedIn (segments q j κ) x y := by
  obtain ⟨w, hw⟩ := exists_isWalk hq hj hδ hκ (x := ⟨x, hx⟩) (y := ⟨y, hy⟩) h
  have h1 := (hasSides hq hj hδ hκ fun l ε h =>
    hmono l.1 _ (by cases ε <;> simp)
      (joinedIn_of_segments hq hj h (l.2.2 _) (l.2.2 _))).eq_of_region_eq hw hxy
  exact (h1 ▸ mem_pathComponentIn_self hy :)

/-- **Segments of two regions on two lines of the boundary.** If two lines run from one region to
another, they leave it at the ends of one arc. -/
theorem exists_joinedIn_corner_of_ne (hmono : ∀ (l : StripLift q j κ δ) ε,
      ¬ JoinedIn (segments q j κ) (l.corner ε false) (l.corner ε true))
    {x y x' y' : segments q j κ} (h : JoinedIn (q ⁻¹' (j '' (𝓡∂ 2).boundary S)) x x')
    (h' : JoinedIn (q ⁻¹' (j '' (𝓡∂ 2).boundary S)) y y')
    (hxy : connectedComponentIn (regions q j κ) x.1 = connectedComponentIn (regions q j κ) y)
    (hxy' : connectedComponentIn (regions q j κ) x'.1 = connectedComponentIn (regions q j κ) y')
    (hne : connectedComponentIn (regions q j κ) x.1 ≠ connectedComponentIn (regions q j κ) x') :
    ∃ (l : StripLift q j κ δ) (ε t t' : Bool), JoinedIn (segments q j κ) x (l.corner ε t) ∧
      JoinedIn (segments q j κ) y (l.corner ε t') := by
  obtain ⟨w, hw⟩ := exists_isWalk hq hj hδ hκ h
  obtain ⟨w', hw'⟩ := exists_isWalk hq hj hδ hκ h'
  obtain ⟨l, ε, t, t', h1, h2⟩ :=
    (hasSides hq hj hδ hκ hmono).exists_eq_of_region_ne hw hw' hxy hxy' hne
  exact ⟨l, ε, t, t', (h1 ▸ mem_pathComponentIn_self (l.corner_mem hδ hκ ε t) :),
    (h2 ▸ mem_pathComponentIn_self (l.corner_mem hδ hκ ε t') :)⟩

end StatementNotions.OpenModuli
