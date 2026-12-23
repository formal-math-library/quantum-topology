/-
The path-metric closure of the complement of a surface is the manifold cut along the surface.
-/
import Canon.Models.FurtherTheory.CutAlongSurface.PathClosure
import Canon.Lemmas.FurtherTheory.CutAlongSurface.SliceChart
import Canon.Lemmas.FurtherTheory.CutAlongSurface.Unique

/-!
# A manifold cut along a surface is a path-metric closure

Let `S` be a properly embedded surface of a compact metric 3-manifold `M`, and let points near each
other that are connected off `S` be joined off `S` by short paths, as in a Riemannian manifold.
Then the path-metric closure of `M ∖ S` is `M` cut along `S`.

## Main definition

* `FurtherTheory.HasShortPaths S`: the condition on the metric.

## Main result

* `FurtherTheory.PathClosure.isCutAlongSurface_toSpace`: the path-metric closure cuts along `S`.
-/

open Set Filter Topology unitInterval TopManifold Manifold3
open scoped ENNReal Uniformity

noncomputable section

namespace FurtherTheory

variable {M : Type*} [MetricSpace M] {S : Set M}
  {e : OpenPartialHomeomorph M (EuclideanHalfSpace 2 × ℝ)} {y : M}

/-- Near every point of the metric space, points that are connected off `S` are joined off `S` by
short paths. -/
def HasShortPaths (S : Set M) : Prop :=
  ∀ y : M, ∀ ε : ℝ≥0∞, 0 < ε → ∃ V ∈ 𝓝 y, ∀ C ⊆ V \ S, IsPreconnected C →
    ∀ p q : ↥Sᶜ, (p : M) ∈ C → (q : M) ∈ C → pathEDist S p q < ε

/-- A short path off `S` that begins near a point stays on one side of a slice chart there. -/
theorem IsSliceChart.exists_stays (he : IsSliceChart S e) (hy : y ∈ e.source) :
    ∃ ε : ℝ≥0∞, 0 < ε ∧ (∀ x, edist x y < ε → x ∈ e.source) ∧ ∀ p q : OffSurface S,
      edist p.val y < ε → edist p q < ε → p.val ∈ chartAbove e → q.val ∈ chartAbove e := by
  obtain ⟨ε, hε, hball⟩ := EMetric.mem_nhds_iff.1 (e.open_source.mem_nhds hy)
  refine ⟨ε / 2, ENNReal.half_pos hε.ne', fun x hx => hball (hx.trans_le ENNReal.half_le_self),
    fun p q hp hpq hpe => ?_⟩
  obtain ⟨c, hc⟩ : ∃ c : Path (⟨p.val, p.notMem⟩ : ↥Sᶜ) ⟨q.val, q.notMem⟩,
      eVariationOn (fun t => (c t : M)) univ < ε / 2 := iInf_lt_iff.1 hpq
  have hin : ∀ t, (c t : M) ∈ e.source := fun t => hball (by
    have h1 := eVariationOn.edist_le (fun t => (c t : M)) (mem_univ t) (mem_univ (0 : I))
    rw [c.source] at h1
    calc edist (c t : M) y ≤ edist (c t : M) p.val + edist p.val y := edist_triangle _ _ _
      _ < ε / 2 + ε / 2 := ENNReal.add_lt_add (h1.trans_lt hc) hp
      _ = ε := ENNReal.add_halves ε)
  have hcont : Continuous fun t => (e (c t)).2 := continuous_snd.comp
    (e.continuousOn.comp_continuous (continuous_subtype_val.comp c.continuous) hin)
  have hne : ∀ t, (e (c t)).2 ≠ 0 := fun t h => (c t).2 ((he _ (hin t)).2 h)
  have h0 : (c 0 : M) = p.val := congrArg Subtype.val c.source
  have h1 : (c 1 : M) = q.val := congrArg Subtype.val c.target
  rw [← h0] at hpe
  rw [← h1]
  refine ⟨hin 1, ?_⟩
  by_contra hq
  obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge (c := (0 : ℝ)) hcont
    ⟨1, not_lt.1 hq⟩ ⟨0, hpe.2.out.le⟩
  exact hne t ht

namespace PathClosure

/-- A point of the path-metric closure is above in a chart when the points of the complement near
it are. -/
def IsAbove (e : OpenPartialHomeomorph M (EuclideanHalfSpace 2 × ℝ)) (η : PathClosure S) : Prop :=
  ∀ᶠ p : OffSurface S in comap (↑) (𝓝 η), p.val ∈ chartAbove e

/-- Being above in a chart is an open condition. -/
theorem isOpen_isAbove : IsOpen {η : PathClosure S | IsAbove e η} := by
  refine isOpen_iff_mem_nhds.2 fun η hη => ?_
  obtain ⟨N, hN, hsub⟩ := mem_comap.1 hη
  filter_upwards [interior_mem_nhds.2 hN] with ζ hζ
  exact mem_comap.2 ⟨N, mem_interior_iff_mem_nhds.1 hζ, hsub⟩

/-- The points of the complement near a point of the closure form a proper filter. -/
theorem neBot_comap (η : PathClosure S) :
    (comap ((↑) : OffSurface S → PathClosure S) (𝓝 η)).NeBot :=
  UniformSpace.Completion.isDenseInducing_coe.comap_nhds_neBot η

/-- On the complement the map to the space is the inclusion. -/
theorem toSpace_coe (p : OffSurface S) : toSpace (p : PathClosure S) = p.val :=
  UniformSpace.Completion.extension_coe OffSurface.lipschitzWith_val.uniformContinuous p

variable [CompactSpace M]

/-- The map to the space is continuous. -/
theorem continuous_toSpace : Continuous (toSpace : PathClosure S → M) :=
  UniformSpace.Completion.continuous_extension

/-- The points of the complement near a point of the closure are near its image. -/
theorem tendsto_val (η : PathClosure S) :
    Tendsto (fun p : OffSurface S => p.val) (comap (↑) (𝓝 η)) (𝓝 (toSpace η)) :=
  ((continuous_toSpace.tendsto η).comp tendsto_comap).congr toSpace_coe

/-- A point of the closure over the domain of a slice chart is above in the chart or in the chart
with the other sign. -/
theorem isAbove_or_flip (he : IsSliceChart S e) {η : PathClosure S} (hη : toSpace η ∈ e.source) :
    IsAbove e η ∨ IsAbove (chartFlip e) η := by
  obtain ⟨ε, hε, hsrc, hstay⟩ := he.exists_stays hη
  obtain ⟨ε', hε', -, hstay'⟩ := he.flip.exists_stays hη
  have := neBot_comap η
  have hC : Cauchy (comap ((↑) : OffSurface S → PathClosure S) (𝓝 η)) :=
    (cauchy_nhds (a := η)).comap' (UniformSpace.Completion.comap_coe_eq_uniformity _).le
      (neBot_comap η)
  obtain ⟨T, hT, hTs⟩ := (EMetric.cauchy_iff.1 hC).2 (min ε ε') (lt_min hε hε')
  have hnear : ∀ᶠ p : OffSurface S in comap (↑) (𝓝 η),
      edist p.val (toSpace η) < min ε ε' :=
    (tendsto_val η).eventually (Metric.eball_mem_nhds _ (lt_min hε hε'))
  obtain ⟨p, hp, hpT⟩ := (hnear.and hT).exists
  have hps := hsrc _ (hp.trans_le (min_le_left _ _))
  rcases lt_or_gt_of_ne (fun h => p.notMem ((he _ hps).2 h) : (e p.val).2 ≠ 0) with h | h
  · exact Or.inr (mem_of_superset hT fun q hq => hstay' p q (hp.trans_le (min_le_right _ _))
      ((hTs p hpT q hq).trans_le (min_le_right _ _)) ⟨hps, by simpa using h⟩)
  · exact Or.inl (mem_of_superset hT fun q hq => hstay p q (hp.trans_le (min_le_left _ _))
      ((hTs p hpT q hq).trans_le (min_le_left _ _)) ⟨hps, h⟩)

section Lift

variable [Nonempty (OffSurface S)]

open Classical in
/-- The inclusion of the complement in the path-metric closure, with any values on the surface. -/
def lift (S : Set M) [Nonempty (OffSurface S)] (x : M) : PathClosure S :=
  if h : x ∉ S then (OffSurface.mk x h : OffSurface S) else (Classical.arbitrary (OffSurface S))

omit [CompactSpace M] in
/-- On the complement the lift is the inclusion. -/
theorem lift_val (p : OffSurface S) : lift S p.val = p := dif_pos p.notMem

/-- The limit of the points above in a chart near a given point. -/
def sideAt (S : Set M) [Nonempty (OffSurface S)]
    (e : OpenPartialHomeomorph M (EuclideanHalfSpace 2 × ℝ)) : M → PathClosure S :=
  extendFrom (chartAbove e) (lift S)

omit [CompactSpace M] in
/-- The points above in a slice chart near a given point are near each other in the path metric. -/
theorem exists_tendsto_lift (hS : HasShortPaths S) (he : IsSliceChart S e) (hy : y ∈ e.source)
    (h0 : 0 ≤ (e y).2) : ∃ η, Tendsto (lift S) (𝓝[chartAbove e] y) (𝓝 η) := by
  have hr : range (OffSurface.val : OffSurface S → M) ∈ 𝓝[chartAbove e] y :=
    mem_of_superset self_mem_nhdsWithin fun x hx => ⟨.mk x (he.notMem hx), rfl⟩
  have hne : (𝓝[chartAbove e] y).NeBot := nhdsWithin_neBot.2 fun O hO => by
    obtain ⟨C, ⟨x, hx⟩, -, hC, -⟩ := exists_isPreconnected_chartAbove hy h0 hO
    exact ⟨x, hC hx⟩
  have hF : Cauchy (comap (OffSurface.val : OffSurface S → M) (𝓝[chartAbove e] y)) := by
    refine EMetric.cauchy_iff.2 ⟨(hne.comap_of_range_mem hr).ne, fun ε hε => ?_⟩
    obtain ⟨V, hV, hVs⟩ := hS y ε hε
    obtain ⟨C, -, hCc, hCV, hC⟩ := exists_isPreconnected_chartAbove hy h0 hV
    exact ⟨_, preimage_mem_comap hC, fun p hp q hq =>
      hVs C (fun x hx => ⟨(hCV hx).1, he.notMem (hCV hx).2⟩) hCc p q hp hq⟩
  obtain ⟨η, hη⟩ := CompleteSpace.complete
    (hF.map (UniformSpace.Completion.uniformContinuous_coe (OffSurface S)))
  refine ⟨η, ?_⟩
  rw [← map_comap_of_mem hr, tendsto_map'_iff]
  exact Tendsto.congr (fun p => (lift_val p).symm) hη

omit [CompactSpace M] in
/-- The limit of the points above in a slice chart. -/
theorem tendsto_sideAt (hS : HasShortPaths S) (he : IsSliceChart S e) (hy : y ∈ e.source)
    (h0 : 0 ≤ (e y).2) : Tendsto (lift S) (𝓝[chartAbove e] y) (𝓝 (sideAt S e y)) :=
  tendsto_extendFrom (exists_tendsto_lift hS he hy h0)

/-- A point of the closure that is above in a chart is the limit of the points above near its
image. -/
theorem eq_sideAt (hS : HasShortPaths S) (he : IsSliceChart S e) {η : PathClosure S}
    (hη : toSpace η ∈ e.source) (ha : IsAbove e η) :
    0 ≤ (e (toSpace η)).2 ∧ η = sideAt S e (toSpace η) := by
  have := neBot_comap η
  have hT : Tendsto (fun p : OffSurface S => p.val) (comap (↑) (𝓝 η))
      (𝓝[chartAbove e] (toSpace η)) := tendsto_nhdsWithin_iff.2 ⟨tendsto_val η, ha⟩
  have h0 : 0 ≤ (e (toSpace η)).2 := ge_of_tendsto ((continuous_snd.continuousAt.tendsto.comp
    (e.continuousAt hη)).comp (tendsto_val η)) (ha.mono fun p hp => hp.2.out.le)
  exact ⟨h0, tendsto_nhds_unique tendsto_comap
    (((tendsto_sideAt hS he hη h0).comp hT).congr lift_val)⟩

/-- The limit of the points above in a slice chart lies over the given point and is above. -/
theorem sideAt_spec (hS : HasShortPaths S) (he : IsSliceChart S e) (hy : y ∈ e.source)
    (h0 : 0 ≤ (e y).2) : toSpace (sideAt S e y) = y ∧ IsAbove e (sideAt S e y) := by
  have hr : range (OffSurface.val : OffSurface S → M) ∈ 𝓝[chartAbove e] y :=
    mem_of_superset self_mem_nhdsWithin fun x hx => ⟨.mk x (he.notMem hx), rfl⟩
  have hne : (𝓝[chartAbove e] y).NeBot := nhdsWithin_neBot.2 fun O hO => by
    obtain ⟨C, ⟨x, hx⟩, -, hC, -⟩ := exists_isPreconnected_chartAbove hy h0 hO
    exact ⟨x, hC hx⟩
  have hG := hne.comap_of_range_mem hr
  have hT : Tendsto ((↑) : OffSurface S → PathClosure S)
      (comap (OffSurface.val : OffSurface S → M) (𝓝[chartAbove e] y)) (𝓝 (sideAt S e y)) :=
    ((tendsto_sideAt hS he hy h0).comp tendsto_comap).congr lift_val
  have hval : toSpace (sideAt S e y) = y := tendsto_nhds_unique
    (((continuous_toSpace.tendsto _).comp hT).congr toSpace_coe)
    (tendsto_comap.mono_right nhdsWithin_le_nhds)
  refine ⟨hval, (isAbove_or_flip he (hval.symm ▸ hy)).resolve_right fun h => ?_⟩
  obtain ⟨p, hp, hp'⟩ := Filter.nonempty_of_mem (inter_mem (tendsto_iff_comap.1 hT h)
    (preimage_mem_comap (m := (OffSurface.val : OffSurface S → M))
      (self_mem_nhdsWithin (a := y) (s := chartAbove e))))
  have h1 : 0 < (chartFlip e p.val).2 := hp.2
  have h2 : 0 < (e p.val).2 := hp'.2
  rw [chartFlip_apply_snd] at h1
  linarith

omit [CompactSpace M] in
/-- The limit of the points above depends continuously on the point. -/
theorem continuousOn_sideAt (hS : HasShortPaths S) (he : IsSliceChart S e) :
    ContinuousOn (sideAt S e) (e.source ∩ e ⁻¹' {z | 0 ≤ z.2}) :=
  continuousOn_extendFrom (fun y hy => mem_closure_iff_nhdsWithin_neBot.2 <|
    nhdsWithin_neBot.2 fun O hO => by
      obtain ⟨C, ⟨x, hx⟩, -, hC, -⟩ := exists_isPreconnected_chartAbove hy.1 hy.2 hO
      exact ⟨x, hC hx⟩) fun y hy => exists_tendsto_lift hS he hy.1 hy.2

/-- The part of the path-metric closure above a slice chart has a chart to the product of the closed
half-plane with the closed half-line. -/
theorem exists_quadrantChart (hS : HasShortPaths S) (he : IsSliceChart S e) :
    ∃ Ψ : OpenPartialHomeomorph (PathClosure S) (EuclideanHalfSpace 2 × EuclideanHalfSpace 1),
      Ψ.source = toSpace ⁻¹' e.source ∩ {ζ | IsAbove e ζ} ∧
        ∀ ζ ∈ Ψ.source, (Ψ ζ).1 = (e (toSpace ζ)).1 ∧ (Ψ ζ).2.1 0 = (e (toSpace ζ)).2 := by
  let g : EuclideanHalfSpace 2 × EuclideanHalfSpace 1 → EuclideanHalfSpace 2 × ℝ :=
    fun w => (w.1, w.2.1 0)
  have hg : Continuous g := by fun_prop
  let f : EuclideanHalfSpace 2 × ℝ → EuclideanHalfSpace 2 × EuclideanHalfSpace 1 :=
    fun z => (z.1, ⟨realEuclidean (max z.2 0), le_max_right _ _⟩)
  have hf : Continuous f := continuous_fst.prodMk ((realEuclidean.continuous.comp
    (continuous_snd.max continuous_const)).subtype_mk _)
  have hgf : ∀ z, 0 ≤ z.2 → g (f z) = z := fun z hz => Prod.ext rfl (max_eq_left hz)
  have hfg : ∀ w, f (g w) = w := fun w => Prod.ext rfl (Subtype.ext (by
    show realEuclidean (max (w.2.1 0) 0) = w.2.1
    rw [max_eq_left w.2.2]
    exact realEuclidean.apply_symm_apply _))
  have h0 : ∀ w, 0 ≤ (g w).2 := fun w => w.2.2
  have hmem : ∀ w, g w ∈ e.target → e.symm (g w) ∈ e.source ∩ e ⁻¹' {z | 0 ≤ z.2} := fun w hw =>
    ⟨e.map_target hw, by rw [mem_preimage, e.right_inv hw]; exact h0 w⟩
  refine ⟨{
    toFun := fun ζ => f (e (toSpace ζ))
    invFun := fun w => sideAt S e (e.symm (g w))
    source := toSpace ⁻¹' e.source ∩ {ζ | IsAbove e ζ}
    target := g ⁻¹' e.target
    map_source' := fun ζ hζ => by
      rw [mem_preimage, hgf _ (eq_sideAt hS he hζ.1 hζ.2).1]
      exact e.map_source hζ.1
    map_target' := fun w hw => by
      obtain ⟨h1, h2⟩ := sideAt_spec hS he (hmem w hw).1 (hmem w hw).2
      exact ⟨by rw [mem_preimage, h1]; exact (hmem w hw).1, h2⟩
    left_inv' := fun ζ hζ => by
      obtain ⟨h1, h2⟩ := eq_sideAt hS he hζ.1 hζ.2
      rw [hgf _ h1, e.left_inv hζ.1]
      exact h2.symm
    right_inv' := fun w hw => by
      rw [(sideAt_spec hS he (hmem w hw).1 (hmem w hw).2).1, e.right_inv hw, hfg]
    open_source := (e.open_source.preimage continuous_toSpace).inter isOpen_isAbove
    open_target := e.open_target.preimage hg
    continuousOn_toFun := hf.comp_continuousOn (e.continuousOn.comp continuous_toSpace.continuousOn
      fun ζ hζ => hζ.1)
    continuousOn_invFun := (continuousOn_sideAt hS he).comp (e.continuousOn_symm.comp
      hg.continuousOn fun w hw => hw) hmem }, rfl, fun ζ hζ => ⟨rfl, max_eq_left ?_⟩⟩
  exact (eq_sideAt hS he hζ.1 hζ.2).1

end Lift

omit [CompactSpace M] in
/-- Near every point finitely many points of the complement are as near as one wishes, in the path
metric, to all others. -/
theorem exists_finite_near (hS : HasShortPaths S) (he : IsSliceChart S e) (hy : y ∈ e.source)
    {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ W ∈ 𝓝 y, ∃ T : Set (OffSurface S), T.Finite ∧
      ∀ p : OffSurface S, p.val ∈ W → p.val ∈ chartAbove e → ∃ q ∈ T, edist p q < ε := by
  rcases le_or_gt 0 (e y).2 with h0 | h0
  · obtain ⟨V, hV, hVs⟩ := hS y ε hε
    obtain ⟨C, ⟨x, hx⟩, hCc, hCV, hC⟩ := exists_isPreconnected_chartAbove hy h0 hV
    obtain ⟨W, hW, hyW, hWC⟩ := mem_nhdsWithin.1 hC
    exact ⟨W, hW.mem_nhds hyW, {.mk x (he.notMem (hCV hx).2)}, finite_singleton _,
      fun p hp hpe => ⟨_, rfl, hVs C (fun x hx => ⟨(hCV hx).1, he.notMem (hCV hx).2⟩) hCc p _
        (hWC ⟨hp, hpe⟩) hx⟩⟩
  · exact ⟨e.source ∩ e ⁻¹' {z | z.2 < 0}, (e.isOpen_inter_preimage
      (isOpen_lt continuous_snd continuous_const)).mem_nhds ⟨hy, h0⟩, ∅, finite_empty,
      fun p hp hpe => (lt_asymm (show (e p.val).2 < 0 from hp.2) hpe.2).elim⟩

/-- The path-metric closure is compact. -/
theorem compactSpace (hS : HasShortPaths S)
    (hch : ∀ y : M, ∃ e, IsSliceChart S e ∧ y ∈ e.source) : CompactSpace (PathClosure S) := by
  have htb : TotallyBounded (univ : Set (OffSurface S)) := by
    refine EMetric.totallyBounded_iff.2 fun ε hε => ?_
    have hloc : ∀ y : M, ∃ W ∈ 𝓝 y, ∃ T : Set (OffSurface S), T.Finite ∧
        ∀ p : OffSurface S, p.val ∈ W → ∃ q ∈ T, edist p q < ε := fun y => by
      obtain ⟨e, he, hy⟩ := hch y
      obtain ⟨W, hW, T, hT, h⟩ := exists_finite_near hS he hy hε
      obtain ⟨W', hW', T', hT', h'⟩ := exists_finite_near hS he.flip hy hε
      refine ⟨e.source ∩ (W ∩ W'), inter_mem (e.open_source.mem_nhds hy) (inter_mem hW hW'),
        T ∪ T', hT.union hT', fun p hp => ?_⟩
      rcases lt_or_gt_of_ne (fun h => p.notMem ((he _ hp.1).2 h) : (e p.val).2 ≠ 0) with h0 | h0
      · obtain ⟨q, hq, hpq⟩ := h' p hp.2.2 ⟨hp.1, by simpa using h0⟩
        exact ⟨q, Or.inr hq, hpq⟩
      · obtain ⟨q, hq, hpq⟩ := h p hp.2.1 ⟨hp.1, h0⟩
        exact ⟨q, Or.inl hq, hpq⟩
    choose W hW T hT h using hloc
    obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover W fun y _ => hW y
    refine ⟨⋃ y ∈ t, T y, t.finite_toSet.biUnion fun y _ => hT y, fun p _ => ?_⟩
    obtain ⟨y, hyt, hpy⟩ := mem_iUnion₂.1 (ht (mem_univ p.val))
    obtain ⟨q, hq, hpq⟩ := h y p hpy
    exact mem_iUnion₂.2 ⟨q, mem_iUnion₂.2 ⟨y, hyt, hq⟩, hpq⟩
  have hu := (htb.image (UniformSpace.Completion.uniformContinuous_coe (OffSurface S))).closure
  rw [image_univ, UniformSpace.Completion.denseRange_coe.closure_range] at hu
  exact ⟨isCompact_iff_totallyBounded_isComplete.2 ⟨hu, isClosed_univ.isComplete⟩⟩

/-- **The path-metric closure of the complement of a surface is the manifold cut along it.** -/
theorem isCutAlongSurface_toSpace (hS : HasShortPaths S)
    (hch : ∀ y : M, ∃ e, IsSliceChart S e ∧ y ∈ e.source) :
    IsCutAlongSurface S (toSpace : PathClosure S → M) := by
  have hK := compactSpace hS hch
  rcases isEmpty_or_nonempty M with hM | ⟨⟨y₀⟩⟩
  · have hE : IsEmpty (PathClosure S) := ⟨fun η => hM.false (toSpace η)⟩
    exact ⟨hK, ⟨inferInstance, inferInstance, fun η => hE.elim η⟩, continuous_toSpace,
      fun y => hM.elim y, fun η => hE.elim η, fun η => hE.elim η, fun y => hM.elim y,
      fun η => hE.elim η⟩
  have hne : Nonempty (OffSurface S) := by
    obtain ⟨e, he, hy⟩ := hch y₀
    rcases le_total 0 (e y₀).2 with h0 | h0
    · obtain ⟨C, ⟨x, hx⟩, -, hC, -⟩ := exists_isPreconnected_chartAbove hy h0 univ_mem
      exact ⟨.mk x (he.notMem (hC hx).2)⟩
    · obtain ⟨C, ⟨x, hx⟩, -, hC, -⟩ := exists_isPreconnected_chartAbove (e := chartFlip e) hy
        (by simpa using h0) univ_mem
      exact ⟨.mk x (he.flip.notMem (hC hx).2)⟩
  -- a slice chart in which a given point of the closure is above
  have hab : ∀ η : PathClosure S, ∃ e, IsSliceChart S e ∧ toSpace η ∈ e.source ∧ IsAbove e η :=
    fun η => by
      obtain ⟨e, he, hy⟩ := hch (toSpace η)
      rcases isAbove_or_flip he hy with h | h
      exacts [⟨e, he, hy, h⟩, ⟨_, he.flip, hy, h⟩]
  -- a chart of the closure, folded out from the corner
  have hchart : ∀ η : PathClosure S, ∃ Φ : OpenPartialHomeomorph (PathClosure S)
      (EuclideanHalfSpace 3), η ∈ Φ.source ∧ (toSpace η ∈ S → (Φ η).1 0 = 0) := fun η => by
    obtain ⟨e, he, hη, ha⟩ := hab η
    obtain ⟨Ψ, hΨ, hΨe⟩ := exists_quadrantChart hS he
    have hs : η ∈ Ψ.source := hΨ ▸ ⟨hη, ha⟩
    obtain ⟨Θ, hΘ, hΘ0⟩ := exists_chart_prod_of_halfSpace_charts
      (OpenPartialHomeomorph.refl (EuclideanHalfSpace 2)) (mem_univ (Ψ η).1)
      (OpenPartialHomeomorph.refl (EuclideanHalfSpace 1)) (mem_univ (Ψ η).2)
    exact ⟨Ψ.trans Θ, ⟨hs, hΘ⟩, fun h => hΘ0.2 (Or.inr ((hΨe η hs).2.trans ((he _ hη).1 h)))⟩
  refine ⟨hK, isTopologicalManifold_of_compactSpace fun η => (hchart η).imp fun _ h => h.1,
    continuous_toSpace, fun y => ?_, fun η hη ζ hζ h => ?_, fun η hη => ?_, fun y hy => ?_,
    fun η => ?_⟩
  · obtain ⟨e, he, hy⟩ := hch y
    rcases le_total 0 (e y).2 with h0 | h0
    · exact ⟨_, (sideAt_spec hS he hy h0).1⟩
    · exact ⟨_, (sideAt_spec hS he.flip hy (by simpa using h0)).1⟩
  · obtain ⟨e, he, hηe, ha⟩ := hab η
    have h0 : 0 < (e (toSpace η)).2 := lt_of_le_of_ne (eq_sideAt hS he hηe ha).1
      fun h' => hη ((he _ hηe).2 h'.symm)
    have hζe : toSpace ζ ∈ e.source := h ▸ hηe
    rcases isAbove_or_flip he hζe with h' | h'
    · rw [(eq_sideAt hS he hηe ha).2, (eq_sideAt hS he hζe h').2, h]
    · have := (eq_sideAt hS he.flip hζe h').1
      rw [chartFlip_apply_snd, ← h] at this
      linarith
  · obtain ⟨Φ, hΦ, hΦ0⟩ := hchart η
    exact ⟨Φ, hΦ, hΦ0 hη⟩
  · obtain ⟨e, he, hye⟩ := hch y
    have h0 := (he y hye).1 hy
    obtain ⟨h1, h2⟩ := sideAt_spec hS he hye h0.ge
    obtain ⟨h3, h4⟩ := sideAt_spec hS he.flip hye (by simp [h0])
    refine ncard_eq_two.2 ⟨sideAt S e y, sideAt S (chartFlip e) y, fun h => ?_, ?_⟩
    · have := neBot_comap (sideAt S e y)
      obtain ⟨p, hp, hp'⟩ := (h2.and (h ▸ h4)).exists
      have h5 : 0 < (e p.val).2 := hp.2
      have h6 : 0 < (chartFlip e p.val).2 := hp'.2
      rw [chartFlip_apply_snd] at h6
      linarith
    · ext η
      constructor
      · rintro (rfl : toSpace η = y)
        rcases isAbove_or_flip he hye with h | h
        · exact Or.inl (eq_sideAt hS he hye h).2
        · exact Or.inr (eq_sideAt hS he.flip hye h).2
      · rintro (rfl | rfl)
        exacts [h1, h3]
  · obtain ⟨e, he, hη, ha⟩ := hab η
    refine ⟨toSpace ⁻¹' e.source ∩ {ζ | IsAbove e ζ}, ((e.open_source.preimage
      continuous_toSpace).inter isOpen_isAbove).mem_nhds ⟨hη, ha⟩, fun ζ hζ ξ hξ h => ?_⟩
    rw [(eq_sideAt hS he hζ.1 hζ.2).2, (eq_sideAt hS he hξ.1 hξ.2).2, h]

/-- **Cutting along a surface is taking the path-metric closure**: the maps that cut along `S` are
the map of the path-metric closure of the complement of `S`, up to a homeomorphism over `M`. -/
theorem isCutAlongSurface_iff (hS : HasShortPaths S)
    (hch : ∀ y : M, ∃ e, IsSliceChart S e ∧ y ∈ e.source) {X : Type*} [TopologicalSpace X]
    {π : X → M} :
    IsCutAlongSurface S π ↔ ∃ h : X ≃ₜ PathClosure S, ∀ x, toSpace (h x) = π x :=
  have hc := isCutAlongSurface_toSpace hS hch
  ⟨fun h => (h.existsUnique_homeomorph hc).exists, fun ⟨h, hh⟩ => hc.of_homeomorph_over h hh⟩

end PathClosure

/-- The fibres of a map which cuts along a surface are finite. -/
theorem finite_fibre {X : Type*} [TopologicalSpace X] {π : X → M}
    (hπ : IsCutAlongSurface S π) (y : M) : (π ⁻¹' {y}).Finite := by
  obtain ⟨-, -, -, -, hinj, -, htwo, -⟩ := hπ
  by_cases hy : y ∈ S
  · exact finite_of_ncard_ne_zero (by rw [htwo y hy]; exact two_ne_zero)
  · refine Set.Subsingleton.finite fun a ha b hb => ?_
    have ha' : π a = y := ha
    have hb' : π b = y := hb
    exact hinj (fun h => hy (ha' ▸ h)) (fun h => hy (hb' ▸ h)) (ha'.trans hb'.symm)

/-- The part over a connected subset off the surface is connected in a cut manifold. -/
theorem isPreconnected_preimage {X : Type*} [TopologicalSpace X] {π : X → M}
    (hπ : IsCutAlongSurface S π) {C : Set M} (hC : IsPreconnected C) (hCS : C ⊆ Sᶜ) :
    IsPreconnected (π ⁻¹' C) := by
  obtain ⟨hK, -, hc, hs, hinj, -, -, -⟩ := hπ
  have h := ((IsInducing.subtypeVal.isPreconnected_image (s := (Subtype.val ⁻¹' C : Set ↥Sᶜ))).1 (by
    rwa [Subtype.image_preimage_coe, inter_eq_right.2 hCS])).preimage_of_isClosedMap
    (f := Sᶜ.restrictPreimage π) (fun x y hxy => Subtype.ext (hinj x.2 y.2
      (congrArg Subtype.val hxy))) (hc.isClosedMap.restrictPreimage _) fun y _ => by
      obtain ⟨x, hx⟩ := hs y
      exact ⟨⟨x, show π x ∈ Sᶜ from hx ▸ y.2⟩, Subtype.ext hx⟩
  convert h.image Subtype.val continuous_subtype_val.continuousOn using 1
  ext x
  exact ⟨fun hx => ⟨⟨x, hCS hx⟩, hx, rfl⟩, fun ⟨z, hz, hzx⟩ => hzx ▸ hz⟩

/-- The short paths may be sought in a manifold that is cut along the surface: it suffices that any
two points of it near a given one lie over points which short paths join off the surface. -/
theorem hasShortPaths_of_isCutAlongSurface {X : Type*} [TopologicalSpace X] {π : X → M}
    (hπ : IsCutAlongSurface S π) (h : ∀ x : X, ∀ ε : ℝ≥0∞, 0 < ε → ∃ U ∈ 𝓝 x, ∀ a ∈ U, ∀ b ∈ U,
      ∀ (ha : π a ∉ S) (hb : π b ∉ S), pathEDist S ⟨π a, ha⟩ ⟨π b, hb⟩ < ε) :
    HasShortPaths S := by
  have hK := hπ.1
  have := hπ.2.1.t2Space
  intro y ε hε
  choose U hU hUs using fun x => h x ε hε
  obtain ⟨T, hT, hTd⟩ := (finite_fibre hπ y).t2_separation
  let V : X → Set X := fun x => T x ∩ interior (U x)
  have hV : ∀ x, IsOpen (V x) := fun x => (hT x).2.inter isOpen_interior
  let W : Set X := ⋃ x ∈ π ⁻¹' {y}, V x
  have hW : IsOpen W := isOpen_biUnion fun x _ => hV x
  refine ⟨(π '' Wᶜ)ᶜ, (hπ.2.2.1.isClosedMap _ hW.isClosed_compl).isOpen_compl.mem_nhds ?_, ?_⟩
  · rintro ⟨x, hx, hxy⟩
    exact hx (mem_biUnion (show x ∈ π ⁻¹' {y} from hxy)
      ⟨(hT x).1, mem_interior_iff_mem_nhds.2 (hU x)⟩)
  · intro C hC hCc p q hp hq
    have hsub : π ⁻¹' C ⊆ W := fun x hx => by
      by_contra hxW
      exact (hC hx).1 ⟨x, hxW, rfl⟩
    obtain ⟨a, ha⟩ := hπ.2.2.2.1 p
    obtain ⟨b, hb⟩ := hπ.2.2.2.1 q
    have haC : a ∈ π ⁻¹' C := by rwa [mem_preimage, ha]
    have hbC : b ∈ π ⁻¹' C := by rwa [mem_preimage, hb]
    obtain ⟨x, hx, hax⟩ := mem_iUnion₂.1 (hsub haC)
    have hone : π ⁻¹' C ⊆ V x := by
      refine IsPreconnected.subset_left_of_subset_union (hV x)
        (isOpen_biUnion fun z (_ : z ∈ π ⁻¹' {y} \ {x}) => hV z) ?_ (fun z hz => ?_) ⟨a, haC, hax⟩
        (isPreconnected_preimage hπ hCc fun z hz => (hC hz).2)
      · refine disjoint_iUnion₂_right.2 fun z hz => ?_
        exact (hTd hx hz.1 fun h => hz.2 h.symm).mono inter_subset_left inter_subset_left
      · obtain ⟨w, hw, hzw⟩ := mem_iUnion₂.1 (hsub hz)
        by_cases hwx : w = x
        · exact Or.inl (hwx ▸ hzw)
        · exact Or.inr (mem_biUnion (show w ∈ π ⁻¹' {y} \ {x} from ⟨hw, hwx⟩) hzw)
    have := hUs x a (interior_subset hax.2) b (interior_subset (hone hbC).2) (ha ▸ p.2) (hb ▸ q.2)
    simpa only [ha, hb] using this

end FurtherTheory
