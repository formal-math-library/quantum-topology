/-
The layout of a closed region bounded by added curves, and the domains of index one next to it.
-/
import Canon.Lemmas.FloerAnalysis.NICE.ModelEmbedded
import Canon.Lemmas.Sutured.Decomposition.DiscSplit
import Canon.Lemmas.Sutured.Decomposition.Refinement

/-!
# Regions bounded by added curves

Let a refinement of a curve pair bound a closed region: the frontier of the region runs along
added curves, none of which enters its interior, and added curves of the two families cross at
marked corners only.  Read on the darts of the refined pair this is a `Sutured.SurfaceLayout`.
So a domain of index one between tuples outside the region has all its coefficients inside on one
side: for a colour `e` it does not jump along the circles of the other colour inside the region
and it is zero at the boundary of the region along added curves of colour `e`.

## Main definitions and results

* `FloerAnalysis.Cells.CurvePair.Refinement.IsBounded`: the hypotheses on the region.
* `FloerAnalysis.Cells.CurvePair.Refinement.IsBounded.layout`: the layout on darts.
* `FloerAnalysis.Cells.CurvePair.Refinement.IsBounded.isPart_restrict`: one side takes all.
* `FloerAnalysis.Cells.CurvePair.Refinement.IsBounded.apply_eq_zero_of_free`,
  `FloerAnalysis.Cells.CurvePair.Refinement.IsBounded.exists_value_near`: the two conditions read
  on the surface.
-/

noncomputable section

open Set Filter Topology HeegaardFloer HeegaardFloer.CurveFamily
open scoped Manifold Real

namespace FloerAnalysis.Cells.CurvePair

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d n : ℕ}
  {P : CurvePair S n}

/-- A point of a curve with a crossing that is none itself lies on the edge of a dart. -/
theorem exists_covers {c : Bool} {i : Fin n} {θ φ : ℝ} (hθ : P.path c i θ ∉ P.crossings)
    (hφ : P.path c i φ ∈ P.crossings) (v : Bool) : ∃ e, P.Covers e c i θ v := by
  obtain ⟨hu, hmem, hno⟩ := P.gap_spec (θ := θ) (!v) hφ
  set u := P.gap c i θ (!v)
  set e := P.endAt c i (θ + sgn (!v) * u) v hmem
  obtain ⟨hc, hv, hi, he⟩ := P.endAt_spec c i _ v hmem
  have hback : ∀ w, P.path (P.family e) (P.curveIndex e)
      (P.angleOf e + sgn (P.forward e) * w) = P.path c i (θ + sgn (!v) * (u - w)) := fun w => by
    rw [hc, hv, hi]
    refine P.path_congr ?_
    rw [Circle.exp_add, he, ← Circle.exp_add, sgn_not]
    congr 1
    ring
  have hlt : u < P.len e := by
    by_contra hle
    obtain ⟨hl, hlm, -⟩ := P.len_spec e
    rw [farAngle, hback] at hlm
    rcases (not_lt.1 hle).eq_or_lt with h | h
    · rw [h, sub_self, mul_zero, add_zero] at hlm
      exact hθ hlm
    · exact hno (u - P.len e) ⟨sub_pos.2 h, by linarith⟩ hlm
  refine ⟨e, hc, hv, hi, u, ⟨hu, hlt⟩, ?_⟩
  rw [Circle.exp_add, he, ← Circle.exp_add, sgn_not]
  congr 1
  ring

/-- The corner before a dart at its crossing has the region of the other end of its edge. -/
theorem cornerRegion_sub_one (e : P.Dart) :
    P.cornerRegion (e.1, e.2 - 1) = P.cornerRegion (P.flipDart e) := by
  rw [← P.cornerRegion_next (P.flipDart e), P.dartMap_next, P.flipDart_flipDart]

/-- Near a point of an edge the points off the curves lie in the regions beside the edge. -/
theorem Covers.eventually_regionOf_eq {e : P.Dart} {c : Bool} {i : Fin n} {θ : ℝ} {v : Bool}
    (h : P.Covers e c i θ v) (hθ : P.path c i θ ∉ P.crossings) :
    ∀ᶠ q in 𝓝 (P.path c i θ), q ∈ P.off →
      P.regionOf q = P.cornerRegion e ∨ P.regionOf q = P.cornerRegion (P.flipDart e) := by
  obtain ⟨T⟩ := P.nonempty_star (y := P.path c i θ) (by
    cases c
    exacts [Or.inl (P.path_mem_union _ _ _), Or.inr (P.path_mem_union _ _ _)])
  filter_upwards [T.chart.open_source.mem_nhds T.mem_source] with q hq hqo
  have hz : T.chart q ∈ Metric.ball (0 : ℂ) 1 := T.target_eq ▸ T.chart.map_source hq
  obtain ⟨p, hp, hzp⟩ := (T.mem_off_iff _ hz).1 (by rwa [T.chart.left_inv hq])
  obtain ⟨c', i', θ', v', hθ', -, hev⟩ := T.side_of_not_crossing hθ p hp
  have hside : P.side c' i' θ' v' = P.regionOf q := by
    refine P.side_eq ((T.convex_fst p hp).isPreconnected.image _
      (T.chart.continuousOn_symm.mono fun w hw => T.mem_target (T.subset_ball p hp hw))) ?_
      ⟨_, hzp, T.chart.left_inv hq⟩ hev
    rintro _ ⟨w, hw, rfl⟩
    exact (T.mem_off_iff w (T.subset_ball p hp hw)).2 ⟨p, hp, hw⟩
  obtain rfl : c' = c := by
    by_contra hne
    exact hθ (P.path_mem_crossings_iff.2
      (Bool.eq_not.2 hne ▸ hθ' ▸ P.path_mem_union c' i' θ'))
  obtain ⟨rfl, hexp⟩ := P.eq_of_path_eq hθ'
  have h' : P.Covers e c' i' θ' v := by
    obtain ⟨a, b, g, w, hw, hw'⟩ := h
    exact ⟨a, b, g, w, hw, hw'.trans hexp.symm⟩
  by_cases hv : v' = v
  · subst hv
    exact Or.inl (hside.symm.trans h'.side_eq)
  · obtain rfl : v' = !v := Bool.eq_not.2 hv
    exact Or.inr (hside.symm.trans h'.flip.side_eq)

/-- Arbitrarily near a point of an edge there are points of the region of the corner beside it. -/
theorem Covers.frequently_mem_cornerRegion {e : P.Dart} {c : Bool} {i : Fin n} {θ : ℝ}
    {v : Bool} (h : P.Covers e c i θ v) :
    ∃ᶠ q in 𝓝 (P.path c i θ), q ∈ P.cornerRegion e := by
  have hk : P.cornerPoint e ∈ P.side c i θ v :=
    h.side_eq ▸ mem_connectedComponentIn (P.cornerPoint_mem_off e)
  exact (P.tendsto_sidePoint c i θ v).frequently hk.2.frequently

namespace Refinement

variable {P₀ : CurvePair S d} {W Reg : Set S} {R : Refinement P₀ P W}

/-- The region `Reg` is bounded by added curves of `R`. -/
structure IsBounded (R : Refinement P₀ P W) (Reg : Set S) : Prop where
  /-- The region is closed. -/
  isClosed : IsClosed Reg
  /-- The region has no thin parts. -/
  subset_closure_interior : Reg ⊆ closure (interior Reg)
  /-- The frontier runs along added curves. -/
  frontier_added : ∀ q ∈ frontier Reg, ∃ c, q ∈ P.union c ∧ q ∉ P₀.union c
  /-- The curves inside are old. -/
  interior_old : ∀ q ∈ interior Reg, ∀ c, q ∈ P.union c → q ∈ P₀.union c
  /-- Added curves cross at marked corners only. -/
  marked_of_crossing : ∀ e : P.Dart, (∀ c, (e.1 : S) ∉ P₀.union c) → P.IsMarked W e
  /-- Every curve has a crossing. -/
  exists_crossing : ∀ c i, ∃ φ, P.path c i φ ∈ P.crossings

namespace IsBounded

variable (hR : R.IsBounded Reg)
include hR

/-- A region of the refined pair is in the region or outside. -/
theorem mem_iff_of_mem_regionOf {q r : S} (hq : q ∈ P.off) (hr : r ∈ P.regionOf q) :
    r ∈ Reg ↔ q ∈ Reg := by
  have hsub : P.regionOf q ⊆ interior Reg ∪ Regᶜ := fun s hs => by
    by_cases hs' : s ∈ Reg
    · refine Or.inl (by_contra fun hi => ?_)
      obtain ⟨c, hc, -⟩ := hR.frontier_added s ⟨subset_closure hs', hi⟩
      exact P.mem_off_iff.1 (connectedComponentIn_subset _ _ hs) c hc
    · exact Or.inr hs'
  have hq' : q ∈ P.regionOf q := mem_connectedComponentIn hq
  rcases (isPreconnected_connectedComponentIn : IsPreconnected (P.regionOf q)).subset_or_subset
      isOpen_interior hR.isClosed.isOpen_compl
      (Set.disjoint_left.2 fun s hs hs' => hs' (interior_subset hs)) hsub with h | h
  · exact iff_of_true (interior_subset (h hr)) (interior_subset (h hq'))
  · exact iff_of_false (h hr) (h hq')

/-- Corners of one region are inside together. -/
theorem mem_iff_of_cornerRegion_eq {e k : P.Dart} (h : P.cornerRegion k = P.cornerRegion e) :
    P.cornerPoint k ∈ Reg ↔ P.cornerPoint e ∈ Reg :=
  hR.mem_iff_of_mem_regionOf (P.cornerPoint_mem_off e) (P.cornerPoint_mem_regionOf_iff.2 h)

/-- A corner beside an edge with a point off the closed region is outside. -/
theorem not_mem_of_covers {e : P.Dart} {c : Bool} {i : Fin n} {θ : ℝ} {v : Bool}
    (h : P.Covers e c i θ v) (hθ : P.path c i θ ∉ Reg) : P.cornerPoint e ∉ Reg := fun hin => by
  obtain ⟨q, hq, hq'⟩ :=
    (h.frequently_mem_cornerRegion.and_eventually
      (hR.isClosed.isOpen_compl.mem_nhds hθ)).exists
  exact hq' ((hR.mem_iff_of_mem_regionOf (P.cornerPoint_mem_off e) hq).2 hin)

/-- A corner beside an edge with a point in the interior of the region is inside. -/
theorem mem_of_covers {e : P.Dart} {c : Bool} {i : Fin n} {θ : ℝ} {v : Bool}
    (h : P.Covers e c i θ v) (hθ : P.path c i θ ∈ interior Reg) : P.cornerPoint e ∈ Reg := by
  obtain ⟨q, hq, hq'⟩ :=
    (h.frequently_mem_cornerRegion.and_eventually (isOpen_interior.mem_nhds hθ)).exists
  exact (hR.mem_iff_of_mem_regionOf (P.cornerPoint_mem_off e) hq).1 (interior_subset hq')

/-- The boundary between inside and outside runs along added curves. -/
theorem isExtra_of_border {e : P.Dart} (hin : P.cornerPoint e ∈ Reg)
    (hout : P.cornerPoint (P.flipDart e) ∉ Reg) : R.IsExtra e := by
  have hl := (P.len_spec e).1
  set θ := P.angleOf e + sgn (P.forward e) * (P.len e / 2)
  have hcov : P.Covers e (P.family e) (P.curveIndex e) θ (P.forward e) :=
    ⟨rfl, rfl, rfl, _, ⟨half_pos hl, half_lt_self hl⟩, rfl⟩
  have hnc : P.path (P.family e) (P.curveIndex e) θ ∉ P.crossings :=
    (P.len_spec e).2.2 _ ⟨half_pos hl, half_lt_self hl⟩
  have hm : P.path (P.family e) (P.curveIndex e) θ ∈ frontier Reg :=
    ⟨subset_closure (by_contra fun h => hR.not_mem_of_covers hcov h hin),
      fun h => hout (hR.mem_of_covers hcov.flip h)⟩
  obtain ⟨c, hc, hc₀⟩ := hR.frontier_added _ hm
  obtain rfl : c = P.family e := by
    by_contra hne
    exact hnc (P.path_mem_crossings_iff.2 (Bool.eq_not.2 hne ▸ hc))
  rintro ⟨i, hi⟩
  refine hc₀ (mem_iUnion.2 ⟨i, ?_⟩)
  rw [← R.curve_eq, hi]
  exact mem_range_self _

/-- **The layout of the region** on the darts of the refined pair. -/
def layout : Sutured.SurfaceLayout P.dartMap (P.IsMarked W) where
  inside e := P.cornerPoint e ∈ Reg
  extra := R.IsExtra
  inside_next e := hR.mem_iff_of_cornerRegion_eq (P.cornerRegion_next e)
  extra_east e := by
    obtain ⟨hc, -, hi, -⟩ := P.east_spec e
    simp only [IsExtra]
    rw [hc, hi]
  extra_rot_rot e := by
    obtain ⟨p, j⟩ := e
    have h : endFamily (j + 1 + 1) = endFamily j := endFamily_add_two j
    simp only [IsExtra, dartMap_rot, family, curveIndex, h]
  extra_of_border e hin hout := hR.isExtra_of_border hin hout
  marked_of_crossing e he he' := by
    refine hR.marked_of_crossing e fun c hc => ?_
    have hfam : P.family (P.dartMap.rot e) = !P.family e := P.dartMap.colour_rot e
    by_cases hce : c = P.family e
    · subst hce
      exact R.notMem_union_of_notMem_range he _ (P.path_angleOf e ▸ hc)
    · obtain rfl : c = P.family (P.dartMap.rot e) := by rw [hfam]; exact Bool.eq_not.2 hce
      exact R.notMem_union_of_notMem_range he' _ (P.path_angleOf (P.dartMap.rot e) ▸ hc)

/-- A corner at a crossing outside the region is outside. -/
theorem not_inside_of_notMem {e : P.Dart} (he : (e.1 : S) ∉ Reg) : ¬ hR.layout.inside e :=
  fun hin => by
  refine he (hR.isClosed.closure_subset ((closure_mono fun r hr => ?_)
    (P.mem_closure_cornerRegion e)))
  exact (hR.mem_iff_of_mem_regionOf (P.cornerPoint_mem_off e) hr).2 hin

open Classical in
/-- **One side takes all.**  For a nice domain of index one between completions of tuples with
no point in the region the coefficients inside form a part of one colour. -/
theorem isPart_restrict [Fintype P.Dart] {f : S → ℤ} (hf : P₀.IsRegionConstant f)
    {x y : SymmetricProductSpace S d} {x' y' : SymmetricProductSpace S n}
    (hx' : SymmetricProductSpace.points x' = SymmetricProductSpace.points x + R.pad)
    (hy' : SymmetricProductSpace.points y' = SymmetricProductSpace.points y + R.pad)
    (hxout : ∀ p ∈ SymmetricProductSpace.points x, p ∉ Reg)
    (hyout : ∀ p ∈ SymmetricProductSpace.points y, p ∉ Reg)
    (hN : P.dartMap.IsNiceDomain (P.IsMarked W) (P.vertexSet x') (P.vertexSet y')
      (P.dartValue f))
    (h4 : DartMap.indexSum P.dartMap (P.vertexSet x') (P.vertexSet y') (P.dartValue f) = 4) :
    hR.layout.IsPart false (hR.layout.restrict (P.dartValue f)) ∨
      hR.layout.IsPart true (hR.layout.restrict (P.dartValue f)) := by
  refine hR.layout.isPart_restrict_of_indexSum_eq_four hN h4 (fun k hk => ?_)
    fun k hk => R.dartValue_flip hf hk
  refine hR.not_inside_of_notMem ?_
  simp only [vertexSet, hx', hy', Multiset.mem_add] at hk
  by_cases hx : (k.1 : S) ∈ SymmetricProductSpace.points x
  · exact hxout _ hx
  by_cases hy : (k.1 : S) ∈ SymmetricProductSpace.points y
  · exact hyout _ hy
  exact absurd (by simp [hx, hy]) hk

variable {f : S → ℤ} (hf : P₀.IsRegionConstant f) {b : Bool}
  (hpart : hR.layout.IsPart b (hR.layout.restrict (P.dartValue f)))
include hf hpart

omit hf in
/-- Where a part has a vanishing condition, the value of the coefficients is zero. -/
theorem dartValue_eq_zero_of_free {k : P.Dart} (h1 : P.cornerPoint k ∈ Reg)
    (h2 : P.cornerPoint (P.flipDart k) ∉ Reg) (hb : P.family k = b) : P.dartValue f k = 0 := by
  have h := hpart.free k h1 h2 hb
  rwa [Sutured.SurfaceLayout.restrict, if_pos (show hR.layout.inside k from h1)] at h

/-- **Zero at the free edges.**  A part of colour `b` vanishes at the points off the old curves
of the frontier of the region on added curves of colour `b`. -/
theorem apply_eq_zero_of_free (hfW : ∀ q ∈ W, f q = 0) {p : S} (hp : p ∈ frontier Reg)
    (hp₀ : p ∈ P₀.off) (hpb : p ∈ P.union b) : f p = 0 := by
  have hnear : ∀ᶠ q in 𝓝 p, f q = f p := by
    filter_upwards [(P₀.isOpen_regionOf p).mem_nhds (mem_connectedComponentIn hp₀)] with q hq
    exact hf p hp₀ q hq
  by_cases hc : p ∈ P.crossings
  · have hm := hR.marked_of_crossing (⟨p, hc⟩, 0) (P₀.mem_off_iff.1 hp₀)
    obtain ⟨q, hq, hqR⟩ :=
      ((mem_closure_iff_frequently.1 (P.mem_closure_cornerRegion (⟨p, hc⟩, 0))).and_eventually
        hnear).exists
    rw [← hqR, (R.isRegionConstant hf) _ (P.cornerPoint_mem_off _) q hq]
    exact R.dartValue_eq_zero hf hfW hm
  obtain ⟨i, θ, rfl⟩ := P.exists_path_eq hpb
  obtain ⟨φ, hφ⟩ := hR.exists_crossing b i
  obtain ⟨e, he⟩ := P.exists_covers (θ := θ) hc hφ true
  have heq := he.eventually_regionOf_eq hc
  obtain ⟨q₁, ⟨hq₁, hq₁i⟩, hq₁o⟩ : ∃ q, ((q ∈ P.off → P.regionOf q = P.cornerRegion e ∨
      P.regionOf q = P.cornerRegion (P.flipDart e)) ∧ q ∈ interior Reg) ∧ q ∈ P.off := by
    obtain ⟨q, hq, hqi⟩ :=
      ((mem_closure_iff_frequently.1 (hR.subset_closure_interior (hR.isClosed.frontier_subset hp))
        ).and_eventually (heq.and hnear).eventually_nhds).exists
    obtain ⟨r, hr, hro⟩ :=
      ((mem_closure_iff_frequently.1 (P.dense_off q)).and_eventually
        (hqi.and (isOpen_interior.mem_nhds hq))).exists.imp fun r hr => And.intro hr.2 hr.1
    exact ⟨r, ⟨hr.1.1, hr.2⟩, hro⟩
  obtain ⟨q₂, ⟨hq₂, hq₂R⟩, hq₂o⟩ : ∃ q, ((q ∈ P.off → P.regionOf q = P.cornerRegion e ∨
      P.regionOf q = P.cornerRegion (P.flipDart e)) ∧ q ∉ Reg) ∧ q ∈ P.off := by
    have hp' : P.path b i θ ∈ closure Regᶜ := by
      rw [closure_compl]; exact hp.2
    obtain ⟨q, hq, hqi⟩ :=
      ((mem_closure_iff_frequently.1 hp').and_eventually heq.eventually_nhds).exists
    obtain ⟨r, hr, hro⟩ :=
      ((mem_closure_iff_frequently.1 (P.dense_off q)).and_eventually
        (hqi.and (hR.isClosed.isOpen_compl.mem_nhds hq))).exists.imp
          fun r hr => And.intro hr.2 hr.1
    exact ⟨r, ⟨hr.1, hr.2⟩, hro⟩
  have hside : ∀ {q : S} {k : P.Dart}, q ∈ P.off → P.regionOf q = P.cornerRegion k →
      (q ∈ Reg ↔ P.cornerPoint k ∈ Reg) := fun {q k} hq hk =>
    hR.mem_iff_of_mem_regionOf (P.cornerPoint_mem_off k) (hk ▸ mem_connectedComponentIn hq : q ∈ P.cornerRegion k)
  have hk : ∀ k, P.Covers k b i θ (P.forward k) → P.dartValue f k = f (P.path b i θ) := by
    intro k hk
    obtain ⟨q, hq, hqn⟩ := (hk.frequently_mem_cornerRegion.and_eventually hnear).exists
    rw [← hqn]
    exact ((R.isRegionConstant hf) _ (P.cornerPoint_mem_off k) q hq).symm
  obtain ⟨hfam, hfor, hidx, hflip⟩ : P.family e = b ∧ P.Covers e b i θ (P.forward e) ∧
      P.family (P.flipDart e) = b ∧
      P.Covers (P.flipDart e) b i θ (P.forward (P.flipDart e)) := by
    refine ⟨he.1, he.2.1.symm ▸ he, he.flip.1, ?_⟩
    rw [he.flip.2.1]
    exact he.flip
  rcases hq₁ hq₁o with h₁ | h₁ <;> rcases hq₂ hq₂o with h₂ | h₂
  · exact absurd ((hside hq₂o h₂).2 ((hside hq₁o h₁).1 (interior_subset hq₁i))) hq₂R
  · rw [← hk e hfor]
    exact hR.dartValue_eq_zero_of_free hpart ((hside hq₁o h₁).1 (interior_subset hq₁i))
      (fun h => hq₂R ((hside hq₂o h₂).2 h)) hfam
  · rw [← hk _ hflip]
    refine hR.dartValue_eq_zero_of_free hpart ((hside hq₁o h₁).1 (interior_subset hq₁i))
      ?_ hidx
    rw [P.flipDart_flipDart]
    exact fun h => hq₂R ((hside hq₂o h₂).2 h)
  · exact absurd ((hside hq₂o h₂).2 ((hside hq₁o h₁).1 (interior_subset hq₁i))) hq₂R

/-- **No jump inside along the other colour.**  Inside the region a part of colour `b` has one
value near each point of an old curve of the other colour off the old curves of colour `b`. -/
theorem exists_value_near {p : S} (hp : p ∈ interior Reg) (hpu : p ∈ P₀.union (!b))
    (hpb : p ∉ P₀.union b) : ∃ m, ∀ᶠ q in 𝓝 p, q ∈ P.off → f q = m := by
  obtain ⟨i, θ, rfl⟩ := P.exists_path_eq (R.union_subset _ hpu)
  have hc : P.path (!b) i θ ∉ P.crossings := fun h => hpb (hR.interior_old _ hp b (by
    have := P.path_mem_crossings_iff.1 h
    rwa [Bool.not_not] at this))
  obtain ⟨φ, hφ⟩ := hR.exists_crossing (!b) i
  obtain ⟨e, he⟩ := P.exists_covers (θ := θ) hc hφ true
  have hin := hR.mem_of_covers he hp
  have hin' := hR.mem_of_covers he.flip hp
  have hflip : P.dartValue f (P.flipDart e) = P.dartValue f e := by
    have h := hpart.no_jump e hin hin' he.1
    rwa [dartMap_flip, Sutured.SurfaceLayout.restrict, Sutured.SurfaceLayout.restrict,
      if_pos (show hR.layout.inside _ from hin'), if_pos (show hR.layout.inside e from hin)] at h
  refine ⟨P.dartValue f e, ?_⟩
  filter_upwards [he.eventually_regionOf_eq hc] with q hq hqo
  have hval : ∀ k, P.regionOf q = P.cornerRegion k → f q = P.dartValue f k := fun k hk =>
    (R.isRegionConstant hf) _ (P.cornerPoint_mem_off k) q
      (hk ▸ mem_connectedComponentIn hqo : q ∈ P.cornerRegion k)
  rcases hq hqo with h | h
  exacts [hval e h, (hval _ h).trans hflip]

end IsBounded

end Refinement

end FloerAnalysis.Cells.CurvePair
