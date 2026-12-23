import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.DiagramMap
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.Slide.Ends
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.Slide.Lines

/-!
# The frame and the darts after a band slide

For a frame with the bands of the site along the two feet, the slid system has the frame with the
same bands and one along the slid circle with the parameter of the loop. An old dart keeps its
name along the alpha circle. It keeps that along a beta circle too, but for the circle slid, along
which the time becomes that of the loop and both signs change.

## Main definitions

* `Canon.Floer.Heegaard.CurveSystem.SlideSite.HasFootBands`: the bands of the site along the feet;
* `Canon.Floer.Heegaard.CurveSystem.SlideSite.slidFrame`: the frame;
* `Canon.Floer.Heegaard.CurveSystem.SlideSite.oldDart`: an old dart after the slide;
* `Canon.Floer.Heegaard.CurveSystem.SlideSite.topDart`: the dart on the parallel above or below
  which a dart of the circle slid over lies.

## Main results

* `Canon.Floer.Heegaard.CurveSystem.SlideSite.oldDart_dartAt`,
  `Canon.Floer.Heegaard.CurveSystem.SlideSite.oldDart_dartAt_src`: their names along beta circles;
* `Canon.Floer.Heegaard.CurveSystem.SlideSite.slidTime_times_cases`: the times of the slid circle.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace Canon.Floer.Heegaard.CurveSystem.SlideSite

open Slide Nice
open Examples (E2)

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {m k : ℕ} {H : CurveSystem S m k} {o : ManifoldOrientation (𝓡 2) S}
  (site : H.SlideSite o)

/-- The frame has the bands of the site along the circles slid and slid over. -/
def HasFootBands (F : H.CurveFrame o) : Prop :=
  ∀ b, F.band false (site.foot b) = site.levelBand (footHeight b)

theorem AreEnds.hasFootBands {site : H.SlideSite o} {F : H.CurveFrame o} {t e : H.Dart}
    (h : site.AreEnds F t e) : site.HasFootBands F := fun b => by
  cases b
  exacts [h.band_src, h.band_over]

variable [T2Space S] (F : H.CurveFrame o)

include F in
omit [T2Space S] in
theorem disjoint_beta : Pairwise (Disjoint on H.beta) := F.disjoint false

/-- There is an oriented band along the slid circle with its parameter. -/
theorem exists_slidBand :
    ∃ e, IsOrientedBand o e ∧ ∀ u, e (u, (0 : ℝ)) = site.slidParam u := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨e, he, hcore, hpos⟩ := site.slidCurve.exists_band o pairOrientation
  exact ⟨e, ⟨he, hpos⟩, hcore⟩

/-- The band along the slid circle. -/
def slidBand : ℝ × ℝ → S := site.exists_slidBand.choose

/-- The frame of the slid system: the old bands and that of the slid circle. -/
def slidFrame : site.slidSystem.CurveFrame o where
  isTransverse := site.isTransverse_slidSystem F.isTransverse (F.isCompact_circle true)
    (F.isCompact_circle false) (disjoint_beta F)
  band
    | true => F.band true
    | false => update (F.band false) site.src site.slidBand
  isOrientedBand a i := by
    cases a
    · by_cases hi : i = site.src
      · subst hi
        simp only [update_self]
        exact site.exists_slidBand.choose_spec.1
      · simp only [update_of_ne hi]
        exact F.isOrientedBand false i
    · exact F.isOrientedBand true i
  range_core a i := by
    cases a
    · show _ = update H.beta site.src site.slidCircle i
      by_cases hi : i = site.src
      · subst hi
        simp only [update_self]
        exact congrArg range (funext site.exists_slidBand.choose_spec.2)
      · simp only [update_of_ne hi]
        exact F.range_core false i
    · exact F.range_core true i
  disjoint a := by
    cases a
    · exact site.pairwise_disjoint_slidSystem (disjoint_beta F)
    · exact F.disjoint true

theorem slidFrame_core_src (u : ℝ) :
    (site.slidFrame F).core false site.src u = site.slidParam u := by
  show update (F.band false) site.src site.slidBand site.src (u, 0) = _
  rw [update_self]
  exact site.exists_slidBand.choose_spec.2 u

theorem slidFrame_core_of_ne {i : Fin m} (hi : i ≠ site.src) (u : ℝ) :
    (site.slidFrame F).core false i u = F.core false i u := by
  show update (F.band false) site.src site.slidBand i (u, 0) = _
  rw [update_of_ne hi]

variable {F}

omit [T2Space S] in
theorem core_foot (hf : site.HasFootBands F) (b : Bool) (x : ℝ) :
    F.core false (site.foot b) x = site.map (x, footHeight b) := by
  show F.band false _ (x, 0) = _
  rw [hf b, levelBand_zero]

omit [T2Space S] in
theorem mem_times_foot (hf : site.HasFootBands F) (b : Bool) (x : ℝ) :
    x ∈ F.times false (site.foot b) ↔ site.map (x, footHeight b) ∈ H.alphaUnion := by
  show F.core false _ x ∈ H.crossings ↔ _
  rw [site.core_foot hf]
  exact ⟨fun h => h.1, fun h => ⟨h, mem_iUnion.2 ⟨_, site.map_mem_foot b x⟩⟩⟩

omit [T2Space S] in
/-- A foot passes a crossing towards the negative half of the axis of a site chart. -/
theorem axisSign_foot (hf : site.HasFootBands F) {b : Bool} {x : ℝ}
    {c : OpenPartialHomeomorph S E2} (hs : site.map (x, footHeight b) ∈ c.source)
    (h0 : c (site.map (x, footHeight b)) = 0)
    (hc : ∀ z ∈ c.source, site.map ((x, footHeight b) + quarterTurn (c z)) = z) :
    F.AxisSign false (site.foot b) c x false := by
  have ht : Tendsto (fun u : ℝ => (x + u, footHeight b)) (𝓝[≠] 0) (𝓝 (x, footHeight b)) :=
    tendsto_nhdsWithin_of_tendsto_nhds
      (((continuous_const.add continuous_id).prodMk continuous_const).tendsto' 0 _ (by simp))
  filter_upwards [ht.eventually (site.eventually_chart_eq
    (site.mem_bridgeDomain_of_outside (footHeight_outside b)) hs h0 hc), self_mem_nhdsWithin]
    with u hu (hu0 : u ≠ 0)
  rw [site.core_foot hf, hu, (axisMap_false_apply _).1]
  simp [mul_self_pos.2 hu0]

omit [T2Space S] in
/-- The time over a point off the bridges is strictly within its half. -/
theorem slidTime_mem_Ioo (b : Bool) {x : ℝ} (hx : ∀ n : ℤ, site.width / 2 ≤ |x - n|)
    (hx01 : x ∈ Ioo (0 : ℝ) 1) :
    site.slidTime b x ∈ bif b then Ioo 0 (1 / 2 : ℝ) else Ioo (1 / 2) 1 := by
  have ht := site.slidTime_mem_Icc b x
  have hl := congrArg Prod.fst (site.loop_slidTime b hx hx01)
  have h0 := hx 0
  have h1 := hx 1
  rw [Int.cast_zero, sub_zero, abs_of_pos hx01.1] at h0
  rw [Int.cast_one, abs_of_neg (by linarith [hx01.2] : x - 1 < 0)] at h1
  have key : ∀ e : ℝ, (e = 0 ∨ e = 1 / 2 ∨ e = 1) → site.slidTime b x ≠ e := fun e he h => by
    rw [h] at hl
    simp only [loop, loopX, amplitude] at hl
    have hw := site.width_pos
    rcases he with rfl | rfl | rfl
    · simp at hl; linarith
    · rw [show 2 * π * (1 / 2 : ℝ) = π by ring, Real.cos_pi] at hl; linarith
    · simp at hl; linarith
  cases b <;> simp only [cond_true, cond_false, mem_Icc] at ht ⊢
  · exact ⟨lt_of_le_of_ne ht.1 (key _ (Or.inr (Or.inl rfl))).symm,
      lt_of_le_of_ne ht.2 (key _ (Or.inr (Or.inr rfl)))⟩
  · exact ⟨lt_of_le_of_ne ht.1 (key _ (Or.inl rfl)).symm,
      lt_of_le_of_ne ht.2 (key _ (Or.inr (Or.inl rfl)))⟩

variable (F) in
/-- The slid circle passes a crossing along a foot in the direction of that foot, or against it. -/
theorem axisSign_slid (b : Bool) {x : ℝ} (hx : ∀ n : ℤ, site.width ≤ |x - n|)
    (hx01 : x ∈ Ioo (0 : ℝ) 1) {c : OpenPartialHomeomorph S E2}
    (hs : site.map (x, slideHeight b) ∈ c.source)
    (h0 : c (site.map (x, slideHeight b)) = 0)
    (hc : ∀ z ∈ c.source, site.map ((x, slideHeight b) + quarterTurn (c z)) = z) :
    (site.slidFrame F).AxisSign false site.src c (site.slidTime b x) (!b) := by
  have hr := site.width_pos
  have hx' : ∀ n : ℤ, site.width / 2 ≤ |x - n| := fun n => by linarith [hx n]
  have hl := site.loop_slidTime b hx' hx01
  set t := site.slidTime b x with ht'
  have ht : Tendsto (fun u : ℝ => loop site.width (2 * π * (t + u))) (𝓝[≠] 0)
      (𝓝 (x, slideHeight b)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (((contDiff_loop site.width).continuous.comp
      (continuous_const.mul (continuous_const.add continuous_id))).tendsto' 0 _
        (by simpa using hl))
  have hI : ∀ᶠ u in 𝓝[≠] (0 : ℝ), t + u ∈ bif b then Icc 0 (1 / 2 : ℝ) else Icc (1 / 2) 1 := by
    have h := site.slidTime_mem_Ioo b hx' hx01
    have hu : Tendsto (fun u : ℝ => t + u) (𝓝[≠] 0) (𝓝 t) :=
      tendsto_nhdsWithin_of_tendsto_nhds ((continuous_const.add continuous_id).tendsto' 0 t
        (add_zero t))
    cases b
    exacts [hu.eventually_mem (Icc_mem_nhds h.1 h.2), hu.eventually_mem (Icc_mem_nhds h.1 h.2)]
  filter_upwards [ht.eventually (site.eventually_chart_eq
    (site.mem_bridgeDomain_of_outside (slideHeight_outside b)) hs h0 hc), hI, self_mem_nhdsWithin]
    with u hu hu' (hu0 : u ≠ 0)
  rw [site.slidFrame_core_src, slidParam, hu, (axisMap_false_apply _).1,
    quarterTurn_symm_apply_one]
  have hlx : loopX site.width (2 * π * t) = x := congrArg Prod.fst hl
  show 0 < sgn (!b) * u * -(loopX site.width (2 * π * (t + u)) - x)
  have htI : t ∈ bif b then Icc 0 (1 / 2 : ℝ) else Icc (1 / 2) 1 := site.slidTime_mem_Icc b x
  rcases lt_or_gt_of_ne hu0 with hneg | hpos <;> cases b
  · have := hlx ▸ site.loopX_lt (b := false) htI hu' (by simp; linarith)
    simp; nlinarith
  · have := hlx ▸ site.loopX_lt (b := true) hu' htI (by simp; linarith)
    simp; nlinarith
  · have := hlx ▸ site.loopX_lt (b := false) hu' htI (by simp; linarith)
    simp; nlinarith
  · have := hlx ▸ site.loopX_lt (b := true) htI hu' (by simp; linarith)
    simp; nlinarith

/-! ### The times -/

omit [T2Space S] in
/-- A crossing on a foot has a time in the open unit interval. -/
theorem fract_mem_Ioo (hf : site.HasFootBands F) {b : Bool} {x : ℝ}
    (hx : x ∈ F.times false (site.foot b)) : Int.fract x ∈ Ioo (0 : ℝ) 1 := by
  refine ⟨lt_of_le_of_ne (Int.fract_nonneg x) fun h => ?_, Int.fract_lt_one x⟩
  have h1 := site.width_le_of_mem_alpha ((site.mem_times_foot hf b x).1 hx) ⌊x⌋
  rw [Int.self_sub_floor, ← h, abs_zero] at h1
  linarith [site.width_pos]

variable (F) in
/-- At the time over a crossing of a foot the slid circle is at a crossing. -/
theorem slidTime_mem_times {b : Bool} {x : ℝ} (hx01 : x ∈ Ioo (0 : ℝ) 1)
    (hx : site.map (x, footHeight b) ∈ H.alphaUnion) :
    site.slidTime b x ∈ (site.slidFrame F).times false site.src ∧
      (site.slidFrame F).core false site.src (site.slidTime b x) =
        site.map (x, slideHeight b) := by
  have hx' : ∀ n : ℤ, site.width / 2 ≤ |x - n| := fun n => by
    linarith [site.width_le_of_mem_alpha hx n, site.width_pos]
  have he : (site.slidFrame F).core false site.src (site.slidTime b x) =
      site.map (x, slideHeight b) := by
    rw [site.slidFrame_core_src, site.slidParam_slidTime b hx' hx01]
  refine ⟨?_, he⟩
  show (site.slidFrame F).core false site.src (site.slidTime b x) ∈ site.slidSystem.crossings
  rw [he]
  refine ⟨(site.alpha_slideHeight_iff b x).2 hx, mem_iUnion.2 ⟨site.src, ?_⟩⟩
  simp only [slidSystem, beta_triple, update_self]
  exact ⟨_, site.slidParam_slidTime b hx' hx01⟩

/-- The times of the slid circle are those over the crossings of the feet. -/
theorem slidTime_times_cases (hf : site.HasFootBands F) {u : ℝ}
    (h : u ∈ (site.slidFrame F).times false site.src) :
    ∃ (b : Bool) (x : ℝ) (n : ℤ), x ∈ Ioo (0 : ℝ) 1 ∧ x ∈ F.times false (site.foot b) ∧
      u = site.slidTime b x + n := by
  have h' : site.slidParam (Int.fract u) ∈ H.alphaUnion := by
    rw [← site.slidFrame_core_src F]
    have h1 := ((site.slidFrame F).times_add_int (-⌊u⌋)).2 h
    rw [Int.cast_neg, ← sub_eq_add_neg, Int.self_sub_floor] at h1
    exact h1.1
  obtain ⟨b, x, hx, hα, he⟩ := site.exists_slidTime ⟨Int.fract_nonneg u, Int.fract_lt_one u⟩ h'
  exact ⟨b, x, ⌊u⌋, hx, (site.mem_times_foot hf b x).2 hα, by rw [← he, Int.fract_add_floor]⟩

/-! ### The darts -/

variable (F) in
theorem exists_oldDart (d : H.Dart) : ∃ D : site.slidSystem.Dart, ∀ i t σ v,
    F.DartAt true i t σ v d → (site.slidFrame F).DartAt true i t σ v D := by
  obtain ⟨i, t, σ, v, hd⟩ := F.exists_dartAt true d
  have ht : t ∈ (site.slidFrame F).times true i := by
    show F.core true i t ∈ site.slidSystem.crossings
    exact (site.crossings_slidSystem _).2 (Or.inl hd.mem_times)
  obtain ⟨s, hs⟩ := (site.slidFrame F).exists_sign true i ht
  refine ⟨(⟨_, ht⟩, quad true (s == σ) (s == v)), fun i' t' σ' v' hd' => ?_⟩
  obtain ⟨rfl, rfl, rfl, n, rfl⟩ := hd.rep_eq hd'
  exact (hs σ' v').add_int n

/-- An old dart after the slide. -/
def oldDart (F : H.CurveFrame o) (d : H.Dart) : site.slidSystem.Dart :=
  (site.exists_oldDart F d).choose

theorem oldDart_dartAt_true {i : Fin m} {t : ℝ} {σ v : Bool} {d : H.Dart}
    (h : F.DartAt true i t σ v d) :
    (site.slidFrame F).DartAt true i t σ v (site.oldDart F d) :=
  (site.exists_oldDart F d).choose_spec i t σ v h

/-- An old dart keeps its name along a beta circle which is not slid. -/
theorem oldDart_dartAt {l : Fin m} (hl : l ≠ site.src) {t : ℝ} {σ v : Bool} {d : H.Dart}
    (h : F.DartAt false l t σ v d) :
    (site.slidFrame F).DartAt false l t σ v (site.oldDart F d) := by
  set c := dartChart F.isTransverse d.1
  have hc : H.IsAxesAt o c.chart (d.1 : S) := c.isAxesAt
  obtain ⟨j, τ, α, w, hd⟩ := F.exists_dartAt true d
  have hp : F.core true j τ = d.1 := hd.1.symm
  have hp' : F.core false l t = d.1 := h.1.symm
  have hs : (d.1 : S) ∉ site.slidCircle := fun hs =>
    Set.disjoint_left.1 (site.disjoint_slidCircle_beta (disjoint_beta F) hl) hs
      (hp' ▸ F.core_mem_circle false l t)
  have hsrc : (d.1 : S) ∉ H.beta site.src := Set.disjoint_left.1 (disjoint_beta F hl)
    (hp' ▸ F.core_mem_circle false l t)
  have hc' : site.slidSystem.IsAxesAt o c.chart (d.1 : S) := by
    refine ⟨hc.isPositive, hc.mem_source, hc.apply_eq_zero, fun a => ?_⟩
    cases a
    · have hev : ∀ᶠ y in 𝓝 (d.1 : S), y ∉ site.slidCircle ∧ y ∉ H.beta site.src :=
        Filter.inter_mem (site.slidCurve.isCompact_range.isClosed.isOpen_compl.mem_nhds hs)
          ((F.isCompact_circle false site.src).isClosed.isOpen_compl.mem_nhds hsrc)
      filter_upwards [hc.eventually_iff false, hev] with y hy hy'
      rw [← hy]
      simp only [circleUnion, circle, slidSystem, beta_triple, mem_iUnion]
      refine exists_congr fun i => ?_
      by_cases hi : i = site.src
      · simp [hi, hy']
      · rw [update_of_ne hi]
    · exact hc.eventually_iff true
  obtain ⟨εb, hεb⟩ := CurveFrame.exists_axisSign (F := F) (i := l) (t := t) (a := false)
    (c := c.chart)
    (by rw [hp']; exact hc)
  obtain ⟨εa, hεa⟩ := CurveFrame.exists_axisSign (F := F) (i := j) (t := τ) (a := true)
    (c := c.chart) (by rw [hp]; exact hc)
  refine (site.oldDart_dartAt_true hd).dartAt_of_quad_eq hc' hp
    ((site.slidFrame_core_of_ne F hl t).trans hp') hεa ?_ (hd.quad_eq h hc hp hεa hεb)
  filter_upwards [hεb] with u hu
  rwa [site.slidFrame_core_of_ne F hl]

/-- Along the slid circle an old dart has the time of the loop and the opposite signs. -/
theorem oldDart_dartAt_src (hf : site.HasFootBands F) {x : ℝ} (hx01 : x ∈ Ioo (0 : ℝ) 1)
    {σ v : Bool} {d : H.Dart} (h : F.DartAt false site.src x σ v d) :
    (site.slidFrame F).DartAt false site.src (site.slidTime false x) (!σ) (!v)
      (site.oldDart F d) := by
  have hα : site.map (x, footHeight false) ∈ H.alphaUnion :=
    (site.mem_times_foot hf false x).1 h.mem_times
  obtain ⟨c, hc, hcm⟩ := site.isAxesAt_foot F.finite_crossings hα
  obtain ⟨c', hc', hcm'⟩ :=
    site.isAxesAt_slidSystem (disjoint_beta F) F.finite_crossings (b := false) hα
  have e : slideHeight false = footHeight false := rfl
  have ht' := (site.slidTime_mem_times F hx01 hα).2
  have hε' := site.axisSign_slid F false (site.width_le_of_mem_alpha hα) hx01 hc'.mem_source
    hc'.apply_eq_zero hcm'
  rw [e] at hc' hcm' ht'
  obtain ⟨j, τ, α, w, hd⟩ := F.exists_dartAt true d
  have hp : F.core true j τ = site.map (x, footHeight false) :=
    hd.1.symm.trans (h.1.trans (site.core_foot hf false x))
  obtain ⟨εa, hεa⟩ := CurveFrame.exists_axisSign (F := F) (i := j) (t := τ) (a := true)
    (c := c) (by rw [hp]; exact hc)
  -- the two charts give the alpha circle one direction
  have hεa' : (site.slidFrame F).AxisSign true j c' τ εa := by
    have ht : Tendsto (fun u : ℝ => F.core true j (τ + u)) (𝓝[≠] 0)
        (𝓝 (site.map (x, footHeight false))) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' ?_ 0 _ (by simpa using hp))
      exact ((F.continuous_band true j).comp (Continuous.prodMk_left 0)).comp
        (continuous_const.add continuous_id)
    have heq : ∀ᶠ z in 𝓝 (site.map (x, footHeight false)), c' z = c z := by
      have hmem := site.mem_bridgeDomain_of_outside (x := x) (footHeight_outside false)
      have h1 := site.eventually_chart_eq hmem hc.mem_source hc.apply_eq_zero hcm
      have h2 := site.eventually_chart_eq hmem hc'.mem_source hc'.apply_eq_zero hcm'
      have hlim : Tendsto (fun z => (x, footHeight false) + quarterTurn (c z))
          (𝓝 (site.map (x, footHeight false))) (𝓝 (x, footHeight false)) := by
        have := ((continuous_const.add quarterTurn.continuous).continuousAt.comp
          (c.continuousAt hc.mem_source)
          (g := fun v => ((x, footHeight false) : ℝ × ℝ) + quarterTurn v)).tendsto
        simp only [Function.comp_def] at this
        rwa [hc.apply_eq_zero, map_zero, add_zero] at this
      filter_upwards [hlim.eventually (h1.and h2), c.open_source.mem_nhds hc.mem_source]
        with z hz hzs
      rw [hcm z hzs] at hz
      exact hz.2.trans hz.1.symm
    filter_upwards [hεa, ht.eventually heq] with u hu he
    show 0 < sgn εa * u * axisMap true (c' (F.core true j (τ + u))) 0
    rwa [he]
  refine (site.oldDart_dartAt_true hd).dartAt_of_quad_eq hc' hp ht' hεa' hε' ?_
  have hεb : F.AxisSign false (site.foot false) c x false :=
    site.axisSign_foot hf hc.mem_source hc.apply_eq_zero hcm
  have h' : F.DartAt false (site.foot false) x σ v d := h
  rw [← hd.quad_eq h' hc hp hεa hεb]
  cases σ <;> cases v <;> rfl

variable (F) in
theorem exists_topDart (hf : site.HasFootBands F) {d : H.Dart}
    (hd : (F.sideOf false d).1 = site.over) : ∃ D : site.slidSystem.Dart, ∀ x σ v,
      x ∈ Ioo (0 : ℝ) 1 → F.DartAt false site.over x σ v d →
        (site.slidFrame F).DartAt false site.src (site.slidTime true x) σ v D := by
  obtain ⟨i, x, σ, v, h⟩ := F.exists_dartAt false d
  rw [h.sideOf_eq] at hd
  simp only at hd
  subst hd
  have hx : x ∈ F.times false (site.foot true) := h.mem_times
  have hx01 := site.fract_mem_Ioo hf hx
  have hfr : Int.fract x ∈ F.times false (site.foot true) := by
    rw [← Int.self_sub_floor, sub_eq_add_neg, ← Int.cast_neg, F.times_add_int]
    exact hx
  obtain ⟨ht, -⟩ := site.slidTime_mem_times F (b := true) hx01
    ((site.mem_times_foot hf true _).1 hfr)
  obtain ⟨s, hs⟩ := (site.slidFrame F).exists_sign false site.src ht
  refine ⟨(⟨_, ht⟩, quad false (s == σ) (s == v)), fun x' σ' v' hx' h' => ?_⟩
  obtain ⟨-, rfl, rfl, n, rfl⟩ := h.rep_eq h'
  have he : x + n = Int.fract x :=
    (Int.fract_eq_self.2 ⟨hx'.1.le, hx'.2⟩).symm.trans (Int.fract_add_intCast x n)
  rw [he]
  exact hs σ' v'

/-- The dart on the parallel in the quadrant of a dart of the circle slid over, moved down. -/
def topDart (hf : site.HasFootBands F) (d : H.Dart) (hd : (F.sideOf false d).1 = site.over) :
    site.slidSystem.Dart :=
  (site.exists_topDart F hf hd).choose

theorem topDart_dartAt (hf : site.HasFootBands F) {d : H.Dart}
    (hd : (F.sideOf false d).1 = site.over) {x : ℝ} {σ v : Bool} (hx : x ∈ Ioo (0 : ℝ) 1)
    (h : F.DartAt false site.over x σ v d) :
    (site.slidFrame F).DartAt false site.src (site.slidTime true x) σ v
      (site.topDart hf d hd) :=
  (site.exists_topDart F hf hd).choose_spec x σ v hx h

end Canon.Floer.Heegaard.CurveSystem.SlideSite

end
