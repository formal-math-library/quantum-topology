import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.DartTransfer
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.Slide.Curve

/-!
# The lines of a slide site

The lines `y = 0` and `y = 3` of a site are the circles `src` and `over`, and the slid circle
contains the lines `y = 0` and `y = 5/2` off the bridges. Where such a line meets the vertical
alpha curves a site chart has the curves as its axes.

## Main definitions

* `Canon.Floer.Heegaard.CurveSystem.SlideSite.foot`: the circle slid or slid over;
* `Canon.Floer.Heegaard.CurveSystem.SlideSite.footHeight`: its height;
* `Canon.Floer.Heegaard.CurveSystem.SlideSite.slideHeight`: that of the slid circle along it;
* `Canon.Floer.Heegaard.CurveSystem.SlideSite.slidTime`: the time of the slid circle over a point.

## Main results

* `Canon.Floer.Heegaard.CurveSystem.SlideSite.crossings_slidSystem`: the crossings after the slide;
* `Canon.Floer.Heegaard.CurveSystem.SlideSite.isAxesAt_slidSystem`: the charts at them;
* `Canon.Floer.Heegaard.CurveSystem.SlideSite.exists_slidTime`: the times of the new crossings.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace Canon.Floer.Heegaard.CurveSystem.SlideSite

open Slide Nice
open Examples (E2)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {m k : ℕ} {H : CurveSystem S m k} {o : ManifoldOrientation (𝓡 2) S}
  (site : H.SlideSite o)

/-- The circle slid over, for `true`, or the one slid. -/
def foot (b : Bool) : Fin m := bif b then site.over else site.src

/-- The height of a foot in the site. -/
def footHeight (b : Bool) : ℝ := bif b then 3 else 0

/-- The height of the slid circle along a foot. -/
def slideHeight (b : Bool) : ℝ := bif b then 5 / 2 else 0

theorem footHeight_outside (b : Bool) : footHeight b < 1 ∨ 2 < footHeight b := by
  cases b <;> norm_num [footHeight]

theorem slideHeight_outside (b : Bool) : slideHeight b < 1 ∨ 2 < slideHeight b := by
  cases b <;> norm_num [slideHeight]

theorem mem_bridgeDomain_of_outside {x y : ℝ} (hy : y < 1 ∨ 2 < y) :
    (x, y) ∈ bridgeDomain site.width :=
  hy.imp id Or.inl

theorem map_mem_foot (b : Bool) (x : ℝ) : site.map (x, footHeight b) ∈ H.beta (site.foot b) := by
  cases b
  exacts [site.map_mem_beta_src, site.map_mem_beta_over]

/-- The vertical lines of the alpha curves are the same at a foot and at the slid circle. -/
theorem alpha_slideHeight_iff (b : Bool) (x : ℝ) :
    site.map (x, slideHeight b) ∈ H.alphaUnion ↔ site.map (x, footHeight b) ∈ H.alphaUnion := by
  cases b
  · rfl
  rw [site.alpha_iff _ (site.mem_bridgeDomain_of_outside (slideHeight_outside true))]
  simp only [slideHeight, footHeight, cond_true]
  constructor
  · rintro (⟨h, -⟩ | ⟨-, h⟩)
    exacts [absurd h (by norm_num), h]
  · exact fun h => Or.inr ⟨by norm_num, h⟩

/-- A point at a foot on an alpha curve is off the bridges. -/
theorem width_le_of_mem_alpha {b : Bool} {x : ℝ}
    (h : site.map (x, footHeight b) ∈ H.alphaUnion) (n : ℤ) : site.width ≤ |x - n| := by
  by_contra! hn
  obtain ⟨h0, h3⟩ := site.alpha_notMem (x - n) hn
  rw [← site.map_add_int _ _ n, sub_add_cancel] at h0 h3
  cases b
  exacts [h0 h, h3 h]

/-- Near an alpha point at a height off the middle the crossing lines are those of the site. -/
theorem isAxesAt_of_lines [T2Space S] {K : CurveSystem S m k} (hK : K.alphaUnion = H.alphaUnion)
    (hfin : H.crossings.Finite) {q : ℝ × ℝ} (hy : q.2 < 1 ∨ 2 < q.2)
    (ha : site.map q ∈ H.alphaUnion)
    (hline : ∀ᶠ p in 𝓝 q, site.map p ∈ K.betaUnion ↔ p.2 = q.2) :
    ∃ c, K.IsAxesAt o c (site.map q) ∧
      ∀ z ∈ c.source, site.map (q + quarterTurn (c z)) = z := by
  obtain ⟨c, hc, hcq, hc0, hcm⟩ := site.exists_positiveChart (site.mem_bridgeDomain_of_outside hy)
  refine ⟨c, ⟨hc, hcq, hc0, fun a => ?_⟩, fun z hz => (hcm z hz).2⟩
  have hlim : Tendsto (fun z => q + quarterTurn (c z)) (𝓝 (site.map q)) (𝓝 q) := by
    have := ((continuous_const.add quarterTurn.continuous).continuousAt.comp
      (c.continuousAt hcq) (g := fun v => q + quarterTurn v)).tendsto
    simp only [Function.comp_def] at this
    rwa [hc0, map_zero, add_zero] at this
  cases a
  · filter_upwards [c.open_source.mem_nhds hcq, hlim.eventually hline] with z hz h
    rw [(hcm z hz).2] at h
    show z ∈ K.betaUnion ↔ _
    rw [h, (axisMap_false_apply _).2]
    simp
  · filter_upwards [c.open_source.mem_nhds hcq,
      hlim.eventually (site.eventually_alpha_iff hfin hy ha)] with z hz h
    rw [(hcm z hz).2] at h
    show z ∈ K.alphaUnion ↔ _
    rw [hK, h]
    simp [axisMap]

/-- The coordinates in a site chart at `q` of a nearby point of the site. -/
theorem eventually_chart_eq {q : ℝ × ℝ} {c : OpenPartialHomeomorph S E2}
    (hq : q ∈ bridgeDomain site.width) (hs : site.map q ∈ c.source) (h0 : c (site.map q) = 0)
    (hc : ∀ z ∈ c.source, site.map (q + quarterTurn (c z)) = z) :
    ∀ᶠ p in 𝓝 q, c (site.map p) = quarterTurn.symm (p - q) := by
  have hwin : ∀ᶠ p in 𝓝 q, p ∈ bridgeDomain site.width ∩ {p | |p.1 - q.1| < 1 / 2} :=
    ((isOpen_bridgeDomain _).inter
      (isOpen_lt ((continuous_fst.sub continuous_const).abs) continuous_const)).mem_nhds
      ⟨hq, by simp⟩
  have hmap : Tendsto site.map (𝓝 q) (𝓝 (site.map q)) := (site.contMDiffAt q hq).continuousAt
  have hlim : Tendsto (fun p => q + quarterTurn (c (site.map p))) (𝓝 q) (𝓝 q) := by
    have h := ((continuous_const.add quarterTurn.continuous).continuousAt.comp
      (c.continuousAt hs) (g := fun v => q + quarterTurn v)).tendsto.comp hmap
    simp only [Function.comp_def, h0, map_zero, add_zero] at h
    exact h
  filter_upwards [hwin, hlim.eventually hwin, hmap.eventually (c.open_source.mem_nhds hs)]
    with p hp hp' hps
  rw [← quarterTurn.symm_apply_apply (c (site.map p))]
  exact congrArg _ (eq_sub_of_add_eq'
    (site.injOn_window q.1 hp' hp (hc _ hps)))

/-! ### The crossings -/

/-- Near a point of a foot off the bridges the old beta curves are the line. -/
theorem eventually_betaUnion_iff (b : Bool) (x : ℝ) :
    ∀ᶠ p in 𝓝 (x, footHeight b), site.map p ∈ H.betaUnion ↔ p.2 = footHeight b := by
  filter_upwards [(isOpen_bridgeDomain _).mem_nhds
      (site.mem_bridgeDomain_of_outside (x := x) (footHeight_outside b)),
    continuousAt_snd.preimage_mem_nhds (Metric.ball_mem_nhds (footHeight b) one_pos)]
    with p hp hp2
  have hp2' : |p.2 - footHeight b| < 1 := hp2
  rw [abs_lt] at hp2'
  rw [site.beta_iff p hp]
  cases b <;> simp only [footHeight, cond_true, cond_false] at hp2' ⊢ <;>
    refine ⟨fun h => h.elim (fun h => ?_) fun h => ?_, fun h => ?_⟩ <;>
    first | exact Or.inl h | exact Or.inr h | linarith

/-- Near a point at the height of the slid circle, off the bridges, the new beta curves are the
line. -/
theorem eventually_betaUnion_slidSystem_iff (hd : Pairwise (Disjoint on H.beta)) (b : Bool)
    {x : ℝ} (hx : ∀ n : ℤ, site.width ≤ |x - n|) :
    ∀ᶠ p in 𝓝 (x, slideHeight b),
      site.map p ∈ site.slidSystem.betaUnion ↔ p.2 = slideHeight b := by
  have hr := site.width_pos
  filter_upwards [(isOpen_bridgeDomain _).mem_nhds
      (site.mem_bridgeDomain_of_outside (x := x) (slideHeight_outside b)),
    continuousAt_fst.preimage_mem_nhds (Metric.ball_mem_nhds x (half_pos hr)),
    continuousAt_snd.preimage_mem_nhds (Metric.ball_mem_nhds (slideHeight b)
      (show (0 : ℝ) < 1 / 4 by norm_num))] with p hp hp1 hp2
  have hp1' : |p.1 - x| < site.width / 2 := hp1
  have hp2' : |p.2 - slideHeight b| < 1 / 4 := hp2
  rw [abs_lt] at hp2'
  rw [site.mem_betaUnion_slidSystem_iff hd hp, site.mem_slidCircle_iff_of_forall hp fun n => by
    linarith [abs_sub_le x p.1 n, hx n, abs_sub_comm p.1 x]]
  cases b <;> simp only [slideHeight, cond_true, cond_false] at hp2' ⊢ <;>
    refine ⟨fun h => h.elim (fun h => ?_) fun h => h.elim (fun h => ?_) fun h => ?_,
      fun h => ?_⟩ <;>
    first | exact Or.inr (Or.inl h) | exact Or.inr (Or.inr h) | linarith

variable [T2Space S]

/-- A site chart in which the old curves are the axes, at a crossing on a foot. -/
theorem isAxesAt_foot (hfin : H.crossings.Finite) {b : Bool} {x : ℝ}
    (h : site.map (x, footHeight b) ∈ H.alphaUnion) :
    ∃ c, H.IsAxesAt o c (site.map (x, footHeight b)) ∧
      ∀ z ∈ c.source, site.map ((x, footHeight b) + quarterTurn (c z)) = z :=
  site.isAxesAt_of_lines rfl hfin (footHeight_outside b) h (site.eventually_betaUnion_iff b x)

/-- A site chart in which the new curves are the axes, at a crossing along a foot. -/
theorem isAxesAt_slidSystem (hd : Pairwise (Disjoint on H.beta)) (hfin : H.crossings.Finite)
    {b : Bool} {x : ℝ} (h : site.map (x, footHeight b) ∈ H.alphaUnion) :
    ∃ c, site.slidSystem.IsAxesAt o c (site.map (x, slideHeight b)) ∧
      ∀ z ∈ c.source, site.map ((x, slideHeight b) + quarterTurn (c z)) = z :=
  site.isAxesAt_of_lines (K := site.slidSystem) rfl hfin (slideHeight_outside b)
    ((site.alpha_slideHeight_iff b x).2 h)
    (site.eventually_betaUnion_slidSystem_iff hd b fun n => site.width_le_of_mem_alpha h n)

omit [T2Space S] in
/-- The crossings after the slide: the old ones and those on the parallel. -/
theorem crossings_slidSystem (z : S) :
    z ∈ site.slidSystem.crossings ↔ z ∈ H.crossings ∨
      ∃ x : ℝ, site.map (x, 3) ∈ H.alphaUnion ∧ z = site.map (x, 5 / 2) := by
  have hon : ∀ (b : Bool) (x : ℝ), site.map (x, footHeight b) ∈ H.alphaUnion →
      site.map (x, slideHeight b) ∈ site.slidCircle := fun b x h =>
    (site.mem_slidCircle_iff_of_forall (site.mem_bridgeDomain_of_outside (slideHeight_outside b))
      fun n => by linarith [site.width_le_of_mem_alpha h n, site.width_pos]).2
      (by cases b <;> simp [slideHeight])
  constructor
  · rintro ⟨hα, hβ⟩
    obtain ⟨l, hl⟩ := mem_iUnion.1 hβ
    simp only [slidSystem, beta_triple] at hl
    by_cases hls : l = site.src
    · rw [hls, update_self] at hl
      obtain ⟨q, hq, rfl⟩ := site.slidCircle_subset hl
      obtain ⟨hy, -⟩ := site.alpha_slidCircle_cases hq hl hα
      rcases hy with hy | hy
      · rw [show q = (q.1, 0) from Prod.ext rfl hy] at hα ⊢
        exact Or.inl ⟨hα, mem_iUnion.2 ⟨site.src, site.map_mem_beta_src⟩⟩
      · rw [show q = (q.1, 5 / 2) from Prod.ext rfl hy] at hα ⊢
        exact Or.inr ⟨q.1, (site.alpha_slideHeight_iff true q.1).1 hα, rfl⟩
    · rw [update_of_ne hls] at hl
      exact Or.inl ⟨hα, mem_iUnion.2 ⟨l, hl⟩⟩
  · rintro (⟨hα, hβ⟩ | ⟨x, hx, rfl⟩)
    · obtain ⟨l, hl⟩ := mem_iUnion.1 hβ
      refine ⟨hα, mem_iUnion.2 ⟨l, ?_⟩⟩
      simp only [slidSystem, beta_triple]
      by_cases hls : l = site.src
      · subst hls
        rw [update_self]
        rw [← site.range_src] at hl
        obtain ⟨x, rfl⟩ := hl
        exact hon false x hα
      · rwa [update_of_ne hls]
    · refine ⟨(site.alpha_slideHeight_iff true x).2 hx, mem_iUnion.2 ⟨site.src, ?_⟩⟩
      simp only [slidSystem, beta_triple, update_self]
      exact hon true x hx

/-! ### The times of the slid circle -/

/-- The time at which the slid circle is over `x` at the height of a foot. -/
def slidTime (b : Bool) (x : ℝ) : ℝ :=
  bif b then Real.arccos ((1 / 2 - x) / amplitude site.width) / (2 * π)
    else 1 - Real.arccos ((1 / 2 - x) / amplitude site.width) / (2 * π)

omit [T2Space S] in
theorem slidTime_mem_Icc (b : Bool) (x : ℝ) :
    site.slidTime b x ∈ bif b then Icc 0 (1 / 2 : ℝ) else Icc (1 / 2) 1 := by
  have h1 := Real.arccos_nonneg ((1 / 2 - x) / amplitude site.width)
  have h2 : Real.arccos ((1 / 2 - x) / amplitude site.width) / (2 * π) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [Real.arccos_le_pi ((1 / 2 - x) / amplitude site.width)]
  have h3 : (0 : ℝ) ≤ Real.arccos ((1 / 2 - x) / amplitude site.width) / (2 * π) := by positivity
  cases b <;> simp only [slidTime, cond_true, cond_false] <;> constructor <;> linarith

omit [T2Space S] in
/-- Along either half the loop goes over `x` monotonically. -/
theorem loopX_lt {b : Bool} {u u' : ℝ}
    (hu : u ∈ bif b then Icc 0 (1 / 2 : ℝ) else Icc (1 / 2) 1)
    (hu' : u' ∈ bif b then Icc 0 (1 / 2 : ℝ) else Icc (1 / 2) 1)
    (h : 0 < sgn b * (u' - u)) :
    loopX site.width (2 * π * u) < loopX site.width (2 * π * u') := by
  have hπ := Real.pi_pos
  have ha := amplitude_pos site.width_le
  cases b <;> simp only [cond_true, cond_false, mem_Icc, sgn_true, sgn_false] at hu hu' h
  · rw [loopX, loopX, sub_lt_sub_iff_left, ← Real.cos_two_pi_sub (2 * π * u),
      ← Real.cos_two_pi_sub (2 * π * u')]
    exact mul_lt_mul_of_pos_left (Real.strictAntiOn_cos ⟨by nlinarith, by nlinarith⟩
      ⟨by nlinarith, by nlinarith⟩ (by nlinarith)) ha
  · rw [loopX, loopX, sub_lt_sub_iff_left]
    exact mul_lt_mul_of_pos_left (Real.strictAntiOn_cos ⟨by nlinarith, by nlinarith⟩
      ⟨by nlinarith, by nlinarith⟩ (by nlinarith)) ha

omit [T2Space S] in
/-- The loop at the time over `x`. -/
theorem loop_slidTime (b : Bool) {x : ℝ} (hx : ∀ n : ℤ, site.width / 2 ≤ |x - n|)
    (hx01 : x ∈ Ioo (0 : ℝ) 1) :
    loop site.width (2 * π * site.slidTime b x) = (x, slideHeight b) := by
  have hr := site.width_pos
  have ha := amplitude_pos site.width_le
  obtain ⟨hhigh, hlow⟩ := loopHigh_eq_of_forall hr site.width_le hx
  have hf : Int.fract x = x := Int.fract_eq_self.2 ⟨hx01.1.le, hx01.2⟩
  have hI : x ∈ Icc (site.width / 4) (1 - site.width / 4) := by
    have h0 := hx 0
    have h1 := hx 1
    rw [Int.cast_zero, sub_zero, abs_of_pos hx01.1] at h0
    rw [Int.cast_one, abs_of_neg (by linarith [hx01.2] : x - 1 < 0)] at h1
    constructor <;> linarith
  set c := (1 / 2 - x) / amplitude site.width with hc
  have hc1 : -1 ≤ c ∧ c ≤ 1 := by
    rw [hc, le_div_iff₀ ha, div_le_iff₀ ha, amplitude]
    constructor <;> linarith [hI.1, hI.2]
  have hsin : Real.sin (Real.arccos c) = loopSine site.width x := by rw [Real.sin_arccos]; rfl
  have hX : ∀ s, Real.cos s = c → loopX site.width s = x := fun s hs => by
    rw [loopX, hs, hc]; field_simp; ring
  cases b
  · have e : 2 * π * site.slidTime false x = 2 * π - Real.arccos c := by
      simp only [slidTime, cond_false, ← hc]; field_simp
    refine Prod.ext (hX _ (by rw [e, Real.cos_two_pi_sub, Real.cos_arccos hc1.1 hc1.2])) ?_
    rw [loopLow_eq, hf] at hlow
    show loopY site.width _ = _
    rw [e, loopY, Real.sin_two_pi_sub, hsin, mul_neg, neg_div]
    exact hlow
  · have e : 2 * π * site.slidTime true x = Real.arccos c := by
      simp only [slidTime, cond_true, ← hc]; field_simp
    refine Prod.ext (hX _ (by rw [e, Real.cos_arccos hc1.1 hc1.2])) ?_
    rw [loopHigh, hf] at hhigh
    show loopY site.width _ = _
    rw [e, loopY, hsin]
    exact hhigh

omit [T2Space S] in
theorem slidParam_slidTime (b : Bool) {x : ℝ} (hx : ∀ n : ℤ, site.width / 2 ≤ |x - n|)
    (hx01 : x ∈ Ioo (0 : ℝ) 1) :
    site.slidParam (site.slidTime b x) = site.map (x, slideHeight b) := by
  rw [slidParam, site.loop_slidTime b hx hx01]

omit [T2Space S] in
/-- The slid circle is at the crossings only at the times over those of the feet. -/
theorem exists_slidTime {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1)
    (h : site.slidParam u ∈ H.alphaUnion) :
    ∃ (b : Bool) (x : ℝ), x ∈ Ioo (0 : ℝ) 1 ∧ site.map (x, footHeight b) ∈ H.alphaUnion ∧
      u = site.slidTime b x := by
  obtain ⟨hy, hoff⟩ := site.alpha_slidCircle_cases (site.loop_mem (2 * π * u)) ⟨u, rfl⟩ h
  set x := (loop site.width (2 * π * u)).1
  obtain ⟨b, hb⟩ : ∃ b : Bool, (loop site.width (2 * π * u)).2 = slideHeight b := by
    rcases hy with hy | hy
    exacts [⟨false, hy⟩, ⟨true, hy⟩]
  have hx : x ∈ Ioo (0 : ℝ) 1 := by
    obtain ⟨h1, h2⟩ := loopX_mem_Icc site.width_le (2 * π * u)
    exact ⟨by show 0 < loopX _ _; linarith [site.width_pos],
      by show loopX _ _ < 1; linarith [site.width_pos]⟩
  have he : loop site.width (2 * π * u) = (x, slideHeight b) := Prod.ext rfl hb
  have hα : site.map (x, slideHeight b) ∈ H.alphaUnion := by rwa [slidParam, he] at h
  have hx' : ∀ n : ℤ, site.width / 2 ≤ |x - n| := fun n => by
    linarith [hoff n, site.width_pos]
  obtain ⟨n, hn⟩ := site.slidParam_injective_mod u (site.slidTime b x)
    (by rw [site.slidParam_slidTime b hx' hx, slidParam, he])
  have ht := site.slidTime_mem_Icc b x
  have hne : site.slidTime b x ≠ 1 := fun h1 => by
    have hl := site.loop_slidTime b hx' hx
    rw [h1, mul_one] at hl
    have h2 : loopX site.width (2 * π) = x := congrArg Prod.fst hl
    simp only [loopX, Real.cos_two_pi, mul_one, amplitude] at h2
    have h3 := hx' 0
    rw [Int.cast_zero, sub_zero, abs_of_pos hx.1] at h3
    linarith [site.width_pos]
  refine ⟨b, x, hx, (site.alpha_slideHeight_iff b x).1 hα, ?_⟩
  have hn0 : n = 0 := by
    refine int_eq_zero_of_abs_lt (abs_lt.2 ⟨?_, ?_⟩) <;>
      cases b <;> simp only [cond_true, cond_false, mem_Icc] at ht <;>
      linarith [hu.1, hu.2, ht.1, ht.2, lt_of_le_of_ne (show site.slidTime _ x ≤ 1 by
        linarith [ht.1, ht.2]) hne]
  rw [hn0, Int.cast_zero, add_zero] at hn
  exact hn.symm

end Canon.Floer.Heegaard.CurveSystem.SlideSite

end
