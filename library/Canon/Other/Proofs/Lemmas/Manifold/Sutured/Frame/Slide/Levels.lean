import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.Screen

/-!
# The levels below the copies of the top arcs

After the slides the copies of the top arcs and the strips are where they should be in the discs:
the strips beyond the copies and the bottom of a disc are connected off the sheet, and on the
segments at `t = 5/2` the sheet crosses at the levels only, each in its direction of climb.

## Main results

* `Canon.Sutured.Frame.Slides.IsSlid.exists_eq_point`
* `Canon.Sutured.Frame.Slides.IsSlid.exists_preconnected_beyond`
* `Canon.Sutured.Frame.Slides.IsSlid.eventually_climb`
-/

noncomputable section

open Set Filter Function Topology Real
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
variable {O : Set N} {P : Piece N}
  {F : Frame O P} {φ : N → ℂ} {S : F.Slides φ} {F₂ : Frame O P} {G : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N}
  {σ : Fin F₂.card ≃ Fin F.card} {ψ : N → ℝ} {φ' : N → ℂ} {b : S.Index} {m : ℝ} {q : ℝ × ℝ}

/-- From the time two on a ray is translated no more. -/
theorem slidRay_of_two_le {L : ℝ → ℝ} {m t : ℝ} (ht : 2 ≤ t) (x : ℝ) :
    slidRay L m (t, x) = (⟨-m * t, t⟩, x) := by
  simp [slidRay, smoothTransition.zero_of_nonpos (show (2 : ℝ) - t ≤ 0 by linarith)]

namespace Frame.Slides

/-- The points of a strip depend continuously on the parameters. -/
theorem continuousOn_point (hm : m ∈ S.slopes b) :
    ContinuousOn (S.point b m) (slidStrip (S.shape b) m) :=
  (S.chart b).continuousOn.comp
    (continuous_slidRay (S.isSlideChart b).contDiff_profile.continuous m).continuousOn
    fun _ hq => (S.isSlideChart b).box_subset ((S.isSlideChart b).slidRay_mem hm hq).1

/-- The segment at `t = 5/2` lies in the strip. -/
theorem mem_slidStrip {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ((5 / 2 : ℝ), x) ∈ slidStrip (S.shape b) m := by
  obtain ⟨-, h1, -⟩ := (S.isSlideChart b).norm_ray_mem (m := m)
  exact ⟨⟨by linarith, by norm_num⟩, hx⟩

/-- From the time two on a ray is at the levels. -/
theorem re_slidRay_of_two_le (hm : m ∈ S.slopes b) {t : ℝ} (ht : 2 ≤ t) (x : ℝ) :
    (slidRay (S.shift b) m (t, x)).1.re < 0 ∧
      S.arc b (slidRay (S.shift b) m (t, x)).1.re = S.top b := by
  have h : (slidRay (S.shift b) m (t, x)).1.re < 0 := by
    rw [slidRay_of_two_le ht]
    show -m * t < 0
    nlinarith [((S.isSlideChart b).slopes m hm).1]
  exact ⟨h, (S.isSlideChart b).top_left _ (by linarith)⟩

/-- The top level lies between the edge and the middle of the box. -/
theorem top_mem_Ioo (S : F.Slides φ) (b : S.Index) : S.top b ∈ Ioo (0 : ℝ) (1 / 2) :=
  have h := (S.isSlideChart b).top_mem
  ⟨(h.2 _ h.1).1, (h.2 _ h.1).2.2⟩

/-- The top of the segment at `t = 5/2` is a point of the strip on the copy. -/
theorem top_mem_slidStrip (hm : m ∈ S.slopes b) :
    ((5 / 2 : ℝ), S.top b) ∈ slidStrip (S.shape b) m ∧
      S.top b = S.arc b (slidRay (S.shift b) m (5 / 2, S.top b)).1.re :=
  ⟨S.mem_slidStrip ⟨(S.top_mem_Ioo b).1.le, by linarith [(S.top_mem_Ioo b).2]⟩,
    (S.re_slidRay_of_two_le hm (by norm_num) _).2.symm⟩

/-- The box is a neighbourhood of the inner points of a strip. -/
theorem slideBox_mem_nhds (hm : m ∈ S.slopes b) (hq : q ∈ slidStrip (S.shape b) m) (ht : q.1 < 3)
    (hx : q.2 < 1) : slideBox (S.len b) ∈ 𝓝 (slidRay (S.shift b) m q) := by
  obtain ⟨-, -, hlo, hhi⟩ := (S.isSlideChart b).slidRay_mem hm hq
  obtain ⟨hm0, hmΛ⟩ := (S.isSlideChart b).slopes m hm
  have hL := ((S.isSlideChart b).profile_mem q.2).1.2
  obtain ⟨h0, -⟩ := (S.isSlideChart b).norm_ray_mem (m := m)
  have ht0 := hq.1.1
  have hx0 := hq.2.1
  refine mem_of_superset (IsOpen.mem_nhds (s := {p : ℂ × ℝ | |p.1.re| < S.len b} ∩
    ({p | |p.1.im| < 3} ∩ {p | |p.2| < 1}))
    ((isOpen_lt (Complex.continuous_re.comp continuous_fst).abs continuous_const).inter
      ((isOpen_lt (Complex.continuous_im.comp continuous_fst).abs continuous_const).inter
        (isOpen_lt continuous_snd.abs continuous_const)))
    ⟨abs_lt.2 ⟨show -S.len b < (slidRay (S.shift b) m q).1.re by linarith,
      show (slidRay (S.shift b) m q).1.re < S.len b by linarith⟩,
      abs_lt.2 ⟨?_, ht⟩, abs_lt.2 ⟨?_, hx⟩⟩)
    fun p hp => ⟨hp.1.le, hp.2.1.le, hp.2.2.le⟩
  · show -3 < q.1
    linarith
  · show -1 < q.2
    linarith

/-- From the time two on the sheet on a strip is at the levels. -/
theorem mem_levels_of_two_le (hm : m ∈ S.slopes b) {t x : ℝ}
    (hq : (t, x) ∈ slidStrip (S.shape b) m) (ht : 2 ≤ t) :
    φ (S.point b m (t, x)) = 1 ↔ x ∈ S.levels b := by
  have he := S.isSlideChart b
  obtain ⟨hbox, -, hlo, -⟩ := he.slidRay_mem hm hq
  have hre := (S.re_slidRay_of_two_le hm ht x).1
  exact (he.sheet_iff _ hbox hq.2.1).trans (he.levels x hq.2 _
    ⟨by linarith [(he.slopes m hm).1, (he.slopes m hm).2], hre.le.trans zero_le_one⟩)

namespace IsSlid

variable (h : S.IsSlid F₂ G σ ψ φ')
include h

/-- A point of the discs in a box, on or above the edge, is a point of a strip. -/
theorem exists_eq_point {p : ℂ × ℝ} (hp : p ∈ slideBox (S.len b)) (h0 : 0 ≤ p.2)
    (hd : S.chart b p ∈ discSet P F₂.core F₂.disc) :
    ∃ m ∈ S.slopes b, (p.1.im, p.2) ∈ slidStrip (S.shape b) m ∧
      slidRay (S.shift b) m (p.1.im, p.2) = p := by
  obtain ⟨-, -, -, -, -, hdisc⟩ := h.box b p hp h0
  obtain ⟨hn, ht, m, hm, hre⟩ := hdisc.1 hd
  refine ⟨m, hm, ⟨⟨?_, (abs_le.1 hp.2.1).2⟩, h0, (abs_le.1 hp.2.2).2⟩,
    Prod.ext (Complex.ext hre.symm rfl) rfl⟩
  obtain ⟨hpos, h1, -⟩ := (S.isSlideChart b).norm_ray_mem (m := m)
  show _ ≤ p.1.im
  by_contra! hlt
  have heq : p.1 - S.shift b p.2 = p.1.im • (⟨-m, 1⟩ : ℂ) := Complex.ext (by
    simp [hre, smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 2 - p.1.im by linarith)]
    ring) (by simp)
  rw [heq, map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos ht] at hn
  have := inv_pos.1 hpos
  rw [inv_eq_one_div, lt_div_iff₀ this] at hlt
  linarith

/-- Near an inner point of a strip the discs are that strip. -/
theorem eventually_eq_point (hm : m ∈ S.slopes b) (hq : q ∈ slidStrip (S.shape b) m) (ht : q.1 < 3)
    (hx : q.2 < 1) {V : Set (ℝ × ℝ)} (hV : V ∈ 𝓝 q) :
    ∀ᶠ y in 𝓝 (S.point b m q), y ∈ discSet P F₂.core F₂.disc →
      ∃ q' ∈ slidStrip (S.shape b) m ∩ V, y = S.point b m q' := by
  have he := S.isSlideChart b
  have hsrc := he.box_subset (he.slidRay_mem hm hq).1
  have hother : ∀ᶠ p in 𝓝 (slidRay (S.shift b) m q), ∀ m' ∈ S.slopes b, m' ≠ m →
      p.1.re ≠ -m' * p.1.im + S.shift b p.2 * smoothTransition (2 - p.1.im) := by
    refine (eventually_all_finset _).2 fun m' _ => ?_
    by_cases hne : m' = m
    · exact .of_forall fun _ h => absurd hne h
    have hc : Continuous fun p : ℂ × ℝ =>
        p.1.re - (-m' * p.1.im + S.shift b p.2 * smoothTransition (2 - p.1.im)) := by
      have := he.contDiff_profile.continuous
      have := smoothTransition.continuous
      fun_prop
    have h0 : 0 < q.1 := (he.norm_ray_mem (m := m)).1.trans_le hq.1.1
    filter_upwards [hc.continuousAt.eventually_ne (show _ - _ ≠ (0 : ℝ) by
      rw [show (slidRay (S.shift b) m q).1.re - (-m' * (slidRay (S.shift b) m q).1.im +
        S.shift b (slidRay (S.shift b) m q).2 * smoothTransition
          (2 - (slidRay (S.shift b) m q).1.im)) = (m' - m) * q.1 by simp [slidRay]; ring]
      exact mul_ne_zero (sub_ne_zero.2 hne) h0.ne')] with p hp _ heq
    exact hp (sub_eq_zero.2 heq)
  have hcoord : Tendsto (fun p : ℂ × ℝ => (p.1.im, p.2)) (𝓝 (slidRay (S.shift b) m q)) (𝓝 q) :=
    ((Complex.continuous_im.comp continuous_fst).prodMk continuous_snd).tendsto' _ _ rfl
  rw [show S.point b m q = S.chart b (slidRay (S.shift b) m q) from rfl,
    ← (S.chart b).map_nhds_eq hsrc, eventually_map]
  have hV' : ∀ᶠ p in 𝓝 (slidRay (S.shift b) m q), (p.1.im, p.2) ∈ V := hcoord hV
  filter_upwards [hother, S.slideBox_mem_nhds hm hq ht hx, hV']
    with p hp hbox hpV hd
  have h0 : 0 ≤ p.2 := not_lt.1 fun hlt => by
    rcases hd.1.1.eq_or_lt with h' | h'
    · exact hlt.ne ((he.isLevelChart.eq_zero_iff _ (he.box_subset hbox)).1 h'.symm)
    · exact hlt.not_gt ((he.isLevelChart.pos_iff _ (he.box_subset hbox)).1 h')
  obtain ⟨m', hm', hstrip, heq⟩ := h.exists_eq_point hbox h0 hd
  obtain rfl : m' = m := by_contra fun hne => hp m' hm' hne (congrArg (fun r => r.1.re) heq).symm
  exact ⟨_, ⟨hstrip, hpV⟩, congrArg (S.chart b) heq.symm⟩

/-- A strip lies in one disc. -/
theorem point_mem_disc (hm : m ∈ S.slopes b) (hq : q ∈ slidStrip (S.shape b) m) :
    S.point b m q ∈
      connectedComponentIn (discSet P F₂.core F₂.disc) (S.point b m (5 / 2, S.top b)) :=
  ((isPreconnected_Icc.prod isPreconnected_Icc).image _
    (S.continuousOn_point hm)).subset_connectedComponentIn
    (mem_image_of_mem _ (S.top_mem_slidStrip hm).1)
    (image_subset_iff.2 fun _ hq => h.point_mem hm hq) (mem_image_of_mem _ hq)

/-- The disc of a strip. -/
theorem disc_mem_discs (hm : m ∈ S.slopes b) :
    connectedComponentIn (discSet P F₂.core F₂.disc) (S.point b m (5 / 2, S.top b)) ∈ F₂.discs :=
  mem_image_of_mem _ (h.point_mem hm (S.top_mem_slidStrip hm).1)

/-- A copy of a top arc lies in its arc of the screen. -/
theorem topArc_mem_screenArc (hm : m ∈ S.slopes b) (hq : q ∈ slidStrip (S.shape b) m)
    (ha : q.2 = S.arc b (slidRay (S.shift b) m q).1.re) :
    S.point b m q ∈ S.screenArc F₂ φ' b m :=
  (((S.isSlideChart b).isPreconnected_topArc hm).image _
    ((S.continuousOn_point hm).mono fun _ h => h.1)).subset_connectedComponentIn
    ⟨_, S.top_mem_slidStrip hm, rfl⟩
    (show _ ⊆ discSet P F₂.core F₂.disc ∩ φ' ⁻¹' {1} from image_subset_iff.2 fun _ hp =>
      ⟨h.point_mem hm hp.1, (h.topArc_mem_screen hm hp.1 hp.2).1⟩)
    (mem_image_of_mem _ ⟨hq, ha⟩)

/-- An arc of the screen lies in the disc of its copy. -/
theorem screenArc_subset (hm : m ∈ S.slopes b) :
    S.screenArc F₂ φ' b m ⊆
      connectedComponentIn (discSet P F₂.core F₂.disc) (S.point b m (5 / 2, S.top b)) :=
  isPreconnected_connectedComponentIn.subset_connectedComponentIn
    (h.topArc_mem_screenArc hm (S.top_mem_slidStrip hm).1 (S.top_mem_slidStrip hm).2)
    fun _ hz => (connectedComponentIn_subset _ _ hz).1

/-- An arc of the screen is the arc of the sheet afterwards on its disc. -/
theorem connectedComponentIn_top_eq_screenArc (hm : m ∈ S.slopes b) :
    connectedComponentIn
        (connectedComponentIn (discSet P F₂.core F₂.disc) (S.point b m (5 / 2, S.top b)) ∩
          φ' ⁻¹' {1}) (S.point b m (5 / 2, S.top b)) =
      S.screenArc F₂ φ' b m :=
  (connectedComponentIn_mono _
    (inter_subset_inter_left _ (connectedComponentIn_subset _ _))).antisymm
    (isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (h.topArc_mem_screenArc hm (S.top_mem_slidStrip hm).1 (S.top_mem_slidStrip hm).2)
      fun _ hz => ⟨h.screenArc_subset hm hz, (connectedComponentIn_subset _ _ hz).2⟩)

/-- The strip beyond a copy and the bottom of its disc are connected off the sheet. -/
theorem exists_preconnected_beyond (hm : m ∈ S.slopes b) :
    ∃ W, IsPreconnected W ∧
      W ⊆ connectedComponentIn (discSet P F₂.core F₂.disc) (S.point b m (5 / 2, S.top b)) \
        φ' ⁻¹' {1} ∧
      connectedComponentIn (discSet P F₂.core F₂.disc) (S.point b m (5 / 2, S.top b)) ∩
        {y | ∃ i, F₂.core i y = 0} ⊆ W ∧
      S.point b m '' {q ∈ slidStrip (S.shape b) m |
        S.arc b (slidRay (S.shift b) m q).1.re < q.2} ⊆ W ∧
      ∃ y ∈ W, ∃ j, σ j = S.core b ∧ F₂.core j y = 0 := by
  have he := S.isSlideChart b
  set D := connectedComponentIn (discSet P F₂.core F₂.disc) (S.point b m (5 / 2, S.top b))
  set t₁ := ‖S.shape b ⟨-m, 1⟩‖⁻¹
  obtain ⟨hpos, h1, -⟩ := he.norm_ray_mem (m := m)
  have hst : (t₁, (0 : ℝ)) ∈ slidStrip (S.shape b) m :=
    ⟨⟨le_rfl, by linarith⟩, le_rfl, zero_le_one⟩
  obtain ⟨j, hj, -, hzero, -, -⟩ := h.box b _ (he.slidRay_mem hm hst).1 le_rfl
  have hy : F₂.core j (S.point b m (t₁, 0)) = 0 := hzero.2 <| by
    show ‖S.shape b ((slidRay (S.shift b) m (t₁, 0)).1 - S.shift b 0)‖ = 1
    rw [show (slidRay (S.shift b) m (t₁, 0)).1 - S.shift b 0 = t₁ • (⟨-m, 1⟩ : ℂ) from
      Complex.ext (by
        simp [slidRay, smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 2 - t₁ by linarith)]
        ring) (by simp [slidRay]), map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hpos,
      inv_mul_cancel₀ (inv_pos.1 hpos).ne']
  have hD := h.disc_mem_discs hm
  have hyD : S.point b m (t₁, 0) ∈ D ∩ {y | ∃ i, F₂.core i y = 0} :=
    ⟨h.point_mem_disc hm hst, j, hy⟩
  refine ⟨S.point b m '' {q ∈ slidStrip (S.shape b) m |
      S.arc b (slidRay (S.shift b) m q).1.re < q.2} ∪ (D ∩ {y | ∃ i, F₂.core i y = 0}),
    IsPreconnected.union _ (mem_image_of_mem _ ⟨hst, he.lt_of_eq_norm_inv hm hst.2⟩) hyD
      ((he.isPreconnected_above hm).image _ ((S.continuousOn_point hm).mono fun _ h => h.1))
      (by simpa only [F₂.eq_of_mem_discs hD hyD.1] using
        F₂.isPreconnected_bottom _ (F₂.subset_discSet hD hyD.1)),
    union_subset (image_subset_iff.2 fun q hq => ⟨h.point_mem_disc hm hq.1,
      h.ne_one_of_lt hm hq.1 hq.2⟩) ?_, subset_union_right, subset_union_left, _, .inr hyD, j, hj,
    hy⟩
  rintro y ⟨hyD, i, hi⟩
  exact ⟨hyD, h.isTransversal.off_cores i y (F₂.subset_discSet hD hyD).1.1 hi.ge⟩

/-- Where the segment at `t = 5/2` meets the sheet, it crosses it in the direction of the climb. -/
theorem eventually_climb {s : ℝ → ℝ} (hs : ∀ p ∈ slideBox (S.len b), p.1.re ≤ 1 →
      p.2 ∈ S.levels b → 0 < s p.2 * deriv (fun x => (φ (S.chart b (p.1, x))).im) p.2)
    (hm : m ∈ S.slopes b) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (h1 : φ' (S.point b m (5 / 2, x)) = 1) :
    ∀ᶠ y in 𝓝[≠] x, y ∈ Icc (0 : ℝ) 1 →
      0 < s x * ((y - x) * (φ' (S.point b m (5 / 2, y))).im) := by
  have he := S.isSlideChart b
  have hq := S.mem_slidStrip (b := b) (m := m) hx
  have hev := h.eventuallyEq _ ⟨(S.height_point_nonneg hm hq).1, h1⟩ (.inl (h.point_mem hm hq))
  obtain ⟨hbox, -, hlo, -⟩ := he.slidRay_mem hm hq
  have hre := (S.re_slidRay_of_two_le hm (show (2 : ℝ) ≤ 5 / 2 by norm_num) x).1
  have hlev : x ∈ S.levels b :=
    (he.levels x hx _ ⟨by linarith [(he.slopes m hm).1, (he.slopes m hm).2], hre.le.trans
      zero_le_one⟩).1 ((he.sheet_iff _ hbox hx.1).1 (hev.self_of_nhds ▸ h1))
  set z : ℂ := ⟨-m * (5 / 2), 5 / 2⟩
  have hray : ∀ y, slidRay (S.shift b) m (5 / 2, y) = (z, y) :=
    fun y => slidRay_of_two_le (by norm_num) y
  set g := fun y => (φ (S.chart b (z, y))).im
  have hd : 0 < s x * deriv g x := by
    simpa [g, hray] using hs _ hbox (hre.le.trans zero_le_one) hlev
  have hder := (differentiableAt_of_deriv_ne_zero (f := g) (x := x)
    (fun h0 => by simp [h0] at hd)).hasDerivAt
  have hzero : g x = 0 := by
    show (φ (S.chart b (z, x))).im = 0
    rw [← hray, show φ (S.chart b (slidRay (S.shift b) m (5 / 2, x))) = 1 from
      hev.self_of_nhds ▸ h1, Complex.one_im]
  have hpt : Tendsto (fun y => S.point b m (5 / 2, y)) (𝓝[≠] x)
      (𝓝 (S.point b m (5 / 2, x))) := by
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    exact ((S.chart b).continuousAt (he.box_subset hbox)).tendsto.comp
      (((continuous_slidRay he.contDiff_profile.continuous m).comp (by fun_prop)).tendsto x)
  filter_upwards [hpt.eventually hev, ((hder.tendsto_slope.const_mul (s x)).eventually
    (lt_mem_nhds hd)), self_mem_nhdsWithin] with y hy hsl hne _
  rw [hy, show φ (S.point b m (5 / 2, y)) = φ (S.chart b (z, y)) by rw [← hray]; rfl]
  show 0 < s x * ((y - x) * g y)
  rw [slope_def_field, hzero, sub_zero] at hsl
  have hyx : (y - x) ≠ 0 := sub_ne_zero.2 hne
  calc (0 : ℝ) < s x * (g y / (y - x)) * (y - x) ^ 2 := mul_pos hsl (by positivity)
    _ = s x * ((y - x) * g y) := by field_simp

/-- On an arc of the screen, and on whatever of the old sheet is connected to it in the discs,
`φ' = φ = 1`. -/
theorem subset_screenArc (hm : m ∈ S.slopes b) {A : Set N} (hA : IsPreconnected A)
    (hAd : A ⊆ discSet P F₂.core F₂.disc ∩ φ ⁻¹' {1}) {z : N} (hz : z ∈ A)
    (hzK : z ∈ S.screenArc F₂ φ' b m) : A ⊆ S.screenArc F₂ φ' b m := by
  set K := S.screenArc F₂ φ' b m
  have hK : K ⊆ discSet P F₂.core F₂.disc ∩ φ ⁻¹' {1} := fun y hy => by
    obtain ⟨hyd, hy1⟩ := connectedComponentIn_subset _ _ hy
    exact ⟨hyd, (h.eventuallyEq y ⟨hyd.1.1, hy1⟩ (.inl hyd)).self_of_nhds.symm.trans hy1⟩
  have he := S.isSlideChart b
  obtain ⟨hr, har, -⟩ := he.top_edge
  obtain ⟨q₁, hq₁, hy₁, ha₁⟩ := he.exists_mem_topArc hm (y := S.reach b)
    ⟨by linarith [(he.slopes m hm).1], le_rfl⟩
  have hU : IsPreconnected (K ∪ A) := IsPreconnected.union z hzK hz
    isPreconnected_connectedComponentIn hA
  have hone : K ∪ A ⊆ φ' ⁻¹' {1} := fun y hy => h.arcs_kept y
    (union_subset hK hAd hy).1 (union_subset hK hAd hy).2
    ⟨S.point b m q₁, hU.subset_connectedComponentIn hy (union_subset hK hAd)
      (.inl (h.topArc_mem_screenArc hm hq₁ (by rw [hy₁, ha₁]))),
      (S.height_point_nonneg hm hq₁).2.2 (by rw [ha₁, har])⟩
  intro y hy
  rw [show K = connectedComponentIn (discSet P F₂.core F₂.disc ∩ φ' ⁻¹' {1}) z from
    connectedComponentIn_eq hzK]
  exact hU.subset_connectedComponentIn (.inr hz)
    (subset_inter (fun w hw => (union_subset hK hAd hw).1) hone) (.inr hy)

/-- The far side of an arc lies in the disc of the arc. -/
theorem farSide_subset (hm : m ∈ S.slopes b) :
    S.farSide F₂ φ' b m ⊆
      connectedComponentIn (discSet P F₂.core F₂.disc) (S.point b m (5 / 2, S.top b)) := by
  refine (connectedComponentIn_mono _ sdiff_subset).trans (le_of_eq ?_)
  exact F₂.eq_of_mem_discs (h.disc_mem_discs hm)
    (h.point_mem_disc hm (S.mem_slidStrip ⟨le_rfl, zero_le_one⟩))

variable [T2Space N]

/-- The arcs of the screen are closed. -/
theorem isClosed_screenArc (hm : m ∈ S.slopes b) : IsClosed (S.screenArc F₂ φ' b m) := by
  obtain ⟨hst, ha⟩ := S.top_mem_slidStrip hm
  rw [screenArc, connectedComponentIn_eq_image (show S.point b m (5 / 2, S.top b) ∈
    discSet P F₂.core F₂.disc ∩ φ' ⁻¹' {1} from
      ⟨h.point_mem hm hst, (h.topArc_mem_screen hm hst ha).1⟩)]
  exact (F₂.isCompact_discSet.isClosed.inter
    (isClosed_singleton.preimage h.isSheet.contMDiff.continuous)).isClosedEmbedding_subtypeVal
      |>.isClosedMap _ isClosed_connectedComponent

end IsSlid

end Frame.Slides

end Canon.Sutured

end
