import Canon.Other.Proofs.Lemmas.Manifold.Sutured.LevelIndex.Rounding.Gap
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.LevelIndex.Rounding.LineMove

/-!
# Where the suture of a thin cut crosses the lines

On each side of the rim the suture of a thin cut crosses the line of the window through a point of
the rim at most once before a quarter of the window; far from the rim it crosses each line of the
band once, and the crossings form continuous sections.

## Main definitions

* `Canon.Sutured.CutCollar.line`, `Canon.Sutured.CutCollar.bandLine`
* `Canon.Sutured.CutCollar.slide`

## Main results

* `Canon.Sutured.CutCollar.Bounds.IsGraph.exists_crossing`
* `Canon.Sutured.CutCollar.Bounds.IsGraph.exists_bandSection`
-/

noncomputable section

open Set Function Topology Canon.Sutured.Piece
open scoped Manifold ContDiff

namespace Canon.Sutured.CutCollar

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P : Piece N} {φ : N → ℂ} (C : CutCollar P φ)

/-- The middle half of the lines, as parameters in `(-1, 1)`. -/
def middle (s : ℝ) : Ioo (-1 : ℝ) 1 :=
  ⟨max (-(1 / 2)) (min (1 / 2) s), lt_of_lt_of_le (by norm_num) (le_max_left _ _),
    max_lt (by norm_num) (min_lt_of_left_lt (by norm_num))⟩

theorem middle_eq {s : ℝ} (hs : |s| ≤ 1 / 2) : (middle s).1 = s := by
  obtain ⟨h1, h2⟩ := abs_le.1 hs
  simp only [middle, min_eq_right h2, max_eq_right h1]

theorem middle_coe {s : Ioo (-1 : ℝ) 1} (hs : |s.1| ≤ 1 / 2) : middle s.1 = s :=
  Subtype.ext (middle_eq hs)

theorem continuous_middle : Continuous middle := by unfold middle; fun_prop

/-- The middle half of the line of the window through a point of the rim. -/
def line (v : P.rim φ × ℝ) : P.edge := C.window (v.1, middle v.2)

/-- The middle half of the line of the band through a point of the sutures. -/
def bandLine (v : P.sutures × ℝ) : P.edge := C.band (v.1, middle v.2)

theorem continuous_line : Continuous C.line :=
  C.isOpenEmbedding_window.continuous.comp
    (continuous_fst.prodMk (continuous_middle.comp continuous_snd))

theorem continuous_bandLine : Continuous C.bandLine :=
  C.isOpenEmbedding_band.continuous.comp
    (continuous_fst.prodMk (continuous_middle.comp continuous_snd))

/-- The part of the edge beyond the middle half of the window. -/
def farEdge : Set P.edge := (C.slab (Ioo (-(1 / 2) : ℝ) (1 / 2)))ᶜ

/-- The section of the band, at the parameter `s` of the window, that the straightened suture
follows between the wall of `2 ε / c`, at `a₁`, and the half of the window; tapered to zero at
`a`. -/
def slide (ε a a₁ : ℝ) (s : ℝ) : ℝ :=
  (max 0 (min 1 ((s - a) / (a₁ - a))) * C.crossAt ε (bend a (1 / 2) a₁ (1 / 4) (max s a₁)) -
    max 0 (min 1 ((-s - a) / (a₁ - a))) * C.crossAt ε (bend a (1 / 2) a₁ (1 / 4) (max (-s) a₁))) /
      C.margin

section Slide

variable {ε a a₁ : ℝ} (ha0 : 0 < a) (ha : a < a₁) (hb : a₁ < 1 / 2)
include ha0 ha hb

/-- The slide is continuous. -/
theorem continuous_slide : Continuous (C.slide ε a a₁) := by
  have hI : a₁ ∈ Ioo a (1 / 2) := ⟨ha, hb⟩
  have hw : Continuous (bend a (1 / 2) a₁ (1 / 4)) := by unfold bend; fun_prop
  have key : Continuous fun s => C.crossAt ε (bend a (1 / 2) a₁ (1 / 4) (max s a₁)) := by
    refine continuous_iff_continuousAt.2 fun s => ?_
    refine ContinuousAt.comp (g := C.crossAt ε)
      (f := fun u : ℝ => bend a (1 / 2) a₁ (1 / 4) (max u a₁)) ?_
      (hw.comp ((continuous_id (X := ℝ)).max (continuous_const (y := a₁)))).continuousAt
    refine C.continuousAt_crossAt ε (ne_of_gt ?_)
    rcases le_or_gt (1 / 2) (max s a₁) with h | h
    · rw [bend_of_right_le hI h]; linarith
    · rw [bend_eq_right hI ⟨le_max_right _ _, h.le⟩]
      have h2 : 0 < 1 / 2 - a₁ := sub_pos.2 hb
      have : (1 / 2 - max s a₁) * ((1 / 2 - 1 / 4) / (1 / 2 - a₁)) ≤ 1 / 4 := by
        rw [mul_div_assoc', div_le_iff₀ h2]
        nlinarith [le_max_right s a₁]
      linarith
  unfold slide
  exact ((((continuous_const.max (continuous_const.min
    ((continuous_id.sub continuous_const).div_const _))).mul key).sub
    ((continuous_const.max (continuous_const.min
      ((continuous_neg.sub continuous_const).div_const _))).mul (key.comp continuous_neg)))
    ).div_const _

omit ha0 hb in
/-- Within the wall the slide is zero. -/
theorem slide_of_abs_le {s : ℝ} (hs : |s| ≤ a) : C.slide ε a a₁ s = 0 := by
  obtain ⟨h1, h2⟩ := abs_le.1 hs
  have h : ∀ u : ℝ, u ≤ a → max 0 (min 1 ((u - a) / (a₁ - a))) = 0 := fun u hu =>
    max_eq_left ((min_le_right _ _).trans
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (sub_pos.2 ha).le))
  rw [slide, h s h2, h (-s) (by linarith)]
  simp

omit ha0 ha hb in
/-- The slide is odd. -/
theorem slide_neg (ε a a₁ s : ℝ) : C.slide ε a a₁ (-s) = -C.slide ε a a₁ s := by
  rw [slide, slide, neg_neg, ← neg_div, neg_sub]

omit hb in
/-- Beyond the wall the slide is the level over the margin. -/
theorem slide_eq {s : ℝ} (hs : a₁ ≤ s) :
    C.slide ε a a₁ s = C.crossAt ε (bend a (1 / 2) a₁ (1 / 4) s) / C.margin := by
  have h1 : max 0 (min 1 ((s - a) / (a₁ - a))) = 1 := by
    rw [min_eq_left ((one_le_div (sub_pos.2 ha)).2 (by linarith)), max_eq_right zero_le_one]
  have h2 : max 0 (min 1 ((-s - a) / (a₁ - a))) = 0 :=
    max_eq_left ((min_le_right _ _).trans
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (sub_pos.2 ha).le))
  rw [slide, h1, h2, max_eq_left hs, one_mul, zero_mul, sub_zero]

end Slide

namespace Bounds

variable {C} {B : C.Bounds} {c ε : ℝ}

/-- A thin cut and its graph over the part of the edge of large gauge. -/
structure IsGraph (B : C.Bounds) (c ε : ℝ) (η : P.edge → Ioo (-1 : ℝ) 1) : Prop where
  sheet : P.IsSheet φ
  thin : B.IsThin c ε
  continuousOn : ContinuousOn η {x | ε / c ≤ cutGauge φ x.1}
  isOnCut : ∀ x, ε / c ≤ cutGauge φ x.1 → IsOnCut C c ε x (η x)

/-- A thin cut has a graph. -/
theorem IsThin.exists_isGraph [T2Space N] (hB : B.IsThin c ε) (hφ : P.IsSheet φ) :
    ∃ η, IsGraph B c ε η := by
  obtain ⟨η, h1, h2⟩ := hB.exists_level hφ
  exact ⟨η, hφ, hB, h1, h2⟩

namespace IsGraph

variable {η : P.edge → Ioo (-1 : ℝ) 1} (h : IsGraph B c ε η)
include h

/-- The gap on the graph. -/
theorem continuousOn_gap :
    ContinuousOn (fun x => P.cutGap φ ε (C.collar (x, η x)))
      {x | ε / c ≤ cutGauge φ x.1} := by
  intro x hx
  exact (continuousAt_cutGap h.sheet
    ((h.isOnCut x hx).gauge_pos h.thin.width_pos).ne').comp_continuousWithinAt
      (f := fun x => C.collar (x, η x))
      (C.isOpenEmbedding_collar.continuous.continuousAt.comp_continuousWithinAt
        (f := fun x => (x, η x)) (continuousWithinAt_id.prodMk (h.continuousOn x hx)))

/-- Walls: positive, in order and near the rim. -/
theorem walls : 0 < C.wall (ε / c) ∧ C.wall (ε / c) < C.wall (2 * ε / c) ∧
    C.wall (2 * ε / c) ≤ 1 / 8 := by
  have hε := h.thin.width_pos
  have hc := h.thin.height_pos
  have hlt : ε / c < 2 * ε / c := div_lt_div_of_pos_right (by linarith) hc
  refine ⟨(C.wall_pos_lt (div_pos hε hc) h.thin.div_le_width).1, ?_,
    (C.wall_pos_lt (by positivity) h.thin.two_mul_div_le).2⟩
  refine div_lt_div_of_pos_right ?_ C.width_pos
  have hw : C.width ^ 2 < 1 := pow_lt_one₀ C.width_pos.le C.width_lt_one two_ne_zero
  refine Real.sqrt_lt_sqrt (mul_nonneg (div_pos hε hc).le ?_) ?_
  · linarith [h.thin.div_le_width]
  · nlinarith [h.thin.two_mul_div_le, mul_pos (sub_pos.2 hlt) (sub_pos.2 hw)]

/-- A point of the window from the wall on is in the graph. -/
theorem le_gauge_of_wall (l : P.rim φ) {s : Ioo (-1 : ℝ) 1} (hs : C.wall (ε / c) ≤ |s.1|) :
    ε / c ≤ cutGauge φ (C.window (l, s)).1 := by
  by_contra hlt
  exact ((C.gauge_window_lt_iff (div_pos h.thin.width_pos h.thin.height_pos) h.thin.div_le_width
    h.sheet l s).1 (not_le.1 hlt)).not_ge hs

/-- A point far from the rim is in the graph. -/
theorem le_gauge_of_farEdge {x : P.edge} (hx : x ∈ C.farEdge) : ε / c ≤ cutGauge φ x.1 := by
  by_cases hw : x ∈ range C.window
  · obtain ⟨⟨l, s⟩, rfl⟩ := hw
    refine h.le_gauge_of_wall l ?_
    by_contra hlt
    obtain ⟨-, h2, h3⟩ := h.walls
    exact hx (C.window_mem_slab_iff.2 (abs_lt.1 (by linarith [not_le.1 hlt])))
  · exact (h.thin.div_lt_cutGauge hw).le

/-- Far from the rim the level is small. -/
theorem abs_crossLevel_le {x : P.edge} (hx : x ∈ C.farEdge) :
    |crossLevel φ ε (C.collar (x, η x))| ≤ C.margin / 4 :=
  h.thin.abs_crossLevel_le h.sheet (h.isOnCut x (h.le_gauge_of_farEdge hx))
    (IsThin.width_le_of_notMem (J := Ioo (-(1 / 2) : ℝ) (1 / 2))
      (Ioo_subset_Ioo (by norm_num) (by norm_num)) hx)

/-- **Crossings of the window.** On one side `e` of the rim the gap changes sign once before a
quarter of the window. -/
theorem exists_crossing [T2Space N] {e : ℝ} (he : e = 1 ∨ e = -1) :
    ∃ Z : P.rim φ → ℝ, Continuous Z ∧ (∀ l, Z l ∈ Ioc (C.wall (2 * ε / c)) (1 / 4)) ∧
      ∀ l, ∀ t ∈ Icc (C.wall (ε / c)) (1 / 2),
        (t < Z l → e * P.cutGap φ ε (C.collar (C.line (l, e * t), η (C.line (l, e * t)))) < 0) ∧
        (Z l < t → Z l < 1 / 4 →
          0 < e * P.cutGap φ ε (C.collar (C.line (l, e * t), η (C.line (l, e * t))))) ∧
        (t = Z l → Z l < 1 / 4 →
          P.cutGap φ ε (C.collar (C.line (l, e * t), η (C.line (l, e * t)))) = 0) ∧
        (t = 1 / 4 →
          (0 < e * P.cutGap φ ε (C.collar (C.line (l, e * t), η (C.line (l, e * t)))) ↔
            Z l < 1 / 4)) := by
  have := compactSpace_rim h.sheet
  obtain ⟨ha0, ha, ha8⟩ := h.walls
  set a := C.wall (ε / c)
  set a₁ := C.wall (2 * ε / c)
  set f : P.rim φ × ℝ → ℝ := fun v =>
    e * P.cutGap φ ε (C.collar (C.line (v.1, e * v.2), η (C.line (v.1, e * v.2))))
  have hee : e * e = 1 := by rcases he with rfl | rfl <;> norm_num
  have hne : e ≠ 0 := fun h0 => by simp [h0] at hee
  have habs : ∀ {t : ℝ}, t ∈ Icc a (1 / 2) → (middle (e * t)).1 = e * t ∧ |e * t| = t := by
    intro t ht
    have ht0 : |e * t| = t := by
      rw [abs_mul, show |e| = 1 by rcases he with rfl | rfl <;> simp, one_mul,
        abs_of_pos (ha0.trans_le ht.1)]
    exact ⟨middle_eq (ht0.trans_le ht.2), ht0⟩
  have hD : ∀ {l t}, t ∈ Icc a (1 / 2) → ε / c ≤ cutGauge φ (C.line (l, e * t)).1 := fun {l t} ht =>
    h.le_gauge_of_wall l (by rw [(habs ht).1, (habs ht).2]; exact ht.1)
  have hon : ∀ {l t}, t ∈ Icc a (1 / 2) →
      IsOnCut C c ε (C.line (l, e * t)) (η (C.line (l, e * t))) := fun ht => h.isOnCut _ (hD ht)
  have hcont : ContinuousOn f (univ ×ˢ Icc a (1 / 2)) :=
    continuousOn_const.mul (h.continuousOn_gap.comp
      (C.continuous_line.comp
        (continuous_fst.prodMk (continuous_const.mul continuous_snd))).continuousOn
      fun v hv => hD hv.2)
  -- negative near the wall, and one change
  have hnear : ∀ {l t}, t ∈ Icc a a₁ → f (l, t) < 0 := fun {l t} ht => by
    have ht' : t ∈ Icc a (1 / 2) := ⟨ht.1, by linarith [ht.2]⟩
    have := h.thin.cutGap_mul_neg_near h.sheet (s := middle (e * t)) (hon (l := l) ht')
      (by rw [(habs ht').1, (habs ht').2]; exact ht.2)
    rw [(habs ht').1] at this
    simp only [f, line] at this ⊢
    rcases he with rfl | rfl <;> nlinarith [ha0.trans_le ht.1]
  have hone : ∀ {l t t'}, t ∈ Icc a (1 / 2) → t' ∈ Icc a (1 / 2) → t < t' → 0 ≤ f (l, t) →
      0 < f (l, t') := fun {l t t'} ht ht' htt hf => by
    have := h.thin.cutGap_mul_pos h.sheet (s := middle (e * t)) (s' := middle (e * t'))
      (hon (l := l) ht) (hon (l := l) ht')
      (by rw [(habs ht).1, (habs ht').1]
          rcases he with rfl | rfl <;> nlinarith [ha0.trans_le ht.1, ha0.trans_le ht'.1])
      (by rw [(habs ht).1, (habs ht').1, (habs ht).2, (habs ht').2]; exact htt)
      (by
        rw [(habs ht).1]
        simp only [f, line] at hf ⊢
        rcases he with rfl | rfl <;> nlinarith [ha0.trans_le ht.1])
    rw [(habs ht').1] at this
    simp only [f, line] at this ⊢
    rcases he with rfl | rfl <;> nlinarith [ha0.trans_le ht'.1]
  have hq : (1 / 4 : ℝ) ∈ Icc a (1 / 2) := ⟨by linarith, by norm_num⟩
  have hex : ∀ l, ∃ t ∈ Icc a₁ (1 / 4 : ℝ),
      0 ≤ f (l, 1 / 4) ∧ f (l, t) = 0 ∨ t = 1 / 4 ∧ f (l, 1 / 4) ≤ 0 := fun l => by
    rcases le_total (f (l, 1 / 4)) 0 with hle | hle
    · exact ⟨1 / 4, ⟨by linarith, le_rfl⟩, Or.inr ⟨rfl, hle⟩⟩
    obtain ⟨t, ht, hft⟩ := intermediate_value_Icc (f := fun t => f (l, t))
      (by linarith : a₁ ≤ 1 / 4)
      (hcont.comp (continuous_const.prodMk continuous_id).continuousOn
        fun t ht => ⟨mem_univ _, ha.le.trans ht.1, by linarith [ht.2]⟩)
      ⟨(hnear (l := l) ⟨ha.le, le_rfl⟩).le, hle⟩
    exact ⟨t, ht, Or.inl ⟨hle, hft⟩⟩
  choose Z hZI hZ using hex
  have huniq : ∀ l, ∀ t ∈ Icc a₁ (1 / 4 : ℝ),
      (0 ≤ f (l, 1 / 4) ∧ f (l, t) = 0 ∨ t = 1 / 4 ∧ f (l, 1 / 4) ≤ 0) → t = Z l := by
    have key : ∀ l, ∀ t ∈ Icc a₁ (1 / 4 : ℝ), ∀ t' ∈ Icc a₁ (1 / 4 : ℝ),
        (0 ≤ f (l, 1 / 4) ∧ f (l, t) = 0 ∨ t = 1 / 4 ∧ f (l, 1 / 4) ≤ 0) →
        (0 ≤ f (l, 1 / 4) ∧ f (l, t') = 0 ∨ t' = 1 / 4 ∧ f (l, 1 / 4) ≤ 0) → ¬ t < t' := by
      intro l t ht t' ht' h1 h2 hlt
      have hI : t ∈ Icc a (1 / 2) := ⟨ha.le.trans ht.1, by linarith [ht.2]⟩
      rcases h1 with ⟨-, h1⟩ | ⟨rfl, -⟩
      · have h3 := hone (l := l) hI ⟨ha.le.trans ht'.1, by linarith [ht'.2]⟩ hlt h1.ge
        rcases h2 with ⟨-, h2⟩ | ⟨rfl, h2⟩ <;> linarith
      · linarith [ht'.2]
    exact fun l t ht h1 => le_antisymm (not_lt.1 fun hlt => key l _ (hZI l) t ht (hZ l) h1 hlt)
      (not_lt.1 fun hlt => key l t ht _ (hZI l) h1 (hZ l) hlt)
  have hclosed : IsClosed {v : P.rim φ × ℝ | v.2 ∈ Icc a₁ (1 / 4 : ℝ) ∧
      (0 ≤ f (v.1, 1 / 4) ∧ f (v.1, v.2) = 0 ∨ v.2 = 1 / 4 ∧ f (v.1, 1 / 4) ≤ 0)} := by
    have hS : IsClosed (univ ×ˢ Icc a₁ (1 / 4) : Set (P.rim φ × ℝ)) :=
      isClosed_univ.prod isClosed_Icc
    have hc0 : Continuous fun v : P.rim φ × ℝ => f (v.1, 1 / 4) :=
      hcont.comp_continuous (continuous_fst.prodMk continuous_const) fun v => ⟨mem_univ _, hq⟩
    have hc1 : IsClosed {v : P.rim φ × ℝ | v ∈ univ ×ˢ Icc a₁ (1 / 4) ∧ f v = 0} :=
      (hcont.mono (prod_mono subset_rfl (Icc_subset_Icc ha.le (by norm_num)))
        ).preimage_isClosed_of_isClosed hS isClosed_singleton
    have hc2 : IsClosed {v : P.rim φ × ℝ | v.2 = 1 / 4 ∧ f (v.1, 1 / 4) ≤ 0} :=
      (isClosed_eq continuous_snd continuous_const).inter (isClosed_le hc0 continuous_const)
    have heq := ((isClosed_le (continuous_const (y := (0 : ℝ))) hc0).inter hc1).union (hS.inter hc2)
    convert heq using 1
    ext v
    simp only [mem_ofPred_eq, mem_union, mem_inter_iff, mem_prod, mem_univ, true_and]
    tauto
  have hlow : ∀ l, a₁ < Z l := fun l => (hZI l).1.lt_of_ne fun heq => by
    rcases hZ l with ⟨-, h0⟩ | ⟨h0, -⟩
    · linarith [hnear (l := l) (t := Z l) ⟨ha.le.trans (hZI l).1, heq.ge⟩]
    · linarith
  refine ⟨Z, continuous_of_isClosed_graph isCompact_Icc hZI hclosed (fun l => ⟨hZI l, hZ l⟩)
    (fun l t ht hv => huniq l t ht hv.2), fun l => ⟨hlow l, (hZI l).2⟩, fun l t ht => ?_⟩
  have hZI' : Z l ∈ Icc a (1 / 2) := ⟨ha.le.trans (hZI l).1, by linarith [(hZI l).2]⟩
  have hzero : Z l < 1 / 4 → f (l, Z l) = 0 := fun hlt => by
    rcases hZ l with ⟨-, h0⟩ | ⟨h0, -⟩
    · exact h0
    · linarith
  refine ⟨fun hlt => ?_, fun hlt h4 => hone hZI' ht hlt (hzero h4).ge,
    fun heq h4 => ?_, fun heq => ?_⟩
  · by_contra hf
    have hpos := hone (l := l) ht hZI' hlt (not_lt.1 hf)
    rcases hZ l with ⟨-, h0⟩ | ⟨h0, h0'⟩
    · linarith
    · rw [← h0] at h0'; linarith
  · subst heq
    exact (mul_eq_zero.1 (hzero h4)).resolve_left hne
  · subst heq
    refine ⟨fun hpos => (hZI l).2.lt_of_ne fun h4 => ?_, fun h4 => hone hZI' hq h4 (hzero h4).ge⟩
    rcases hZ l with ⟨-, h0⟩ | ⟨-, h0⟩
    · rw [h4] at h0
      exact hpos.ne' h0
    · exact hpos.not_ge h0

/-- The slide stays in the middle half of the band. -/
theorem abs_slide_le (l : P.rim φ) {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |C.slide ε (C.wall (ε / c)) (C.wall (2 * ε / c)) u| ≤ 1 / 4 := by
  obtain ⟨ha0, ha, ha8⟩ := h.walls
  have hm := C.margin_pos
  wlog hu0 : 0 ≤ u generalizing u
  · have := this (u := -u) (by rwa [abs_neg]) (by linarith)
    rwa [C.slide_neg, abs_neg] at this
  replace hu : u ≤ 1 / 2 := (le_abs_self u).trans hu
  set k := bend (C.wall (ε / c)) (1 / 2) (C.wall (2 * ε / c)) (1 / 4)
  have hI : C.wall (2 * ε / c) ∈ Ioo (C.wall (ε / c)) (1 / 2) := ⟨ha, by linarith⟩
  have hq4 : (1 / 4 : ℝ) ∈ Ioo (C.wall (ε / c)) (1 / 2) := ⟨by linarith, by norm_num⟩
  have hk : ∀ r ∈ Icc (C.wall (2 * ε / c)) (1 / 2), k r ∈ Icc (1 / 4 : ℝ) (1 / 2) := fun r hr =>
    ⟨(bend_apply hI).symm.trans_le ((bend_strictMono hI hq4).monotone hr.1),
      (bend_mem_Icc hI hq4 ⟨hI.1.le.trans hr.1, hr.2⟩).2⟩
  obtain ⟨h1, h2⟩ := hk (max u (C.wall (2 * ε / c))) ⟨le_max_right _ _, max_le hu (by linarith)⟩
  have hlev := h.thin.abs_crossAt_le h.sheet l (s := ⟨k (max u (C.wall (2 * ε / c))),
    by linarith, by linarith⟩) (h1.trans (le_abs_self _))
  rw [slide, show max 0 (min 1 ((-u - C.wall (ε / c)) /
      (C.wall (2 * ε / c) - C.wall (ε / c)))) = 0 from
    max_eq_left ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith)
      (sub_pos.2 ha).le)), zero_mul, sub_zero, abs_div, abs_mul, abs_of_pos hm,
    abs_of_nonneg (le_max_left (0 : ℝ) _), div_le_iff₀ hm]
  refine (mul_le_of_le_one_left (abs_nonneg _) (max_le zero_le_one (min_le_left _ _))).trans ?_
  exact hlev.trans (by linarith)

/-- **Crossings of the band.** There is a continuous section of the band that follows the slide in
the middle half of the window and the crossing beyond. -/
theorem exists_bandSection [T2Space N] :
    ∃ δ : P.sutures → ℝ, Continuous δ ∧ (∀ p, δ p ∈ Icc (-(1 / 4)) (1 / 4 : ℝ)) ∧
      (∀ p : P.sutures, C.bandLine (p, 0) ∉ C.farEdge →
        δ p = C.slide ε (C.wall (ε / c)) (C.wall (2 * ε / c)) ((φ p.1).im / C.width)) ∧
      ∀ p : P.sutures, C.bandLine (p, 0) ∈ C.farEdge → ∀ s : Ioo (-1 : ℝ) 1,
        P.cutGap φ ε (C.collar (C.band (p, s), η (C.band (p, s)))) = 0 ↔ s.1 = δ p := by
  classical
  have := isCompact_iff_compactSpace.1 P.isCompact_sutures
  obtain ⟨ha0, ha, ha8⟩ := h.walls
  have hm := C.margin_pos
  set qs := C.slide ε (C.wall (ε / c)) (C.wall (2 * ε / c))
  have hzero : middle 0 = ⟨0, by norm_num⟩ := Subtype.ext (middle_eq (by norm_num))
  have hval : ∀ p : P.sutures, (C.bandLine (p, 0)).1 = p.1 := fun p => by
    rw [bandLine, hzero, C.band_zero]
  have hJ : Ioo (-(1 / 2) : ℝ) (1 / 2) ⊆ Ioo (-1) 1 := Ioo_subset_Ioo (by norm_num) (by norm_num)
  -- far from the rim
  set F : Set P.sutures := {p | C.bandLine (p, 0) ∈ C.farEdge}
  have hF : IsClosed F := ((C.isOpen_slab h.sheet isOpen_Ioo).isClosed_compl).preimage
    (C.continuous_bandLine.comp (continuous_id.prodMk continuous_const))
  have hline : ∀ p ∈ F, ∀ s : Ioo (-1 : ℝ) 1, C.band (p, s) ∈ C.farEdge := fun p hp s hs =>
    hp (by exact C.band_mem_slab hJ (middle 0) hs)
  set G : P.sutures × Ioo (-1 : ℝ) 1 → ℝ := fun v =>
    P.cutGap φ ε (C.collar (C.band v, η (C.band v)))
  have hGc : ContinuousOn G (F ×ˢ univ) :=
    h.continuousOn_gap.comp C.isOpenEmbedding_band.continuous.continuousOn
      fun v hv => h.le_gauge_of_farEdge (hline _ hv.1 _)
  have hsign : ∀ p r u, P.sign (C.collar (C.band (p, r), u)) = C.margin * r := fun p r u => by
    have : |P.sign (C.band (p, r)).1| < C.margin := by
      rw [C.sign_band, abs_mul, abs_of_pos hm]
      exact mul_lt_of_lt_one_right hm (abs_lt.2 r.2)
    rw [C.sign_collar_eq _ u this, C.sign_band]
  have hb : ∀ p ∈ F, ∀ s : Ioo (-1 : ℝ) 1, |C.margin * s - G (p, s)| ≤ C.margin / 4 :=
    fun p hp s => by
      have := h.abs_crossLevel_le (hline p hp s)
      simpa only [G, cutGap, hsign, sub_sub_cancel] using this
  have hinj : ∀ p ∈ F, ∀ s s' : Ioo (-1 : ℝ) 1, G (p, s) = 0 → G (p, s') = 0 → s = s' := by
    intro p hp s s' h0 h0'
    have hon := fun u => h.isOnCut _ (h.le_gauge_of_farEdge (hline p hp u))
    rcases lt_trichotomy s.1 s'.1 with hlt | heq | hlt
    · exact absurd (h0.trans h0'.symm)
        (h.thin.cutGap_band_lt h.sheet (hon s) (hon s') hlt).ne
    · exact Subtype.ext heq
    · exact absurd (h0'.trans h0.symm)
        (h.thin.cutGap_band_lt h.sheet (hon s') (hon s) hlt).ne
  have hex : ∀ p : F, ∃ s ∈ Icc (-(1 / 4)) (1 / 4 : ℝ), G (p.1, middle s) = 0 := fun p => by
    have h1 := abs_le.1 (hb p.1 p.2 (middle (-(1 / 4))))
    have h2 := abs_le.1 (hb p.1 p.2 (middle (1 / 4)))
    rw [middle_eq (by norm_num [abs_le])] at h1 h2
    exact intermediate_value_Icc (f := fun s => G (p.1, middle s)) (by norm_num)
      (hGc.comp (continuous_const.prodMk continuous_middle).continuousOn
        fun s _ => ⟨p.2, mem_univ _⟩) ⟨by linarith, by linarith⟩
  choose σ hσI hσ using hex
  have hσiff : ∀ (p : F) (s : Ioo (-1 : ℝ) 1), G (p.1, s) = 0 ↔ s.1 = σ p := fun p s => by
    have hm' := middle_eq (abs_le.2 ⟨(hσI p).1.trans' (by norm_num), (hσI p).2.trans (by norm_num)⟩)
    refine ⟨fun h0 => (congrArg Subtype.val (hinj p.1 p.2 s _ h0 (hσ p))).trans hm', fun hs => ?_⟩
    rw [show s = middle (σ p) from Subtype.ext (hs.trans hm'.symm)]
    exact hσ p
  have hσc : Continuous σ := by
    refine continuous_of_isClosed_graph isCompact_Icc hσI
      (G := {v : F × ℝ | G (v.1.1, middle v.2) = 0}) ?_ hσ fun p t ht h0 => ?_
    · exact isClosed_eq (hGc.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_middle.comp continuous_snd)) fun v => ⟨v.1.2, mem_univ _⟩) continuous_const
    · have := (hσiff p _).1 h0
      rwa [middle_eq (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)] at this
  let δ : P.sutures → ℝ := fun p => if hp : p ∈ F then σ ⟨p, hp⟩ else qs ((φ p.1).im / C.width)
  set S : Set P.sutures := {p | C.bandLine (p, 0) ∈ C.slab (Icc (-(1 / 2) : ℝ) (1 / 2))}
  have hS : IsClosed S := (C.isClosed_slab h.sheet (by norm_num) (by norm_num)).preimage
    (C.continuous_bandLine.comp (continuous_id.prodMk continuous_const))
  have hSslide : ∀ p ∈ S, δ p = qs ((φ p.1).im / C.width) := fun p hp => by
    by_cases hpF : p ∈ F
    · obtain ⟨l, s, hls, hs⟩ := C.exists_eq_window_of_mem_slab
        (Icc_subset_Ioo (by norm_num) (by norm_num)) hp
      have hs2 : |s.1| = 1 / 2 := (abs_le.2 hs).antisymm (not_lt.1 fun hlt =>
        hpF (hls ▸ C.window_mem_slab_iff.2 (abs_lt.1 hlt)))
      have hsv : (φ p.1).im / C.width = s := by
        rw [← hval p, ← hls, C.im_window, mul_div_cancel_left₀ _ C.width_pos.ne']
      have hqs : qs s = C.crossAt ε s / C.margin := by
        have hI : C.wall (2 * ε / c) ∈ Ioo (C.wall (ε / c)) (1 / 2) := ⟨ha, by linarith⟩
        rcases (abs_eq (by norm_num)).1 hs2 with e | e
        · rw [e]
          exact (C.slide_eq ha0 ha (by linarith)).trans (by rw [bend_of_right_le hI le_rfl])
        · rw [e, show qs (-(1 / 2)) = -qs (1 / 2) from C.slide_neg .., C.crossAt_neg, neg_div]
          exact congrArg Neg.neg
            ((C.slide_eq ha0 ha (by linarith)).trans (by rw [bend_of_right_le hI le_rfl]))
      simp only [δ, dif_pos hpF]
      rw [hsv, hqs]
      have hle := h.thin.abs_crossAt_le h.sheet l (s := s) (by rw [hs2]; norm_num)
      have hr : |C.crossAt ε s / C.margin| < 1 := by
        rw [abs_div, abs_of_pos hm, div_lt_one hm]; linarith
      refine ((hσiff ⟨p, hpF⟩ ⟨_, abs_lt.1 hr⟩).1 ?_).symm
      have hw : C.band (p, middle 0) ∈ range C.window := ⟨_, hls⟩
      have he := C.apply_band_eq (s' := ⟨_, abs_lt.1 hr⟩) hw
      have hw' : C.band (p, ⟨C.crossAt ε s / C.margin, abs_lt.1 hr⟩) ∈ range C.window := by
        rw [C.mem_range_window_iff] at hw ⊢
        rwa [he]
      have ht := (h.isOnCut _ (h.le_gauge_of_farEdge (hline p hpF
        ⟨C.crossAt ε s / C.margin, abs_lt.1 hr⟩))).pos.le
      show P.cutGap φ ε _ = 0
      rw [cutGap, hsign, crossLevel_eq_of_mem hw' ht]
      simp only [cutGauge, he]
      rw [show C.band (p, middle 0) = C.window (l, s) from hls.symm, C.im_window,
        show Complex.normSq (φ (C.window (l, s)).1 - 1) = _ from C.gauge_window h.sheet l s]
      simp only [crossAt]
      field_simp
      ring
    · simp only [δ, dif_neg hpF]
  have hcover : (univ : Set P.sutures) ⊆ F ∪ S := fun p _ => by
    refine or_iff_not_imp_left.2 fun hp => ?_
    have hp' : C.bandLine (p, 0) ∈ C.slab (Ioo (-(1 / 2) : ℝ) (1 / 2)) := not_not.1 hp
    exact ⟨hp'.1, Ioo_subset_Icc_self hp'.2⟩
  have hδc : Continuous δ := by
    refine continuousOn_univ.1 (ContinuousOn.mono ?_ hcover)
    refine ContinuousOn.union_of_isClosed ?_ ?_ hF hS
    · rw [continuousOn_iff_continuous_domRestrict]
      exact hσc.congr fun p => by simp only [δ, Set.domRestrict_apply, dif_pos p.2]
    · exact ((C.continuous_slide ha0 ha (by linarith)).comp ((Complex.continuous_im.comp
        (h.sheet.contMDiff.continuous.comp continuous_subtype_val)).div_const _)
          ).continuousOn.congr hSslide
  refine ⟨δ, hδc, fun p => ?_, fun p hp => dif_neg hp, fun p hp s => ?_⟩
  · by_cases hp : p ∈ F
    · simp only [δ, dif_pos hp]; exact hσI _
    simp only [δ, dif_neg hp]
    have hp' : C.bandLine (p, 0) ∈ C.slab (Ioo (-(1 / 2) : ℝ) (1 / 2)) := not_not.1 hp
    obtain ⟨l, s, hls, hs⟩ := C.exists_eq_window_of_mem_slab hJ hp'
    rw [← hval p, ← hls, C.im_window, mul_div_cancel_left₀ _ C.width_pos.ne']
    exact abs_le.1 (h.abs_slide_le l (abs_le.2 ⟨hs.1.le, hs.2.le⟩))
  · show G (p, s) = 0 ↔ _
    rw [show δ p = σ ⟨p, hp⟩ from dif_pos hp]
    exact hσiff ⟨p, hp⟩ s

end IsGraph

end Bounds

end Canon.Sutured.CutCollar

end
