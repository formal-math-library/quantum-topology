import Canon.Other.Proofs.Lemmas.Manifold.Sutured.LevelIndex.Rounding.Wall

/-!
# The suture function on the graph of a thin cut

The gap is the suture function less the level it is compared with. On the graph over the edge it
has the sign of the cut suture function, along each line of the window it changes sign once away
from the rim, and along each line of the band far from the rim it increases.

## Main definitions

* `Canon.Sutured.Piece.cutGap`
-/

noncomputable section

open Set Function Topology Canon.Sutured.Piece
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- The suture function less the level with which it is compared on the cut of width `ε`. -/
def Piece.cutGap (P : Piece N) (φ : N → ℂ) (ε : ℝ) (x : N) : ℝ :=
  P.sign x - CutCollar.Bounds.crossLevel φ ε x

namespace CutCollar.Bounds

variable {P : Piece N} {φ : N → ℂ} {C : CutCollar P φ} {B : C.Bounds} {c ε : ℝ}

/-- On the cut the suture function of the cut is the gauge times the gap. -/
theorem IsOnCut.cutSign_eq {x : P.edge} {t : Ioo (-1 : ℝ) 1} (h : IsOnCut C c ε x t)
    (hε : 0 < ε) :
    P.cutSign φ (C.collar (x, t)) =
      cutGauge φ (C.collar (x, t)) * P.cutGap φ ε (C.collar (x, t)) := by
  have hD := (h.gauge_pos hε).ne'
  rw [cutSign, cutGap, crossLevel, C.height_collar, mul_sub]
  congr 1
  conv_rhs => rw [← h.eq]
  field_simp

/-- On the cut the suture function of the cut vanishes with the gap. -/
theorem IsOnCut.cutSign_eq_zero_iff {x : P.edge} {t : Ioo (-1 : ℝ) 1} (h : IsOnCut C c ε x t)
    (hε : 0 < ε) :
    P.cutSign φ (C.collar (x, t)) = 0 ↔ P.cutGap φ ε (C.collar (x, t)) = 0 := by
  rw [h.cutSign_eq hε, mul_eq_zero, or_iff_right (h.gauge_pos hε).ne']

/-- The gap is continuous off the sheet. -/
theorem continuousAt_cutGap (hφ : P.IsSheet φ) {z : N} (hz : cutGauge φ z ≠ 0) :
    ContinuousAt (P.cutGap φ ε) z :=
  P.continuous_sign.continuousAt.sub <|
    ((continuous_const.mul (Complex.continuous_im.comp hφ.contMDiff.continuous)).continuousAt).div
      ((contMDiff_cutGauge hφ.contMDiff).continuous.continuousAt.pow 2) (pow_ne_zero 2 hz)

namespace IsThin

variable (hB : B.IsThin c ε)
include hB

/-- Twice the gauge of a wall is small. -/
theorem two_mul_div_le : 2 * ε / c ≤ C.width ^ 2 / 64 := by
  rw [div_le_iff₀ hB.height_pos]
  nlinarith [hB.width_height, hB.width_pos]

/-- The gauge of a wall is small. -/
theorem div_le_width : ε / c ≤ C.width ^ 2 / 64 :=
  le_trans (div_le_div_of_nonneg_right (by linarith [hB.width_pos]) hB.height_pos.le)
    hB.two_mul_div_le

/-- Over an edge point of large gauge the gauge times the height climbs along the collar. -/
theorem mul_height_lt {x : P.edge} (hx : ε / c ≤ cutGauge φ x.1) {t t' : Ioo (-1 : ℝ) 1}
    (ht : 0 ≤ t.1) (htt : t.1 < t'.1) (ht' : C.depth * t' ≤ 2 * c) :
    cutGauge φ (C.collar (x, t)) * (C.depth * t) <
      cutGauge φ (C.collar (x, t')) * (C.depth * t') := by
  have hd := C.depth_pos
  by_cases hxw : x ∈ range C.window
  · rw [show cutGauge φ (C.collar (x, t)) = cutGauge φ x.1 by
        simp only [cutGauge, C.apply_collar_of_mem hxw ht],
      show cutGauge φ (C.collar (x, t')) = cutGauge φ x.1 by
        simp only [cutGauge, C.apply_collar_of_mem hxw (ht.trans htt.le)]]
    exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left htt hd)
      (lt_of_lt_of_le (div_pos hB.width_pos hB.height_pos) hx)
  · have h1 := C.gauge_collar x t' hxw (ht.trans htt.le)
    have h2 := (abs_le.1 (B.gauge_collar x t' t)).1
    rw [abs_of_pos (sub_pos.2 htt)] at h2
    have hK : 0 < B.speed := zero_lt_one.trans_le B.one_le_speed
    have h3 : t.1 * B.speed ≤ C.width ^ 2 / 4 := by
      refine le_of_mul_le_mul_left ?_ hd
      nlinarith [hB.height_speed, mul_le_mul_of_nonneg_right ht' hK.le,
        mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right htt hK) hd]
    nlinarith [mul_pos (mul_pos hd (sub_pos.2 htt)) (pow_pos C.width_pos 2),
      mul_le_mul_of_nonneg_left h1 (mul_pos hd (sub_pos.2 htt)).le,
      mul_le_mul_of_nonneg_left h2 (mul_nonneg hd.le ht),
      mul_le_mul_of_nonneg_left h3 (mul_pos hd (sub_pos.2 htt)).le]

/-- The graph of the cut over the part of the edge of large gauge. -/
theorem exists_level [T2Space N] (hφ : P.IsSheet φ) :
    ∃ η : P.edge → Ioo (-1 : ℝ) 1, ContinuousOn η {x | ε / c ≤ cutGauge φ x.1} ∧
      ∀ x, ε / c ≤ cutGauge φ x.1 → IsOnCut C c ε x (η x) := by
  classical
  have hd := C.depth_pos
  obtain ⟨e, he⟩ := hB.exists_project hφ
  let η : P.edge → Ioo (-1 : ℝ) 1 := fun x =>
    if h : ε / c ≤ cutGauge φ x.1 then (he (e.symm ⟨x, h⟩)).choose else ⟨0, by norm_num⟩
  have hη : ∀ x (h : ε / c ≤ cutGauge φ x.1), IsOnCut C c ε x (η x) ∧
      (η x).1 = P.height (e.symm ⟨x, h⟩).1 / C.depth := fun x h => by
    obtain ⟨h1, h2⟩ := (he (e.symm ⟨x, h⟩)).choose_spec
    simp only [η, dif_pos h]
    generalize (he (e.symm ⟨x, h⟩)).choose = u at h1 h2 ⊢
    simp only [e.apply_symm_apply] at h1 h2
    refine ⟨h1, ?_⟩
    conv_rhs => rw [← h2, C.height_collar, mul_div_cancel_left₀ _ hd.ne']
  refine ⟨η, ?_, fun x h => (hη x h).1⟩
  rw [continuousOn_iff_continuous_domRestrict]
  refine Continuous.congr (f := fun x : {x : P.edge // ε / c ≤ cutGauge φ x.1} =>
    (⟨P.height (e.symm x).1 / C.depth, (hη x.1 x.2).2 ▸ (η x.1).2⟩ : Ioo (-1 : ℝ) 1)) ?_
    fun x => Subtype.ext (hη x.1 x.2).2.symm
  exact ((P.continuous_height.comp (continuous_subtype_val.comp e.symm.continuous)).div_const
    _).subtype_mk _

omit hB in
/-- Over the window near the sutures the gap is the suture function less the level. -/
theorem cutGap_window (hφ : P.IsSheet φ) {l : P.rim φ} {s t : Ioo (-1 : ℝ) 1} (ht : 0 ≤ t.1)
    (hl : |P.sign l.1| < C.margin) :
    P.cutGap φ ε (C.collar (C.window (l, s), t)) = P.sign l.1 - C.crossAt ε s := by
  rw [cutGap, C.sign_collar_window_eq s t hl, C.crossLevel_window hφ ε l s ht]

/-- Away from the rim on the positive side the level of comparison falls. -/
theorem crossAt_lt (hφ : P.IsSheet φ) (l : P.rim φ) {s s' : Ioo (-1 : ℝ) 1} (hs : 0 < s.1)
    (hss : s.1 < s'.1) : C.crossAt ε s' < C.crossAt ε s := by
  have hw := C.width_pos
  have hq : ∀ r : Ioo (-1 : ℝ) 1, 0 < r.1 → C.crossAt ε r =
      ε * (|(φ (C.window (l, r)).1).im| / cutGauge φ (C.window (l, r)).1 ^ 2) := fun r hr => by
    rw [crossAt, C.gauge_window hφ, C.im_window, abs_of_pos (mul_pos hw hr), mul_div_assoc]
  rw [hq s hs, hq s' (hs.trans hss)]
  refine mul_lt_mul_of_pos_left ?_ hB.width_pos
  have hv : |(φ (C.window (l, s)).1).im| < |(φ (C.window (l, s')).1).im| := by
    rw [C.im_window, C.im_window, abs_of_pos (mul_pos hw hs),
      abs_of_pos (mul_pos hw (hs.trans hss))]
    exact mul_lt_mul_of_pos_left hss hw
  have h0 : (φ (C.window (l, s)).1).im ≠ 0 := by
    rw [C.im_window]; exact (mul_pos hw hs).ne'
  have hgap := inv_cube_sub_le_im_div_gauge_sq (CutCollar.norm_eq_one hφ _)
    (CutCollar.norm_eq_one hφ _) (C.re_window_pos l s) (C.re_window_pos l s') h0 hv.le
  have := one_div_lt_one_div_of_lt (pow_pos (abs_pos.2 h0) 3)
    (pow_lt_pow_left₀ hv (abs_nonneg _) three_ne_zero)
  simp only [cutGauge]
  linarith

/-- The level of comparison is small from a quarter of the window on. -/
theorem abs_crossAt_le (hφ : P.IsSheet φ) (l : P.rim φ) {s : Ioo (-1 : ℝ) 1}
    (hs : 1 / 4 ≤ |s.1|) : |C.crossAt ε s| ≤ C.margin / 4 := by
  have hv : C.width / 4 ≤ |(φ (C.window (l, s)).1).im| := by
    rw [C.im_window, abs_mul, abs_of_pos C.width_pos]
    nlinarith [C.width_pos]
  have hx : ε / c ≤ cutGauge φ (C.window (l, s)).1 := by
    refine le_trans ?_ (sq_im_le_normSq_sub_one _)
    rw [← sq_abs]
    nlinarith [hB.div_le_width, C.width_pos]
  obtain ⟨t, ht⟩ := hB.exists_isOnCut hφ hx
  rw [← C.crossLevel_window hφ ε l s ht.pos.le]
  exact hB.abs_crossLevel_le hφ ht fun _ => hv

/-- Within twice the gauge of the wall the gap and the parameter have opposite signs. -/
theorem cutGap_mul_neg_near (hφ : P.IsSheet φ) {l : P.rim φ} {s t : Ioo (-1 : ℝ) 1}
    (h : IsOnCut C c ε (C.window (l, s)) t) (hs : |s.1| ≤ C.wall (2 * ε / c)) :
    P.cutGap φ ε (C.collar (C.window (l, s), t)) * s.1 < 0 := by
  have hε := hB.width_pos
  have hc := hB.height_pos
  have hg := (C.gauge_window_le_iff (by positivity) hB.two_mul_div_le hφ l s).2 hs
  obtain ⟨hD, he⟩ := h.depth_mul_eq hε ⟨_, rfl⟩
  have hh : c / 2 ≤ P.height (C.collar (C.window (l, s), t)) := by
    rw [C.height_collar, he, le_div_iff₀ hD]
    rw [le_div_iff₀ hc] at hg
    linarith
  have := hB.cutSign_mul_im_neg hφ (z := C.collar (C.window (l, s), t)) (by
    rw [cutHeight, C.height_collar, h.eq, sub_self]) hh
  rw [h.cutSign_eq hε, C.apply_collar l s t h.pos.le, C.im_window] at this
  have hD' := h.gauge_pos hε
  nlinarith [C.width_pos, mul_pos hD' C.width_pos]

/-- Away from the rim the gap changes sign once. -/
theorem cutGap_mul_pos (hφ : P.IsSheet φ) {l : P.rim φ} {s s' t t' : Ioo (-1 : ℝ) 1}
    (h : IsOnCut C c ε (C.window (l, s)) t) (h' : IsOnCut C c ε (C.window (l, s')) t')
    (hside : 0 < s.1 * s'.1) (hlt : |s.1| < |s'.1|)
    (hc : 0 ≤ P.cutGap φ ε (C.collar (C.window (l, s), t)) * s.1) :
    0 < P.cutGap φ ε (C.collar (C.window (l, s'), t')) * s'.1 := by
  have hm := C.margin_pos
  -- reduce to the side
  obtain ⟨e, he, hse, hse'⟩ : ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ 0 < e * s.1 ∧ 0 < e * s'.1 := by
    rcases lt_or_gt_of_ne (left_ne_zero_of_mul hside.ne') with hn | hp
    · exact ⟨-1, Or.inr rfl, by linarith, by nlinarith⟩
    · exact ⟨1, Or.inl rfl, by linarith, by nlinarith⟩
  suffices H : 0 ≤ e * P.cutGap φ ε (C.collar (C.window (l, s), t)) →
      0 < e * P.cutGap φ ε (C.collar (C.window (l, s'), t')) by
    have := H ?_
    · rcases he with rfl | rfl <;> nlinarith
    · rcases he with rfl | rfl <;> nlinarith
  set q := fun r : Ioo (-1 : ℝ) 1 =>
    ε * |(φ (C.window (l, r)).1).im| / cutGauge φ (C.window (l, r)).1 ^ 2
  have hq : ∀ {r u : Ioo (-1 : ℝ) 1}, 0 < e * r.1 → 0 ≤ u.1 →
      e * crossLevel φ ε (C.collar (C.window (l, r), u)) = q r := fun {r u} hr hu => by
    simp only [q]
    rw [crossLevel_eq_of_mem ⟨_, rfl⟩ hu, C.im_window, abs_mul, abs_of_pos C.width_pos]
    rcases he with rfl | rfl
    · rw [abs_of_pos (by linarith)]; ring
    · rw [abs_of_neg (by linarith)]; ring
  have hq0 : ∀ r, 0 ≤ q r := fun r => by have := hB.width_pos; positivity
  simp only [cutGap, mul_sub, sub_nonneg, sub_pos, hq hse h.pos.le, hq hse' h'.pos.le]
  intro hge
  rcases lt_or_ge |P.sign l.1| C.margin with hl | hl
  · rw [C.sign_collar_window_eq s t hl] at hge
    rw [C.sign_collar_window_eq s' t' hl]
    refine lt_of_lt_of_le ?_ hge
    set a : Ioo (-1 : ℝ) 1 := ⟨|s.1|, by linarith [abs_nonneg s.1], abs_lt.2 s.2⟩
    set a' : Ioo (-1 : ℝ) 1 := ⟨|s'.1|, by linarith [abs_nonneg s'.1], abs_lt.2 s'.2⟩
    have key := hB.crossAt_lt hφ l (s := a) (s' := a')
      (abs_pos.2 (left_ne_zero_of_mul hside.ne')) hlt
    have habs : ∀ r : Ioo (-1 : ℝ) 1, q r = C.crossAt ε |r.1| := fun r => by
      simp only [q, crossAt, C.gauge_window hφ, C.im_window, abs_mul, abs_of_pos C.width_pos]
      rw [show (C.width * |r.1|) ^ 2 = (C.width * r.1) ^ 2 by rw [mul_pow, sq_abs, mul_pow]]
    rw [habs, habs]
    exact key
  rcases lt_or_ge (q s') (C.margin / 2) with hp | hp
  · refine lt_of_lt_of_le hp ?_
    have hlow : e * P.sign l.1 ≥ C.margin := by
      by_contra hcon
      rcases le_abs'.1 hl with h1 | h1 <;> rcases he with rfl | rfl
      · linarith [hq0 s, C.sign_le_neg_half_margin s t h1]
      · linarith
      · linarith
      · linarith [hq0 s, C.half_margin_le_sign s t h1]
    rcases he with rfl | rfl
    · linarith [C.half_margin_le_sign s' t' (l := l) (by linarith)]
    · linarith [C.sign_le_neg_half_margin s' t' (l := l) (by linarith)]
  · have := abs_lt.1 (hB.abs_sign_sub_lt hφ h h' hside hlt
      (cube_im_le hφ hB.width_pos (right_ne_zero_of_mul hside.ne') hp))
    rcases he with rfl | rfl <;> linarith

/-- Along a line of the band far from the rim the gap increases. -/
theorem cutGap_band_lt (hφ : P.IsSheet φ) {a : P.sutures} {s s' t t' : Ioo (-1 : ℝ) 1}
    (h : IsOnCut C c ε (C.band (a, s)) t) (h' : IsOnCut C c ε (C.band (a, s')) t')
    (hs : s.1 < s'.1) :
    P.cutGap φ ε (C.collar (C.band (a, s), t)) < P.cutGap φ ε (C.collar (C.band (a, s'), t')) := by
  have hm := C.margin_pos
  have hsign : ∀ r u : Ioo (-1 : ℝ) 1, P.sign (C.collar (C.band (a, r), u)) = C.margin * r := by
    intro r u
    have : |P.sign (C.band (a, r)).1| < C.margin := by
      rw [C.sign_band, abs_mul, abs_of_pos hm]
      exact mul_lt_of_lt_one_right hm (abs_lt.2 r.2)
    rw [C.sign_collar_eq _ u this, C.sign_band]
  simp only [cutGap, hsign]
  by_cases hw : C.band (a, s) ∈ range C.window
  · have he := C.apply_band_eq (s' := s') hw
    have hw' : C.band (a, s') ∈ range C.window := by
      rw [C.mem_range_window_iff] at hw ⊢
      rwa [he]
    rw [crossLevel_eq_of_mem hw h.pos.le, crossLevel_eq_of_mem hw' h'.pos.le,
      show cutGauge φ (C.band (a, s')).1 = cutGauge φ (C.band (a, s)).1 by
        simp only [cutGauge, he], he]
    nlinarith [mul_pos hm (sub_pos.2 hs)]
  · have hw' : C.band (a, s') ∉ range C.window := fun hw' => hw <| by
      have he := C.apply_band_eq (s' := s) hw'
      rw [C.mem_range_window_iff] at hw' ⊢
      rwa [he]
    nlinarith [hB.crossLevel_band_sub_le hφ h h' hw hw' hs.le, mul_pos hm (sub_pos.2 hs)]

end IsThin

end CutCollar.Bounds

end Canon.Sutured

end
