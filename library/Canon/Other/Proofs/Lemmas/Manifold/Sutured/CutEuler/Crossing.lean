import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CutEuler.CollarExistence
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CutEuler.Gauge
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CutEuler.Graph

/-!
# The suture function of a thin cut below the height

On the graph over the edge the cut suture function is non-negative where the suture function is at
least `ε v / d²`, for `v` the imaginary part and `d` the gauge. Away from the rim this bound is
small; along the lines of the window it falls away from the rim faster than the suture function
can vary, and along the lines of the band it varies more slowly than the suture function. So on
each line the non-negative part is an interval.
-/

noncomputable section

open Set Function Topology Canon.Sutured.Piece
open scoped Manifold ContDiff

namespace Canon.Sutured.CutCollar

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P : Piece N} {φ : N → ℂ} (C : CutCollar P φ)

/-- Along the collar comparisons of the suture function with small levels do not change. -/
theorem le_sign_collar_iff {v : ℝ} (hv : |v| < C.margin / 2) (x : P.edge) (t : Ioo (-1 : ℝ) 1) :
    v ≤ P.sign (C.collar (x, t)) ↔ v ≤ P.sign x.1 := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hv
  rcases lt_or_ge |P.sign x.1| C.margin with h | h
  · rw [C.sign_collar_eq x t h]
  rcases le_abs'.1 h with h' | h'
  · have := C.sign_collar_le x t h'
    exact iff_of_false (by linarith) (by linarith [C.margin_pos])
  · have := C.margin_le_sign_collar x t h'
    exact iff_of_true (by linarith) (by linarith [C.margin_pos])

/-- Along the window comparisons of the suture function with small levels do not change. -/
theorem le_sign_window_iff {v : ℝ} (hv : |v| < C.margin / 2) (l : P.rim φ) (s : Ioo (-1 : ℝ) 1) :
    v ≤ P.sign (C.window (l, s)).1 ↔ v ≤ P.sign l.1 := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hv
  rcases lt_or_ge |P.sign l.1| C.margin with h | h
  · rw [C.sign_window_eq l s h]
  rcases le_abs'.1 h with h' | h'
  · have := C.sign_window_le l s h'
    exact iff_of_false (by linarith) (by linarith [C.margin_pos])
  · have := C.margin_le_sign_window l s h'
    exact iff_of_true (by linarith) (by linarith [C.margin_pos])

/-- Along a line of the window the suture function does not change its sign. -/
theorem sign_window_pos_iff (l : P.rim φ) (s : Ioo (-1 : ℝ) 1) :
    0 < P.sign (C.window (l, s)).1 ↔ 0 < P.sign l.1 := by
  rcases lt_or_ge |P.sign l.1| C.margin with h | h
  · rw [C.sign_window_eq l s h]
  have hm := C.margin_pos
  rcases le_abs'.1 h with h | h
  · exact iff_of_false (by linarith [C.sign_window_le l s h]) (by linarith)
  · exact iff_of_true (by linarith [C.margin_le_sign_window l s h]) (by linarith)

/-- Over the window the suture function at small values is that of the rim. -/
theorem sign_collar_window_eq {l : P.rim φ} (s t : Ioo (-1 : ℝ) 1) (h : |P.sign l.1| < C.margin) :
    P.sign (C.collar (C.window (l, s), t)) = P.sign l.1 := by
  rw [C.sign_collar_eq _ t (by rwa [C.sign_window_eq l s h]), C.sign_window_eq l s h]

/-- Over the window the suture function at large values stays large. -/
theorem half_margin_le_sign {l : P.rim φ} (s t : Ioo (-1 : ℝ) 1) (h : C.margin ≤ P.sign l.1) :
    C.margin / 2 ≤ P.sign (C.collar (C.window (l, s), t)) := by
  have h1 := C.margin_le_sign_window l s h
  rcases lt_or_ge (P.sign (C.window (l, s)).1) C.margin with h2 | h2
  · rwa [C.sign_collar_eq _ t (abs_lt.2 ⟨by linarith [C.margin_pos], h2⟩)]
  · exact C.margin_le_sign_collar _ t h2

/-- Over the window the suture function at very negative values stays negative. -/
theorem sign_le_neg_half_margin {l : P.rim φ} (s t : Ioo (-1 : ℝ) 1)
    (h : P.sign l.1 ≤ -C.margin) :
    P.sign (C.collar (C.window (l, s), t)) ≤ -(C.margin / 2) := by
  have h1 := C.sign_window_le l s h
  rcases lt_or_ge (-C.margin) (P.sign (C.window (l, s)).1) with h2 | h2
  · rwa [C.sign_collar_eq _ t (abs_lt.2 ⟨h2, by linarith [C.margin_pos]⟩)]
  · exact C.sign_collar_le _ t h2

namespace Bounds

variable {C} {B : C.Bounds} {c ε : ℝ}

/-- The level with which the suture function is compared. -/
def crossLevel (φ : N → ℂ) (ε : ℝ) (z : N) : ℝ := ε * (φ z).im / cutGauge φ z ^ 2

namespace IsOnCut

variable {x : P.edge} {t : Ioo (-1 : ℝ) 1}

/-- The gauge is positive. -/
theorem gauge_pos (h : IsOnCut C c ε x t) (hε : 0 < ε) :
    0 < cutGauge φ (C.collar (x, t)) := by
  refine lt_of_le_of_ne (Complex.normSq_nonneg _) fun h0 => hε.ne ?_
  rw [← h.eq, ← show (0 : ℝ) = cutGauge φ (C.collar (x, t)) from h0, zero_mul]

/-- The cut suture function is non-negative where the suture function is above the level. -/
theorem cutSign_nonneg_iff (h : IsOnCut C c ε x t) (hε : 0 < ε) :
    0 ≤ P.cutSign φ (C.collar (x, t)) ↔
      crossLevel φ ε (C.collar (x, t)) ≤ P.sign (C.collar (x, t)) := by
  have hD := h.gauge_pos hε
  rw [crossLevel, div_le_iff₀ (pow_pos hD 2), cutSign, C.height_collar,
    ← mul_le_mul_iff_of_pos_left hD, sub_nonneg.symm, mul_zero]
  have : cutGauge φ (C.collar (x, t)) * (cutGauge φ (C.collar (x, t)) *
      P.sign (C.collar (x, t)) - C.depth * t * (φ (C.collar (x, t))).im) =
      P.sign (C.collar (x, t)) * cutGauge φ (C.collar (x, t)) ^ 2 -
        ε * (φ (C.collar (x, t))).im := by
    linear_combination (-(φ (C.collar (x, t))).im) * h.eq
  rw [this, sub_zero, sub_nonneg]

/-- At small levels the condition is read on the edge. -/
theorem cutSign_nonneg_iff_edge (h : IsOnCut C c ε x t) (hε : 0 < ε)
    (hq : |crossLevel φ ε (C.collar (x, t))| < C.margin / 2) :
    0 ≤ P.cutSign φ (C.collar (x, t)) ↔ crossLevel φ ε (C.collar (x, t)) ≤ P.sign x.1 := by
  rw [h.cutSign_nonneg_iff hε, C.le_sign_collar_iff hq]

end IsOnCut

/-- On the window the size of the level is `ε |v| / d²`, of the sign of `v`. -/
theorem crossLevel_eq_of_mem {x : P.edge} (hx : x ∈ range C.window) {t : Ioo (-1 : ℝ) 1}
    (ht : 0 ≤ t.1) :
    crossLevel φ ε (C.collar (x, t)) = ε * (φ x.1).im / cutGauge φ x.1 ^ 2 := by
  simp only [crossLevel, cutGauge, C.apply_collar_of_mem hx ht]

namespace IsThin

variable (hB : B.IsThin c ε)
include hB

/-- Away from the rim the level is small. -/
theorem abs_crossLevel_le (hφ : P.IsSheet φ) {x : P.edge} {t : Ioo (-1 : ℝ) 1}
    (h : IsOnCut C c ε x t)
    (hx : x ∈ range C.window → C.width / 4 ≤ |(φ x.1).im|) :
    |crossLevel φ ε (C.collar (x, t))| ≤ C.margin / 4 := by
  have hε := hB.width_pos
  have hw := C.width_pos
  by_cases hxw : x ∈ range C.window
  · rw [crossLevel_eq_of_mem hxw h.pos.le, abs_div, abs_mul, abs_of_pos hε,
      abs_of_nonneg (sq_nonneg (cutGauge φ x.1))]
    have hv := hx hxw
    have hv0 : 0 < |(φ x.1).im| := lt_of_lt_of_le (by positivity) hv
    have hd : |(φ x.1).im| ^ 2 ≤ cutGauge φ x.1 := by
      rw [sq_abs]; exact sq_im_le_normSq_sub_one _
    rw [div_le_iff₀ (pow_pos (lt_of_lt_of_le (by positivity) hd) 2)]
    have h1 : ε * 4 ≤ C.margin * |(φ x.1).im| ^ 3 := by
      nlinarith [hB.width_margin, mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hv 3) C.margin_pos.le]
    calc ε * |(φ x.1).im| ≤ C.margin / 4 * (|(φ x.1).im| ^ 2) ^ 2 := by nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hd 2)
          (by linarith [C.margin_pos])
  · have hD := h.le_gauge hxw
    have him : |(φ (C.collar (x, t))).im| ≤ 1 :=
      (Complex.abs_im_le_norm _).trans (hφ.norm_eq_one _ (C.height_nonneg x h.pos.le)).le
    rw [crossLevel, abs_div, abs_mul, abs_of_pos hε,
      abs_of_nonneg (sq_nonneg (cutGauge φ (C.collar (x, t)))),
      div_le_iff₀ (pow_pos (lt_of_lt_of_le (by positivity) hD) 2)]
    calc ε * |(φ (C.collar (x, t))).im| ≤ ε * 1 := mul_le_mul_of_nonneg_left him hε.le
      _ ≤ C.margin / 4 * (C.width ^ 2 / 2) ^ 2 := by nlinarith [hB.width_margin_four]
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hD 2)
          (by linarith [C.margin_pos])

/-- Away from the rim the condition is read on the edge. -/
theorem cutSign_nonneg_iff_outer (hφ : P.IsSheet φ) {x : P.edge} {t : Ioo (-1 : ℝ) 1}
    (h : IsOnCut C c ε x t) (hx : x ∈ range C.window → C.width / 4 ≤ |(φ x.1).im|) :
    0 ≤ P.cutSign φ (C.collar (x, t)) ↔ crossLevel φ ε (C.collar (x, t)) ≤ P.sign x.1 :=
  h.cutSign_nonneg_iff_edge hB.width_pos
    (lt_of_le_of_lt (hB.abs_crossLevel_le hφ h hx) (by linarith [C.margin_pos]))

/-- Along a line of the window, on one side of the rim, the size of the level falls away from the
rim by more than the variation of the suture function, as long as it is not small. -/
theorem abs_sign_sub_lt (hφ : P.IsSheet φ) {l : P.rim φ} {s s' t t' : Ioo (-1 : ℝ) 1}
    (h : IsOnCut C c ε (C.window (l, s)) t) (h' : IsOnCut C c ε (C.window (l, s')) t')
    (hside : 0 < s.1 * s'.1) (hlt : |s.1| < |s'.1|)
    (hdeep : |(φ (C.window (l, s')).1).im| ^ 3 ≤ 8 * ε / C.margin) :
    |P.sign (C.collar (C.window (l, s), t)) - P.sign (C.collar (C.window (l, s'), t'))| <
      ε * |(φ (C.window (l, s)).1).im| / cutGauge φ (C.window (l, s)).1 ^ 2 -
        ε * |(φ (C.window (l, s')).1).im| / cutGauge φ (C.window (l, s')).1 ^ 2 := by
  have hε := hB.width_pos
  have hw := C.width_pos
  have hss := hlt.le
  set x := C.window (l, s)
  set x' := C.window (l, s')
  have hs0 : s.1 ≠ 0 := left_ne_zero_of_mul hside.ne'
  have hu : (φ x.1).im = C.width * s := C.im_window l s
  have hu' : (φ x'.1).im = C.width * s' := C.im_window l s'
  have hv0 : (φ x.1).im ≠ 0 := by rw [hu]; exact mul_ne_zero hw.ne' hs0
  have hv : |(φ x.1).im| ≤ |(φ x'.1).im| := by
    rw [hu, hu', abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left hss (abs_nonneg _)
  set v := |(φ x.1).im|
  set v' := |(φ x'.1).im|
  have hvpos : 0 < v := abs_pos.2 hv0
  have hv'pos : 0 < v' := hvpos.trans_le hv
  obtain ⟨hhalf, hsmall⟩ := hB.width_deep v' hv'pos.le hdeep
  have hre : ∀ z : ℂ, ‖z‖ = 1 → 0 < z.re → |z.im| ≤ 1 / 2 → 1 / 2 ≤ z.re := fun z hz hzr hzi => by
    have e : z.re * z.re + z.im * z.im = 1 := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hz, one_pow]
    nlinarith [abs_mul_abs_self z.im, abs_nonneg z.im]
  have hn := CutCollar.norm_eq_one hφ x
  have hn' := CutCollar.norm_eq_one hφ x'
  have hr := C.re_window_pos l s
  have hr' := C.re_window_pos l s'
  have hgap := inv_cube_sub_le_im_div_gauge_sq hn hn' hr hr' hv0 hv
  have hinv := inv_gauge_sub_le hn hn' (hre _ hn hr (hv.trans hhalf)) (hre _ hn' hr' hhalf) hv0 hv
  set T := 1 / v ^ 3 - 1 / v' ^ 3
  have hT0 : 0 ≤ T :=
    sub_nonneg.2 (one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hvpos.le hv 3))
  -- the move along the line
  have hvlt : v < v' := by
    show |(φ x.1).im| < |(φ x'.1).im|
    rw [hu, hu', abs_mul, abs_mul]
    exact mul_lt_mul_of_pos_left hlt (abs_pos.2 hw.ne')
  have hT : 0 < T :=
    sub_pos.2 (one_div_lt_one_div_of_lt (by positivity)
      (pow_lt_pow_left₀ hvlt hvpos.le three_ne_zero))
  have hΔv : v' - v < v' ^ 4 * T := by
    have e : v' ^ 4 * T = v' * (v' ^ 3 - v ^ 3) / v ^ 3 := by
      simp only [T]
      field_simp
    rw [e, lt_div_iff₀ (by positivity)]
    have h1 : v ^ 3 < v' * (v' ^ 2 + v' * v + v ^ 2) := by
      nlinarith [mul_le_mul_of_nonneg_right hv (sq_nonneg v), mul_pos hv'pos hvpos,
        pow_pos hvpos 3, pow_pos hv'pos 3, mul_pos (mul_pos hv'pos hv'pos) hvpos]
    have h2 : v' * (v' ^ 3 - v ^ 3) = (v' - v) * (v' * (v' ^ 2 + v' * v + v ^ 2)) := by ring
    rw [h2]
    exact mul_lt_mul_of_pos_left h1 (sub_pos.2 hvlt)
  have hΔs : C.width * |(s : ℝ) - s'| = v' - v := by
    simp only [v, v', hu, hu', abs_mul, abs_of_pos hw, ← mul_sub]
    congr 1
    rcases lt_or_gt_of_ne hs0 with hneg | hpos
    · have hneg' : s'.1 < 0 := (neg_iff_neg_of_mul_pos hside).1 hneg
      rw [abs_of_neg hneg, abs_of_neg hneg', abs_of_nonneg]
      · ring
      · rw [abs_of_neg hneg, abs_of_neg hneg'] at hss; linarith
    · have hpos' : 0 < s'.1 := (pos_iff_pos_of_mul_pos hside).1 hpos
      rw [abs_of_pos hpos, abs_of_pos hpos', abs_of_nonpos]
      · ring
      · rw [abs_of_pos hpos, abs_of_pos hpos'] at hss; linarith
  -- the move along the collar
  obtain ⟨hD, ht⟩ := h.depth_mul_eq hε ⟨_, rfl⟩
  obtain ⟨hD', ht'⟩ := h'.depth_mul_eq hε ⟨_, rfl⟩
  have hΔt : C.depth * |(t : ℝ) - t'| ≤ ε * (2 * (v' * T)) := by
    have hDle : cutGauge φ x.1 ≤ cutGauge φ x'.1 := by
      have := sq_im_sub_le_normSq_sub hn hn' hr hr' hv
      simp only [cutGauge]
      linarith [sq_le_sq.2 hv]
    rw [← abs_of_pos C.depth_pos, ← abs_mul, mul_sub, ht, ht', abs_of_nonneg
      (sub_nonneg.2 (div_le_div_of_nonneg_left hε.le hD hDle))]
    calc ε / cutGauge φ x.1 - ε / cutGauge φ x'.1
        = ε * (1 / cutGauge φ x.1 - 1 / cutGauge φ x'.1) := by ring
      _ ≤ ε * (2 * (1 / v ^ 2 - 1 / v' ^ 2)) := mul_le_mul_of_nonneg_left hinv hε.le
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ two_pos.le) hε.le
        have h3 : v' * T = v' / v ^ 3 - 1 / v' ^ 2 := by
          simp only [T]
          field_simp
        rw [h3]
        refine sub_le_sub_right ?_ _
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_right hv (sq_nonneg v)]
  have hK : 0 < B.speed := zero_lt_one.trans_le B.one_le_speed
  have h3 : v' ^ 3 ≤ 8 * ε / C.margin := hdeep
  calc |P.sign (C.collar (x, t)) - P.sign (C.collar (x', t'))|
      ≤ B.speed * |(s : ℝ) - s'| + B.speed * |(t : ℝ) - t'| :=
        (abs_sub_le _ (P.sign (C.collar (x', t))) _).trans
          (add_le_add (B.sign_window l s s' t) (B.sign_collar x' t t'))
    _ < B.speed * (v' * (8 * ε / C.margin) * T / C.width) +
        B.speed * (ε * (2 * (v' * T)) / C.depth) := by
        refine add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left ?_ hK)
          (mul_le_mul_of_nonneg_left ?_ hK.le)
        · rw [lt_div_iff₀ hw, mul_comm, hΔs]
          refine hΔv.trans_le (mul_le_mul_of_nonneg_right ?_ hT0)
          rw [show v' ^ 4 = v' * v' ^ 3 by ring]
          exact mul_le_mul_of_nonneg_left h3 hv'pos.le
        · rw [le_div_iff₀ C.depth_pos, mul_comm]
          exact hΔt
    _ = ε * (T / 4) * (4 * B.speed * v' * (8 / (C.margin * C.width) + 2 / C.depth)) := by
        field_simp
    _ ≤ ε * (T / 4) * 1 := mul_le_mul_of_nonneg_left hsmall (by positivity)
    _ ≤ _ := by
        rw [mul_one, mul_div_assoc, mul_div_assoc, ← mul_sub]
        exact mul_le_mul_of_nonneg_left hgap hε.le

/-- On one side of the rim the size of the level falls away from it at least like the suture
function. -/
theorem abs_sign_sub_le (hφ : P.IsSheet φ) {l : P.rim φ} {s s' t t' : Ioo (-1 : ℝ) 1}
    (h : IsOnCut C c ε (C.window (l, s)) t) (h' : IsOnCut C c ε (C.window (l, s')) t')
    (hside : 0 < s.1 * s'.1) (hss : |s.1| ≤ |s'.1|)
    (hdeep : |(φ (C.window (l, s')).1).im| ^ 3 ≤ 8 * ε / C.margin) :
    |P.sign (C.collar (C.window (l, s), t)) - P.sign (C.collar (C.window (l, s'), t'))| ≤
      ε * |(φ (C.window (l, s)).1).im| / cutGauge φ (C.window (l, s)).1 ^ 2 -
        ε * |(φ (C.window (l, s')).1).im| / cutGauge φ (C.window (l, s')).1 ^ 2 := by
  rcases hss.lt_or_eq with hlt | heq
  · exact (hB.abs_sign_sub_lt hφ h h' hside hlt hdeep).le
  · obtain rfl : s = s' := Subtype.ext ((abs_eq_abs.1 heq).resolve_right fun e => by
      rw [e] at hside
      nlinarith [mul_self_nonneg s'.1])
    obtain rfl := hB.isOnCut_unique h h'
    simp

/-- The size of the level on the window falls away from the rim. -/
theorem level_antitone (hφ : P.IsSheet φ) {l : P.rim φ} {s s' : Ioo (-1 : ℝ) 1} (hs : s.1 ≠ 0)
    (hss : |s.1| ≤ |s'.1|) :
    ε * |(φ (C.window (l, s')).1).im| / cutGauge φ (C.window (l, s')).1 ^ 2 ≤
      ε * |(φ (C.window (l, s)).1).im| / cutGauge φ (C.window (l, s)).1 ^ 2 := by
  have hv0 : (φ (C.window (l, s)).1).im ≠ 0 := by
    rw [C.im_window]; exact mul_ne_zero C.width_pos.ne' hs
  have hv : |(φ (C.window (l, s)).1).im| ≤ |(φ (C.window (l, s')).1).im| := by
    rw [C.im_window, C.im_window, abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left hss (abs_nonneg _)
  have h := inv_cube_sub_le_im_div_gauge_sq
    (CutCollar.norm_eq_one hφ _) (CutCollar.norm_eq_one hφ _)
    (C.re_window_pos l s) (C.re_window_pos l s') hv0 hv
  have h0 : 0 ≤ (1 / |(φ (C.window (l, s)).1).im| ^ 3 -
      1 / |(φ (C.window (l, s')).1).im| ^ 3) / 4 := by
    refine div_nonneg (sub_nonneg.2 (one_div_le_one_div_of_le ?_
      (pow_le_pow_left₀ (abs_nonneg _) hv 3))) (by norm_num)
    have := abs_pos.2 hv0
    positivity
  rw [mul_div_assoc, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (by unfold cutGauge; linarith) hB.width_pos.le

omit hB in
/-- A level that is not small lies near the rim. -/
theorem cube_im_le (hφ : P.IsSheet φ) (hε : 0 < ε) {l : P.rim φ} {s : Ioo (-1 : ℝ) 1}
    (hs : s.1 ≠ 0)
    (hp : C.margin / 2 ≤
      ε * |(φ (C.window (l, s)).1).im| / cutGauge φ (C.window (l, s)).1 ^ 2) :
    |(φ (C.window (l, s)).1).im| ^ 3 ≤ 8 * ε / C.margin := by
  have hv0 : (φ (C.window (l, s)).1).im ≠ 0 := by
    rw [C.im_window]; exact mul_ne_zero C.width_pos.ne' hs
  have hpos := abs_pos.2 hv0
  rw [mul_div_assoc, cutGauge, im_div_gauge_sq_eq (CutCollar.norm_eq_one hφ _) hv0, ← mul_div_assoc,
    le_div_iff₀ (by positivity)] at hp
  rw [le_div_iff₀ C.margin_pos]
  have hre1 : (φ (C.window (l, s)).1).re ≤ 1 :=
    (Complex.re_le_norm _).trans (CutCollar.norm_eq_one hφ _).le
  have hre0 := C.re_window_pos l s
  nlinarith [mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by linarith) (show 1 + (φ (C.window (l, s)).1).re ≤ 2 by linarith) 2) hε.le]

/-- Seen from the side of the rim where the sheet map has negative imaginary part the non-negative
part of each line is closed towards the rim. -/
theorem cutSign_nonneg_left (hφ : P.IsSheet φ) {l : P.rim φ} {s s' t t' : Ioo (-1 : ℝ) 1}
    (h : IsOnCut C c ε (C.window (l, s)) t) (h' : IsOnCut C c ε (C.window (l, s')) t')
    (hs : s'.1 ≤ s.1) (hneg : s.1 < 0)
    (hc : 0 ≤ P.cutSign φ (C.collar (C.window (l, s'), t'))) :
    0 ≤ P.cutSign φ (C.collar (C.window (l, s), t)) := by
  have hε := hB.width_pos
  have hneg' : s'.1 < 0 := hs.trans_lt hneg
  have hss : |s.1| ≤ |s'.1| := by rw [abs_of_neg hneg, abs_of_neg hneg']; linarith
  have hq : ∀ {r r' : Ioo (-1 : ℝ) 1}, r.1 < 0 → 0 ≤ r'.1 →
      crossLevel φ ε (C.collar (C.window (l, r), r')) =
        -(ε * |(φ (C.window (l, r)).1).im| / cutGauge φ (C.window (l, r)).1 ^ 2) := by
    intro r r' hr hr'
    rw [crossLevel_eq_of_mem ⟨_, rfl⟩ hr', C.im_window,
      abs_of_neg (mul_neg_of_pos_of_neg C.width_pos hr)]
    ring
  rw [h'.cutSign_nonneg_iff hε, hq hneg' h'.pos.le] at hc
  rw [h.cutSign_nonneg_iff hε, hq hneg h.pos.le]
  have hmono := hB.level_antitone hφ (l := l) hneg.ne hss
  rcases lt_or_ge |P.sign l.1| C.margin with hl | hl
  · rw [C.sign_collar_window_eq s' t' hl] at hc
    rw [C.sign_collar_window_eq s t hl]
    linarith
  rcases le_abs'.1 hl with hl | hl
  · have hp : C.margin / 2 ≤
        ε * |(φ (C.window (l, s')).1).im| / cutGauge φ (C.window (l, s')).1 ^ 2 := by
      linarith [C.sign_le_neg_half_margin s' t' hl]
    have hdeep := cube_im_le hφ hε hneg'.ne hp
    have := abs_le.1
      (hB.abs_sign_sub_le hφ h h' (mul_pos_of_neg_of_neg hneg hneg') hss hdeep)
    linarith
  · have h1 := C.half_margin_le_sign s t hl
    have h2 : 0 ≤ ε * |(φ (C.window (l, s)).1).im| / cutGauge φ (C.window (l, s)).1 ^ 2 := by
      positivity
    linarith [C.margin_pos]

/-- On the other side of the rim it is closed away from the rim. -/
theorem cutSign_nonneg_right (hφ : P.IsSheet φ) {l : P.rim φ} {s s' t t' : Ioo (-1 : ℝ) 1}
    (h : IsOnCut C c ε (C.window (l, s)) t) (h' : IsOnCut C c ε (C.window (l, s')) t')
    (hs : s.1 ≤ s'.1) (hpos : 0 < s.1)
    (hc : 0 ≤ P.cutSign φ (C.collar (C.window (l, s), t))) :
    0 ≤ P.cutSign φ (C.collar (C.window (l, s'), t')) := by
  have hε := hB.width_pos
  have hpos' : 0 < s'.1 := hpos.trans_le hs
  have hss : |s.1| ≤ |s'.1| := by rw [abs_of_pos hpos, abs_of_pos hpos']; exact hs
  have hq : ∀ {r r' : Ioo (-1 : ℝ) 1}, 0 < r.1 → 0 ≤ r'.1 →
      crossLevel φ ε (C.collar (C.window (l, r), r')) =
        ε * |(φ (C.window (l, r)).1).im| / cutGauge φ (C.window (l, r)).1 ^ 2 := by
    intro r r' hr hr'
    rw [crossLevel_eq_of_mem ⟨_, rfl⟩ hr', C.im_window, abs_of_pos (mul_pos C.width_pos hr)]
  rw [h.cutSign_nonneg_iff hε, hq hpos h.pos.le] at hc
  rw [h'.cutSign_nonneg_iff hε, hq hpos' h'.pos.le]
  have hmono := hB.level_antitone hφ (l := l) hpos.ne' hss
  rcases lt_or_ge |P.sign l.1| C.margin with hl | hl
  · rw [C.sign_collar_window_eq s t hl] at hc
    rw [C.sign_collar_window_eq s' t' hl]
    linarith
  rcases le_abs'.1 hl with hl | hl
  · have h1 := C.sign_le_neg_half_margin s t hl
    have h2 : 0 ≤ ε * |(φ (C.window (l, s)).1).im| / cutGauge φ (C.window (l, s)).1 ^ 2 := by
      positivity
    linarith [C.margin_pos]
  · by_cases hp : C.margin / 2 ≤
        ε * |(φ (C.window (l, s')).1).im| / cutGauge φ (C.window (l, s')).1 ^ 2
    · have := abs_le.1 (hB.abs_sign_sub_le hφ h h' (mul_pos hpos hpos') hss
        (cube_im_le hφ hε hpos'.ne' hp))
      linarith
    · linarith [C.half_margin_le_sign s' t' hl]

/-- Very near the rim, on the negative side, the cut suture function is non-negative. -/
theorem cutSign_nonneg_near (hφ : P.IsSheet φ) {l : P.rim φ} {s t : Ioo (-1 : ℝ) 1}
    (h : IsOnCut C c ε (C.window (l, s)) t) (hneg : s.1 < 0)
    (hv : (φ (C.window (l, s)).1).im ^ 2 ≤ 4 * ε / c) :
    0 ≤ P.cutSign φ (C.collar (C.window (l, s), t)) := by
  have hε := hB.width_pos
  have hc := hB.height_pos
  have hu : (φ (C.window (l, s)).1).im < 0 := by
    rw [C.im_window]; exact mul_neg_of_pos_of_neg C.width_pos hneg
  set v := |(φ (C.window (l, s)).1).im| with hvdef
  have hvpos : 0 < v := abs_pos.2 hu.ne
  rw [h.cutSign_nonneg_iff hε, crossLevel_eq_of_mem ⟨_, rfl⟩ h.pos.le,
    show (φ (C.window (l, s)).1).im = -v by rw [hvdef, abs_of_neg hu, neg_neg]]
  have hM := (abs_le.1 (B.abs_sign_le _ (C.height_nonneg (C.window (l, s)) h.pos.le))).1
  refine le_trans ?_ hM
  rw [mul_neg, neg_div, neg_le_neg_iff, mul_div_assoc, hvdef, cutGauge,
    im_div_gauge_sq_eq (CutCollar.norm_eq_one hφ _) hu.ne, ← hvdef, ← mul_div_assoc,
    le_div_iff₀ (by positivity)]
  have hcube : v ^ 3 * (4 * B.bound) ≤ ε := by
    refine le_of_pow_le_pow_left₀ two_ne_zero hε.le ?_
    rw [← sq_abs, ← hvdef, le_div_iff₀ hc] at hv
    have h1 : (v ^ 2 * c) ^ 3 ≤ (4 * ε) ^ 3 := pow_le_pow_left₀ (by positivity) hv 3
    have h2 := hB.width_cube
    have : (v ^ 3 * (4 * B.bound)) ^ 2 * c ^ 3 ≤ ε ^ 2 * c ^ 3 := by
      nlinarith [mul_le_mul_of_nonneg_right h1 (show 0 ≤ 16 * B.bound ^ 2 by positivity),
        mul_le_mul_of_nonneg_left h2.le (show 0 ≤ ε ^ 2 by positivity)]
    exact le_of_mul_le_mul_right this (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left
    (one_le_pow₀ (a := 1 + (φ (C.window (l, s)).1).re) (n := 2)
      (by linarith [C.re_window_pos l s])) hε.le]

/-- Along a line of the band off the window the level varies at most half as fast as the suture
function. -/
theorem crossLevel_band_sub_le (hφ : P.IsSheet φ) {a : P.sutures} {s s' t t' : Ioo (-1 : ℝ) 1}
    (h : IsOnCut C c ε (C.band (a, s)) t) (h' : IsOnCut C c ε (C.band (a, s')) t')
    (hx : C.band (a, s) ∉ range C.window) (hx' : C.band (a, s') ∉ range C.window)
    (hs : s.1 ≤ s'.1) :
    crossLevel φ ε (C.collar (C.band (a, s'), t')) - crossLevel φ ε (C.collar (C.band (a, s), t)) ≤
      C.margin / 2 * (s'.1 - s.1) := by
  have hε := hB.width_pos
  have hw := C.width_pos
  have hd := C.depth_pos
  have hK : 0 < B.speed := zero_lt_one.trans_le B.one_le_speed
  simp only [crossLevel]
  set D := cutGauge φ (C.collar (C.band (a, s), t))
  set D' := cutGauge φ (C.collar (C.band (a, s'), t'))
  set u := (φ (C.collar (C.band (a, s), t))).im
  set u' := (φ (C.collar (C.band (a, s'), t'))).im
  have hD : C.width ^ 2 / 2 ≤ D := h.le_gauge hx
  have hD' : C.width ^ 2 / 2 ≤ D' := h'.le_gauge hx'
  have hΔs : 0 ≤ s'.1 - s.1 := sub_nonneg.2 hs
  -- the levels are near
  have hΔt : |(t : ℝ) - t'| ≤ s'.1 - s.1 := by
    have key : D * ((t : ℝ) - t') = t' * (D' - D) := by
      refine mul_left_cancel₀ hd.ne' ?_
      linear_combination h.eq.trans h'.eq.symm
    have h1 : |D' - D| ≤ B.speed * (s'.1 - s.1) + B.speed * |(t : ℝ) - t'| := by
      refine (abs_sub_le _ (cutGauge φ (C.collar (C.band (a, s), t'))) _).trans
        (add_le_add ((B.gauge_band a s' s t').trans_eq (by rw [abs_of_nonneg hΔs]))
          ((B.gauge_collar _ t' t).trans_eq (by rw [abs_sub_comm])))
    have h2 : C.width ^ 2 / 2 * |(t : ℝ) - t'| ≤
        t' * B.speed * (s'.1 - s.1) + t' * B.speed * |(t : ℝ) - t'| := by
      calc C.width ^ 2 / 2 * |(t : ℝ) - t'| ≤ |D * ((t : ℝ) - t')| := by
            rw [abs_mul, abs_of_nonneg (show 0 ≤ D from Complex.normSq_nonneg _)]
            exact mul_le_mul_of_nonneg_right hD (abs_nonneg _)
        _ = t' * |D' - D| := by rw [key, abs_mul, abs_of_pos h'.pos]
        _ ≤ _ := (mul_le_mul_of_nonneg_left h1 h'.pos.le).trans_eq (by ring)
    have h3 : t' * B.speed ≤ C.width ^ 2 / 8 := by
      refine le_of_mul_le_mul_left ?_ hd
      nlinarith [hB.height_speed, mul_le_mul_of_nonneg_right h'.le hK.le]
    nlinarith [mul_le_mul_of_nonneg_right h3 (abs_nonneg ((t : ℝ) - t')),
      mul_le_mul_of_nonneg_right h3 hΔs, abs_nonneg ((t : ℝ) - t'), pow_pos hw 2]
  have hu : |u' - u| ≤ 2 * B.speed * (s'.1 - s.1) := by
    refine (abs_sub_le _ (φ (C.collar (C.band (a, s), t'))).im _).trans
      ((add_le_add ((B.im_band a s' s t').trans_eq (by rw [abs_of_nonneg hΔs]))
        ((B.im_collar _ t' t).trans_eq (by rw [abs_sub_comm]))).trans ?_)
    nlinarith
  have hdD : |D' - D| ≤ 2 * B.speed * (s'.1 - s.1) := by
    refine (abs_sub_le _ (cutGauge φ (C.collar (C.band (a, s), t'))) _).trans
      ((add_le_add ((B.gauge_band a s' s t').trans_eq (by rw [abs_of_nonneg hΔs]))
        ((B.gauge_collar _ t' t).trans_eq (by rw [abs_sub_comm]))).trans ?_)
    nlinarith
  have hu1 : |u| ≤ 1 :=
    (Complex.abs_im_le_norm _).trans (hφ.norm_eq_one _ (C.height_nonneg _ h.pos.le)).le
  -- so is the quotient
  have hD0 : 0 < D := lt_of_lt_of_le (by positivity) hD
  have hD0' : 0 < D' := lt_of_lt_of_le (by positivity) hD'
  have hL : ε * u' / D' ^ 2 - ε * u / D ^ 2 ≤ C.margin / 2 * (s'.1 - s.1) := by
    have e : ε * u' / D' ^ 2 - ε * u / D ^ 2 = ε * ((u' - u) / D' ^ 2) +
        ε * u * ((D - D') * (1 / (D * D' ^ 2) + 1 / (D ^ 2 * D'))) := by
      field_simp
      ring
    have hw2 : 0 < C.width ^ 2 / 2 := by positivity
    have hinv : ∀ {a b : ℝ}, C.width ^ 2 / 2 ≤ a → C.width ^ 2 / 2 ≤ b →
        1 / (a * b ^ 2) ≤ 8 / C.width ^ 6 := fun {a b} ha hb => by
      rw [show 8 / C.width ^ 6 = 1 / ((C.width ^ 2 / 2) * (C.width ^ 2 / 2) ^ 2) by
        field_simp; ring]
      exact one_div_le_one_div_of_le (by positivity)
        (mul_le_mul ha (pow_le_pow_left₀ hw2.le hb 2) (by positivity) (hw2.le.trans ha))
    have e1 : ε * ((u' - u) / D' ^ 2) ≤ ε * (2 * B.speed * (s'.1 - s.1) * (4 / C.width ^ 4)) := by
      refine mul_le_mul_of_nonneg_left ?_ hε.le
      rw [div_eq_mul_one_div]
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 1 / D' ^ 2 by positivity)]
      refine mul_le_mul hu ?_ (by positivity) (by positivity)
      rw [show 4 / C.width ^ 4 = 1 / (C.width ^ 2 / 2) ^ 2 by field_simp; ring]
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hw2.le hD' 2)
    have e2 : ε * u * ((D - D') * (1 / (D * D' ^ 2) + 1 / (D ^ 2 * D'))) ≤
        ε * (1 * (2 * B.speed * (s'.1 - s.1) * (16 / C.width ^ 6))) := by
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ((le_abs_self _).trans ?_) hε.le
      rw [abs_mul, abs_mul, abs_of_nonneg
        (show (0 : ℝ) ≤ 1 / (D * D' ^ 2) + 1 / (D ^ 2 * D') by positivity)]
      refine mul_le_mul hu1 (mul_le_mul (by rw [abs_sub_comm]; exact hdD) ?_ (by positivity)
        (by positivity)) (by positivity) zero_le_one
      have := hinv hD hD'
      have := hinv hD' hD
      rw [mul_comm D' (D ^ 2)] at this
      rw [show 16 / C.width ^ 6 = 8 / C.width ^ 6 + 8 / C.width ^ 6 by ring]
      linarith
    have hw6 : C.width ^ 6 ≤ C.width ^ 4 :=
      pow_le_pow_of_le_one hw.le C.width_lt_one.le (by norm_num)
    have e3 : 4 / C.width ^ 4 ≤ 4 / C.width ^ 6 :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hw6
    have hpos2 : 0 ≤ ε * (2 * B.speed * (s'.1 - s.1)) := by positivity
    rw [e]
    calc _ ≤ ε * (2 * B.speed * (s'.1 - s.1)) * (20 / C.width ^ 6) := by
          have := mul_le_mul_of_nonneg_left e3 hpos2
          have hr : ε * (2 * B.speed * (s'.1 - s.1)) * (20 / C.width ^ 6) =
              ε * (2 * B.speed * (s'.1 - s.1)) * (4 / C.width ^ 6) +
                ε * (2 * B.speed * (s'.1 - s.1)) * (16 / C.width ^ 6) := by ring
          linarith
      _ = (s'.1 - s.1) * (40 * B.speed * ε / C.width ^ 6) := by ring
      _ ≤ (s'.1 - s.1) * (C.margin / 2) := by
          refine mul_le_mul_of_nonneg_left ?_ hΔs
          rw [div_le_iff₀ (by positivity)]
          nlinarith [hB.width_margin_six, mul_pos hK hε]
      _ = _ := mul_comm _ _
  exact hL

/-- Along a line of the band off the window the non-negative part is closed upwards. -/
theorem cutSign_nonneg_band (hφ : P.IsSheet φ) {a : P.sutures} {s s' t t' : Ioo (-1 : ℝ) 1}
    (h : IsOnCut C c ε (C.band (a, s)) t) (h' : IsOnCut C c ε (C.band (a, s')) t')
    (hx : C.band (a, s) ∉ range C.window) (hx' : C.band (a, s') ∉ range C.window)
    (hs : s.1 ≤ s'.1) (hc : 0 ≤ P.cutSign φ (C.collar (C.band (a, s), t))) :
    0 ≤ P.cutSign φ (C.collar (C.band (a, s'), t')) := by
  rw [hB.cutSign_nonneg_iff_outer hφ h (fun hm => absurd hm hx), C.sign_band] at hc
  rw [hB.cutSign_nonneg_iff_outer hφ h' (fun hm => absurd hm hx'), C.sign_band]
  nlinarith [hB.crossLevel_band_sub_le hφ h h' hx hx' hs,
    mul_le_mul_of_nonneg_left hs C.margin_pos.le]

end IsThin

end Bounds

end Canon.Sutured.CutCollar

end
