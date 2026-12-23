import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CutEuler.Crossing
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CutGlue.GapThin

/-!
# The lines of a thin gap across the rim

Below the height and away from the sutures the zeros of the suture function of a thin gap lie over
the window, on the side of the rim given by the sign of the suture function. On each line of the
window this file finds at most one zero over each point, and zeros over all points between one
that has one and the point at which the imaginary part is the square root of the width.

## Main definitions

* `Canon.Sutured.CutCollar.rimSide`, `Canon.Sutured.CutCollar.rimPoint`

## Main results

* `Canon.Sutured.CutCollar.Bounds.IsGapThin.rimPoint_unique`
* `Canon.Sutured.CutCollar.Bounds.IsGapThin.exists_rimPoint_between`
-/

noncomputable section

open Set Function Topology Canon.Sutured.Piece
open scoped Manifold ContDiff

namespace Canon.Sutured.CutCollar

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P : Piece N} {φ : N → ℂ} (C : CutCollar P φ)

/-- The parameter of the window on the side of the rim given by the sign of the suture function. -/
def rimSide (l : P.rim φ) (r : Ioo (-1 : ℝ) 1) : Ioo (-1 : ℝ) 1 :=
  if 0 < P.sign l.1 then r else ⟨-r.1, by linarith [r.2.2], by linarith [r.2.1]⟩

/-- The point of the collar over that point of the window. -/
def rimPoint (l : P.rim φ) (r t : Ioo (-1 : ℝ) 1) : N :=
  C.collar (C.window (l, rimSide l r), t)

/-- The gauge along that line of the collar. -/
def rimGauge (l : P.rim φ) (r : Ioo (-1 : ℝ) 1) : ℝ :=
  cutGauge φ (C.window (l, rimSide l r)).1

/-- The suture function of the gap on such a line, signed as the suture function on the rim. -/
def rimValue (δ : ℝ) (l : P.rim φ) (r t : Ioo (-1 : ℝ) 1) : ℝ :=
  |P.sign (C.rimPoint l r t)| * (C.rimGauge l r + δ - C.rimGauge l r * (C.depth * t)) -
    C.depth * t * (C.width * r)

variable {l : P.rim φ} {r r' t : Ioo (-1 : ℝ) 1}

theorem abs_rimSide (l : P.rim φ) (r : Ioo (-1 : ℝ) 1) : |(rimSide l r : ℝ)| = |(r : ℝ)| := by
  unfold rimSide
  split_ifs
  · rfl
  · exact abs_neg _

theorem abs_rimSide_sub (l : P.rim φ) (r r' : Ioo (-1 : ℝ) 1) :
    |(rimSide l r : ℝ) - rimSide l r'| = |(r : ℝ) - r'| := by
  unfold rimSide
  split_ifs
  · rfl
  · rw [← abs_neg]
    congr 1
    ring

theorem gauge_rimPoint (ht : 0 ≤ t.1) :
    cutGauge φ (C.rimPoint l r t) = C.rimGauge l r := by
  simp only [cutGauge, rimPoint, rimGauge, C.apply_collar_of_mem ⟨_, rfl⟩ ht]

theorem re_window_rimSide_pos : 0 < (φ (C.window (l, rimSide l r)).1).re := C.re_window_pos _ _

theorem continuous_rimValue (δ : ℝ) (l : P.rim φ) (r : Ioo (-1 : ℝ) 1) :
    Continuous (C.rimValue δ l r) := by
  have h : Continuous (C.rimPoint l r) := C.isOpenEmbedding_collar.continuous.comp
    (continuous_const.prodMk continuous_id)
  exact (((P.continuous_sign.comp h).abs).mul (by fun_prop)).sub (by fun_prop)

/-- The suture function of the gap at such a point is the signed value. -/
theorem gapSign_rimPoint_eq_zero_iff (hl : P.sign l.1 ≠ 0) (ht : 0 ≤ t.1) (δ : ℝ) :
    P.gapSign φ δ (C.rimPoint l r t) = 0 ↔ C.rimValue δ l r t = 0 := by
  have hv : (φ (C.rimPoint l r t)).im = C.width * rimSide l r := by
    rw [rimPoint, C.apply_collar_of_mem ⟨_, rfl⟩ ht, C.im_window]
  have hh : P.height (C.rimPoint l r t) = C.depth * t := C.height_collar _ _
  rw [gapSign, hv, hh, C.gauge_rimPoint ht, rimValue]
  have hs := C.pos_sign_line_iff l (rimSide l r) t
  rcases lt_or_gt_of_ne hl with h | h
  · have hneg : P.sign (C.rimPoint l r t) < 0 := by
      rcases C.sign_line l (rimSide l r) t with ⟨-, e⟩ | ⟨h1, -⟩ | ⟨-, h2⟩
      · rwa [rimPoint, e]
      · linarith [C.margin_pos]
      · exact lt_of_le_of_lt h2 (by linarith [C.margin_pos])
    rw [abs_of_neg hneg, show (rimSide l r : ℝ) = -r from by rw [rimSide, if_neg h.not_gt]]
    constructor <;> intro h <;> linarith
  · rw [abs_of_pos (show 0 < P.sign (C.rimPoint l r t) from hs.2 h),
      show (rimSide l r : ℝ) = r from by rw [rimSide, if_pos h]]

/-- Membership of such a point in the zeros in the gap. -/
theorem rimPoint_mem_gapSurface_iff (hl : P.sign l.1 ≠ 0) (ht : 0 ≤ t.1) (δ : ℝ) :
    C.rimPoint l r t ∈ P.gapSurface φ δ ↔
      C.rimGauge l r * (C.depth * t) ≤ δ ∧ C.rimValue δ l r t = 0 := by
  have hh : P.height (C.rimPoint l r t) = C.depth * t := C.height_collar _ _
  simp only [gapSurface, mem_ofPred_eq, hh, C.gauge_rimPoint ht,
    C.gapSign_rimPoint_eq_zero_iff hl ht]
  exact ⟨fun h => h.2, fun h => ⟨mul_nonneg C.depth_pos.le ht, h⟩⟩

/-- The gauge grows with the distance from the rim. -/
theorem rimGauge_mono (hφ : P.IsSheet φ) (hr : 0 ≤ r.1) (hrr : r.1 ≤ r'.1) :
    C.rimGauge l r ≤ C.rimGauge l r' := by
  have hv : ∀ x : Ioo (-1 : ℝ) 1,
      |(φ (C.window (l, rimSide l x)).1).im| = C.width * |x.1| := fun x => by
    rw [C.im_window, abs_mul, abs_of_pos C.width_pos, abs_rimSide]
  have hle : |(φ (C.window (l, rimSide l r)).1).im| ≤ |(φ (C.window (l, rimSide l r')).1).im| := by
    rw [hv, hv, abs_of_nonneg hr, abs_of_nonneg (hr.trans hrr)]
    exact mul_le_mul_of_nonneg_left hrr C.width_pos.le
  have := sq_im_sub_le_normSq_sub (norm_eq_one hφ _) (norm_eq_one hφ _) C.re_window_rimSide_pos
    C.re_window_rimSide_pos hle
  simp only [rimGauge, cutGauge]
  linarith [sq_le_sq.2 hle]

/-- Near the rim it grows slowly. -/
theorem rimGauge_sub_le (hφ : P.IsSheet φ) (hr : 0 ≤ r.1) (hrr : r.1 ≤ r'.1)
    (hre : 1 / 2 ≤ (φ (C.window (l, rimSide l r')).1).re) :
    C.rimGauge l r' - C.rimGauge l r ≤ 4 * (C.width * r') * (C.width * (r' - r)) := by
  have hw := C.width_pos
  have hmono := C.rimGauge_mono (l := l) hφ hr hrr
  have hn : ∀ x, ‖φ (C.window (l, rimSide l x)).1‖ = 1 := fun x => norm_eq_one hφ _
  have hv : ∀ x : Ioo (-1 : ℝ) 1, (φ (C.window (l, rimSide l x)).1).im ^ 2 = (C.width * x) ^ 2 :=
    fun x => by rw [C.im_window, mul_pow, mul_pow, ← sq_abs (rimSide l x : ℝ), abs_rimSide, sq_abs]
  have e1 : C.rimGauge l r = 2 * (1 - (φ (C.window (l, rimSide l r)).1).re) :=
    normSq_sub_one_eq (hn r)
  have e2 : C.rimGauge l r' = 2 * (1 - (φ (C.window (l, rimSide l r')).1).re) :=
    normSq_sub_one_eq (hn r')
  rw [e1, e2] at hmono ⊢
  set a := (φ (C.window (l, rimSide l r)).1).re
  set b := (φ (C.window (l, rimSide l r')).1).re
  have ha : a * a + (C.width * r) ^ 2 = 1 := by
    rw [← hv, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hn r, one_pow]
  have hb : b * b + (C.width * r') ^ 2 = 1 := by
    rw [← hv, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hn r', one_pow]
  have h1 : (a - b) * 1 ≤ (a - b) * (a + b) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h2 : (C.width * r' + C.width * r) * (C.width * (r' - r)) ≤
      2 * (C.width * r') * (C.width * (r' - r)) :=
    mul_le_mul_of_nonneg_right (by linarith [mul_le_mul_of_nonneg_left hrr hw.le])
      (mul_nonneg hw.le (sub_nonneg.2 hrr))
  linarith [show (a - b) * (a + b) = (C.width * r' + C.width * r) * (C.width * (r' - r)) by
    linear_combination ha - hb]

namespace Bounds.IsGapThin

variable {C} {B : C.Bounds} {L c δ : ℝ} (hB : B.IsGapThin L c δ)
include hB

omit hB in
theorem sign_ne_zero_of_le (hl : C.margin / 4 ≤ |P.sign l.1|) : P.sign l.1 ≠ 0 := fun h => by
  rw [h, abs_zero] at hl
  linarith [C.margin_pos]

/-- At a zero the imaginary part outweighs the speed of the suture function. -/
theorem speed_lt (hl : C.margin / 4 ≤ |P.sign l.1|)
    (ht : 0 ≤ t.1) (htc : C.depth * t ≤ c) (hr : 0 ≤ r.1)
    (hz : C.rimPoint l r t ∈ P.gapSurface φ δ) :
    B.speed * (C.rimGauge l r + δ) < C.depth * (C.width * r) := by
  have hc := hB.height_pos
  have hm := C.margin_pos
  have hd0 : 0 ≤ C.rimGauge l r := Complex.normSq_nonneg _
  have hpos : 0 < C.rimGauge l r + δ := add_pos_of_nonneg_of_pos hd0 hB.width_pos
  have h0 := ((C.rimPoint_mem_gapSurface_iff (sign_ne_zero_of_le hl) ht δ).1 hz).2
  have hρ : C.margin / 4 ≤ |P.sign (C.rimPoint l r t)| :=
    (C.le_abs_sign_line_iff (by linarith) l (rimSide l r) t).2 hl
  have hA := (hB.weight_mem_Icc hz.1 (by rw [rimPoint, C.height_collar]; exact htc)).1
  rw [C.gauge_rimPoint ht, show P.height (C.rimPoint l r t) = C.depth * t from C.height_collar _ _]
    at hA
  have h1 : C.margin / 4 * ((C.rimGauge l r + δ) / 2) ≤ C.depth * t * (C.width * r) := by
    rw [← sub_eq_zero.1 h0]
    exact mul_le_mul hρ hA (by linarith) (abs_nonneg _)
  have h2 : C.depth * t * (C.width * r) ≤ c * (C.width * r) :=
    mul_le_mul_of_nonneg_right htc (mul_nonneg C.width_pos.le hr)
  have hwr : 0 < C.width * r := by
    by_contra hle
    have : c * (C.width * r) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc.le (not_lt.1 hle)
    nlinarith [mul_pos hm hpos]
  have h3 : C.margin * (B.speed * (C.rimGauge l r + δ)) ≤ 8 * B.speed * c * (C.width * r) := by
    have := mul_le_mul_of_nonneg_left (h1.trans h2) (zero_le_one.trans B.one_le_speed)
    linarith
  have h4 : 8 * B.speed * c * (C.width * r) ≤ C.margin * C.depth * C.width / 4 * (C.width * r) :=
    mul_le_mul_of_nonneg_right (by linarith [hB.height_margin]) hwr.le
  have h5 : C.margin * C.depth * C.width / 4 * (C.width * r) <
      C.margin * (C.depth * (C.width * r)) := by
    have := mul_le_of_le_one_right (mul_pos (mul_pos hm C.depth_pos) hwr).le C.width_lt_one.le
    nlinarith [mul_pos (mul_pos hm C.depth_pos) hwr]
  exact lt_of_mul_lt_mul_left (by linarith) hm.le

/-- Above a zero the value is negative. -/
theorem rimValue_neg (hl : C.margin / 4 ≤ |P.sign l.1|)
    (ht : 0 ≤ t.1) (hr : 0 ≤ r.1) (hz : C.rimPoint l r t ∈ P.gapSurface φ δ)
    {t' : Ioo (-1 : ℝ) 1} (htt : t.1 < t'.1) (htc : C.depth * t' ≤ c) :
    C.rimValue δ l r t' < 0 := by
  have hD := C.depth_pos
  have hd0 : 0 ≤ C.rimGauge l r := Complex.normSq_nonneg _
  have hdt : 0 < (t' : ℝ) - t := sub_pos.2 htt
  have hspeed := hB.speed_lt hl ht ((mul_le_mul_of_nonneg_left htt.le hD.le).trans htc) hr hz
  have h0 := ((C.rimPoint_mem_gapSurface_iff (sign_ne_zero_of_le hl) ht δ).1 hz).2
  have hρ : |P.sign (C.rimPoint l r t')| - |P.sign (C.rimPoint l r t)| ≤
      B.speed * ((t' : ℝ) - t) := by
    refine (abs_sub_abs_le_abs_sub _ _).trans ((B.sign_collar _ t' t).trans_eq ?_)
    rw [abs_of_pos hdt]
  have ht' : 0 ≤ t'.1 := ht.trans htt.le
  have hA0 : 0 ≤ C.rimGauge l r + δ - C.rimGauge l r * (C.depth * t') := by
    nlinarith [mul_le_mul_of_nonneg_left htc hd0, hB.height_le_half, hB.width_pos]
  have hA1 : C.rimGauge l r + δ - C.rimGauge l r * (C.depth * t') ≤ C.rimGauge l r + δ := by
    linarith [mul_nonneg hd0 (mul_nonneg hD.le ht')]
  simp only [rimValue] at h0 ⊢
  have h1 : (|P.sign (C.rimPoint l r t')| - |P.sign (C.rimPoint l r t)|) *
      (C.rimGauge l r + δ - C.rimGauge l r * (C.depth * t')) ≤
        B.speed * ((t' : ℝ) - t) * (C.rimGauge l r + δ) :=
    (mul_le_mul_of_nonneg_right hρ hA0).trans (mul_le_mul_of_nonneg_left hA1
      (mul_nonneg (zero_le_one.trans B.one_le_speed) hdt.le))
  have h2 := mul_lt_mul_of_pos_left hspeed hdt
  have h3 : 0 ≤ |P.sign (C.rimPoint l r t)| * (C.rimGauge l r * (C.depth * ((t' : ℝ) - t))) := by
    positivity
  linarith

/-- Over a point of the window there is at most one zero. -/
theorem rimPoint_unique (hl : C.margin / 4 ≤ |P.sign l.1|)
    (hr : 0 ≤ r.1) {t' : Ioo (-1 : ℝ) 1} (hz : C.rimPoint l r t ∈ P.gapSurface φ δ)
    (hz' : C.rimPoint l r t' ∈ P.gapSurface φ δ) (htc : C.depth * t ≤ c)
    (htc' : C.depth * t' ≤ c) : t = t' := by
  have h0 : ∀ {s : Ioo (-1 : ℝ) 1}, C.rimPoint l r s ∈ P.gapSurface φ δ → 0 ≤ s.1 := fun h =>
    nonneg_of_mul_nonneg_right (C.height_collar _ _ ▸ h.1) C.depth_pos
  have hne := sign_ne_zero_of_le hl
  rcases lt_trichotomy t.1 t'.1 with h | h | h
  · exact absurd ((C.rimPoint_mem_gapSurface_iff hne (h0 hz') δ).1 hz').2
      (hB.rimValue_neg hl (h0 hz) hr hz h htc').ne
  · exact Subtype.ext h
  · exact absurd ((C.rimPoint_mem_gapSurface_iff hne (h0 hz) δ).1 hz).2
      (hB.rimValue_neg hl (h0 hz') hr hz' h htc).ne

/-- A level with non-positive value has a zero below it. -/
theorem exists_rimPoint_of_value_le (hl : C.margin / 4 ≤ |P.sign l.1|)
    {T : Ioo (-1 : ℝ) 1} (hT : 0 ≤ T.1) (hTc : C.depth * T ≤ c)
    (hTd : C.rimGauge l r * (C.depth * T) ≤ δ) (hv : C.rimValue δ l r T ≤ 0)
    (hv' : C.rimValue δ l r T = 0 → C.depth * T < c) :
    ∃ t : Ioo (-1 : ℝ) 1, 0 ≤ t.1 ∧ C.depth * t < c ∧
      C.rimPoint l r t ∈ P.gapSurface φ δ := by
  let lev : ℝ → Ioo (-1 : ℝ) 1 := fun s => ⟨max 0 (min T.1 s),
    lt_of_lt_of_le (by norm_num) (le_max_left _ _),
    max_lt zero_lt_one (lt_of_le_of_lt (min_le_left _ _) T.2.2)⟩
  have hlev : ∀ s ∈ Icc 0 T.1, (lev s).1 = s := fun s hs => by
    show max _ (min _ s) = s
    rw [min_eq_right hs.2, max_eq_right hs.1]
  have hf : Continuous fun s => C.rimValue δ l r (lev s) :=
    (C.continuous_rimValue δ l r).comp (by fun_prop)
  have e0 : lev 0 = ⟨0, by norm_num⟩ := Subtype.ext (hlev 0 ⟨le_rfl, hT⟩)
  have eT : lev T = T := Subtype.ext (hlev _ ⟨hT, le_rfl⟩)
  have h0 : 0 ≤ C.rimValue δ l r (lev 0) := by
    rw [e0, rimValue]
    simp only [mul_zero, zero_mul, sub_zero]
    exact mul_nonneg (abs_nonneg _) (add_nonneg (Complex.normSq_nonneg _) hB.width_pos.le)
  obtain ⟨s, hs, hse⟩ := intermediate_value_Icc' hT hf.continuousOn
    (show (0 : ℝ) ∈ Icc _ _ from ⟨eT.symm ▸ hv, h0⟩)
  have hsle : C.depth * (lev s).1 ≤ C.depth * T := by
    rw [hlev s hs]
    exact mul_le_mul_of_nonneg_left hs.2 C.depth_pos.le
  refine ⟨lev s, le_max_left _ _, ?_,
    (C.rimPoint_mem_gapSurface_iff (sign_ne_zero_of_le hl) (le_max_left _ _) δ).2
      ⟨(mul_le_mul_of_nonneg_left hsle (Complex.normSq_nonneg _)).trans hTd, hse⟩⟩
  rcases hs.2.lt_or_eq with h | h
  · refine lt_of_lt_of_le ?_ hTc
    rw [hlev s hs]
    exact mul_lt_mul_of_pos_left h C.depth_pos
  · rw [hlev s hs, h]
    refine hv' ?_
    rw [← eT, ← h]
    exact hse

/-- Where the gauge is at most the width over the height, the value at the height falls away from
the rim. -/
theorem rimValue_height_antitone (hφ : P.IsSheet φ) (hr : 0 ≤ r.1) (hrr : r.1 ≤ r'.1)
    {T : Ioo (-1 : ℝ) 1} (hT : C.depth * T = c) (hd : C.rimGauge l r' ≤ δ / c) :
    C.rimValue δ l r' T ≤ C.rimValue δ l r T := by
  have hc := hB.height_pos
  have hw := C.width_pos
  have hδ := hB.width_pos
  have hM := B.one_le_bound
  have hK := B.one_le_speed
  have hc1 := hB.height_le_half
  have hT0 : 0 ≤ T.1 := nonneg_of_mul_nonneg_right (hT.symm ▸ hc.le) C.depth_pos
  set S := Real.sqrt (δ / c)
  have hSsq : S ^ 2 = δ / c := Real.sq_sqrt (by positivity)
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  have hu : C.width * r' ≤ S := by
    refine Real.le_sqrt_of_sq_le (le_trans ?_ hd)
    refine le_trans (le_of_eq ?_) (sq_im_le_normSq_sub_one (φ (C.window (l, rimSide l r')).1))
    rw [C.im_window, mul_pow, mul_pow, ← sq_abs (rimSide l r' : ℝ), abs_rimSide, sq_abs]
  have hSsmall : 8 * B.bound * B.speed * S ≤ c * C.width := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hc.le hw.le) ?_
    rw [mul_pow, mul_pow, mul_pow, hSsq, mul_div_assoc', div_le_iff₀ hc]
    linarith [hB.width_rim]
  have hre : 1 / 2 ≤ (φ (C.window (l, rimSide l r')).1).re := by
    have := normSq_sub_one_eq (norm_eq_one hφ (C.window (l, rimSide l r')))
    have h1 : δ / c ≤ 1 := by
      rw [div_le_one hc]
      nlinarith [hB.width_height, pow_lt_one₀ hw.le C.width_lt_one two_ne_zero]
    simp only [rimGauge, cutGauge] at hd
    linarith
  have hΔ : 0 ≤ (r' : ℝ) - r := sub_nonneg.2 hrr
  have hdd := C.rimGauge_sub_le hφ (l := l) hr hrr hre
  have hρ : |P.sign (C.rimPoint l r' T)| - |P.sign (C.rimPoint l r T)| ≤
      B.speed * ((r' : ℝ) - r) := by
    refine (abs_sub_abs_le_abs_sub _ _).trans ((B.sign_window l _ _ T).trans_eq ?_)
    rw [abs_rimSide_sub, abs_of_nonneg hΔ]
  have hd0 : ∀ x, 0 ≤ C.rimGauge l x := fun x => Complex.normSq_nonneg _
  have hA0 : 0 ≤ C.rimGauge l r' + δ - C.rimGauge l r' * c := by
    nlinarith [hd0 r']
  have hA1 : C.rimGauge l r' + δ - C.rimGauge l r' * c ≤ 2 * (δ / c) := by
    have h1 : δ ≤ δ / c := by
      rw [le_div_iff₀ hc]
      exact mul_le_of_le_one_right hδ.le (by linarith)
    linarith [mul_nonneg (hd0 r') hc.le]
  have h1 : (|P.sign (C.rimPoint l r' T)| - |P.sign (C.rimPoint l r T)|) *
      (C.rimGauge l r' + δ - C.rimGauge l r' * c) ≤ B.speed * ((r' : ℝ) - r) * (2 * (δ / c)) :=
    (mul_le_mul_of_nonneg_right hρ hA0).trans (mul_le_mul_of_nonneg_left hA1 (by positivity))
  have h2 : |P.sign (C.rimPoint l r T)| * ((C.rimGauge l r' - C.rimGauge l r) * (1 - c)) ≤
      B.bound * (4 * S * (C.width * ((r' : ℝ) - r))) := by
    refine mul_le_mul (B.abs_sign_le _ (C.height_nonneg _ hT0)) ?_
      (mul_nonneg (sub_nonneg.2 (C.rimGauge_mono hφ hr hrr)) (by linarith)) (by linarith)
    refine (mul_le_of_le_one_right (sub_nonneg.2 (C.rimGauge_mono hφ hr hrr)) (by linarith)).trans
      (hdd.trans ?_)
    exact mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hw.le hΔ)
  have h3 : B.speed * (2 * (δ / c)) + B.bound * (4 * S * C.width) ≤ c * C.width := by
    have hS1 : S ≤ 1 := by
      have : 1 ≤ B.bound * B.speed := one_le_mul_of_one_le_of_one_le hM hK
      nlinarith [mul_le_mul_of_nonneg_right this hS0, mul_le_mul_of_nonneg_right hc1 hw.le,
        C.width_lt_one]
    rw [← hSsq]
    have e1 : B.speed * (2 * S ^ 2) ≤ c * C.width / 4 := by
      have := mul_le_mul_of_nonneg_left hS1 (mul_nonneg (zero_le_one.trans hK) hS0)
      have := mul_le_mul_of_nonneg_right hM (mul_nonneg (zero_le_one.trans hK) hS0)
      linarith
    have e2 : B.bound * (4 * S * C.width) ≤ c * C.width / 2 := by
      have := mul_le_of_le_one_right (mul_nonneg (zero_le_one.trans hM) hS0) C.width_lt_one.le
      have := mul_le_mul_of_nonneg_left hK (mul_nonneg (zero_le_one.trans hM) hS0)
      linarith
    linarith [mul_pos hc hw]
  have h4 := mul_le_mul_of_nonneg_right h3 hΔ
  simp only [rimValue, hT]
  linarith

/-- The value at the height at the point with imaginary part the square root of the width is
negative. -/
theorem rimValue_section_neg (hφ : P.IsSheet φ) {T a : Ioo (-1 : ℝ) 1} (hT : C.depth * T = c)
    (ha : C.width * a = Real.sqrt δ) :
    C.rimGauge l a ≤ δ / c ∧ C.rimValue δ l a T < 0 := by
  have hc := hB.height_pos
  have hw := C.width_pos
  have hδ := hB.width_pos
  have hc1 := hB.height_le_half
  have hT0 : 0 ≤ T.1 := nonneg_of_mul_nonneg_right (hT.symm ▸ hc.le) C.depth_pos
  have hd : C.rimGauge l a ≤ 2 * δ := by
    refine (normSq_sub_one_le_two_mul (norm_eq_one hφ _) C.re_window_rimSide_pos.le).trans ?_
    rw [C.im_window, mul_pow, ← sq_abs (rimSide l a : ℝ), abs_rimSide, sq_abs, ← mul_pow, ha,
      Real.sq_sqrt hδ.le]
  refine ⟨hd.trans ?_, ?_⟩
  · rw [le_div_iff₀ hc]
    nlinarith
  have h1 : 3 * B.bound * Real.sqrt δ < c := by
    refine lt_of_pow_lt_pow_left₀ 2 hc.le ?_
    rw [mul_pow, Real.sq_sqrt hδ.le]
    nlinarith [hB.width_band, pow_le_pow_of_le_one hc.le (by linarith : c ≤ 1)
      (show 2 ≤ 4 by norm_num), mul_pos (pow_pos (zero_lt_one.trans_le B.one_le_bound) 2) hδ]
  have hd0 : 0 ≤ C.rimGauge l a := Complex.normSq_nonneg _
  have h2 : |P.sign (C.rimPoint l a T)| *
      (C.rimGauge l a + δ - C.rimGauge l a * c) ≤ B.bound * (3 * δ) :=
    mul_le_mul (B.abs_sign_le _ (C.height_nonneg _ hT0))
      (by linarith [mul_nonneg hd0 hc.le])
      (by nlinarith) (zero_le_one.trans B.one_le_bound)
  have h3 := mul_lt_mul_of_pos_right h1 (Real.sqrt_pos.2 hδ)
  rw [mul_assoc, Real.mul_self_sqrt hδ.le] at h3
  simp only [rimValue, hT, ha]
  linarith

/-- Above the width over the gauge, on the cut, a negative value stays negative towards the
rim. -/
theorem rimValue_cut_le (hφ : P.IsSheet φ) (hl : C.margin / 4 ≤ |P.sign l.1|)
    (hr : 0 < r.1) (hrr : r.1 ≤ r'.1) {T T' : Ioo (-1 : ℝ) 1}
    (hT : IsOnCut C c δ (C.window (l, rimSide l r)) T)
    (hT' : IsOnCut C c δ (C.window (l, rimSide l r')) T') (h : C.rimValue δ l r' T' ≤ 0) :
    C.rimValue δ l r T ≤ 0 := by
  have hδ := hB.width_pos
  have hw := C.width_pos
  have key : ∀ {x : Ioo (-1 : ℝ) 1} {τ : Ioo (-1 : ℝ) 1}, 0 ≤ x.1 →
      IsOnCut C c δ (C.window (l, rimSide l x)) τ →
      (C.rimValue δ l x τ ≤ 0 ↔ |P.sign (C.rimPoint l x τ)| ≤
        δ * |(φ (C.window (l, rimSide l x)).1).im| /
          cutGauge φ (C.window (l, rimSide l x)).1 ^ 2) := by
    intro x τ hx hτ
    obtain ⟨hd, he⟩ := hτ.depth_mul_eq hδ ⟨_, rfl⟩
    have hv : |(φ (C.window (l, rimSide l x)).1).im| = C.width * x := by
      rw [C.im_window, abs_mul, abs_of_pos hw, abs_rimSide, abs_of_nonneg hx]
    rw [hv, le_div_iff₀ (pow_pos hd 2)]
    simp only [rimValue, rimGauge, he, sub_nonpos]
    rw [mul_div_cancel₀ _ hd.ne', add_sub_cancel_right, div_mul_eq_mul_div, le_div_iff₀ hd]
    constructor <;> intro h <;> linarith
  rw [key hr.le hT]
  rw [key (hr.le.trans hrr) hT'] at h
  have hmul : 0 < (rimSide l r : ℝ) * rimSide l r' := by
    unfold rimSide
    split_ifs
    · exact mul_pos hr (hr.trans_le hrr)
    · show 0 < -r.1 * -r'.1
      rw [neg_mul_neg]
      exact mul_pos hr (hr.trans_le hrr)
  have hss : |(rimSide l r : ℝ)| ≤ |(rimSide l r' : ℝ)| := by
    rw [abs_rimSide, abs_rimSide, abs_of_pos hr, abs_of_pos (hr.trans_le hrr)]
    exact hrr
  have hs0 : (rimSide l r : ℝ) ≠ 0 := left_ne_zero_of_mul hmul.ne'
  have hs0' : (rimSide l r' : ℝ) ≠ 0 := right_ne_zero_of_mul hmul.ne'
  have hanti := hB.level_antitone hφ (l := l) hs0 hss
  rcases lt_or_ge |P.sign l.1| C.margin with hsmall | hbig
  · rw [rimPoint, C.sign_collar_window_eq _ _ hsmall] at h ⊢
    linarith
  have hp : C.margin / 2 ≤ |P.sign (C.rimPoint l r' T')| :=
    (C.le_abs_sign_line_iff le_rfl l (rimSide l r') T').2 (by linarith [C.margin_pos])
  have hd := hB.abs_sign_sub_le hφ hT hT' hmul hss (IsThin.cube_im_le hφ hδ hs0' (hp.trans h))
  have := (abs_sub_abs_le_abs_sub (P.sign (C.rimPoint l r T))
    (P.sign (C.rimPoint l r' T'))).trans hd
  linarith

/-- Between a point over which there is a zero and the point with imaginary part the square root
of the width there are zeros over all points. -/
theorem exists_rimPoint_between (hφ : P.IsSheet φ) (hl : C.margin / 4 ≤ |P.sign l.1|)
    {a r₀ t₀ : Ioo (-1 : ℝ) 1} (ha : C.width * a = Real.sqrt δ) (hr₀ : 0 ≤ r₀.1)
    (hz : C.rimPoint l r₀ t₀ ∈ P.gapSurface φ δ) (htc : C.depth * t₀ < c)
    (hr : r.1 ∈ uIcc r₀.1 a.1) :
    ∃ t : Ioo (-1 : ℝ) 1, 0 ≤ t.1 ∧ C.depth * t < c ∧
      C.rimPoint l r t ∈ P.gapSurface φ δ := by
  have hc := hB.height_pos
  have hD := C.depth_pos
  have hδ := hB.width_pos
  have ha0 : 0 < a.1 := pos_of_mul_pos_right (ha.symm ▸ Real.sqrt_pos.2 hδ) C.width_pos.le
  have ht₀ : 0 ≤ t₀.1 := nonneg_of_mul_nonneg_right (C.height_collar _ _ ▸ hz.1) hD
  have hrpos : 0 ≤ r.1 := (le_inf hr₀ ha0.le).trans hr.1
  let Tc : Ioo (-1 : ℝ) 1 := ⟨c / C.depth, lt_of_lt_of_le (by norm_num) (div_pos hc hD).le,
    (div_lt_one hD).2 (by linarith [hB.height_lt_depth])⟩
  have hTc : C.depth * Tc = c := mul_div_cancel₀ _ hD.ne'
  have hTc0 : 0 ≤ Tc.1 := (div_pos hc hD).le
  have hlow : t₀.1 < Tc.1 := (lt_div_iff₀' hD).2 htc
  rcases le_or_gt (C.rimGauge l r) (δ / c) with hd | hd
  · -- near the rim
    have hneg : C.rimValue δ l r Tc < 0 := by
      rcases le_or_gt a.1 r.1 with h | h
      · exact lt_of_le_of_lt (hB.rimValue_height_antitone hφ ha0.le h hTc hd)
          (hB.rimValue_section_neg hφ hTc ha).2
      · have hr₀r : r₀.1 ≤ r.1 := by
          rcases le_total r₀.1 a.1 with h' | h'
          · rw [uIcc_of_le h'] at hr
            exact hr.1
          · rw [uIcc_of_ge h'] at hr
            linarith [hr.1]
        rcases eq_or_lt_of_le hr₀r with h' | h'
        · obtain rfl : r₀ = r := Subtype.ext h'
          exact hB.rimValue_neg hl ht₀ hr₀ hz hlow hTc.le
        · exact lt_of_le_of_lt (hB.rimValue_height_antitone hφ hr₀ h'.le hTc hd)
            (hB.rimValue_neg hl ht₀ hr₀ hz hlow hTc.le)
    exact hB.exists_rimPoint_of_value_le hl hTc0 hTc.le
      (by rw [hTc]; exact (le_div_iff₀ hc).1 hd) hneg.le fun h => absurd h hneg.ne
  · -- away from it
    have hra : a.1 < r.1 := by
      by_contra hle
      exact (((C.rimGauge_mono hφ hrpos (not_lt.1 hle)).trans
        (hB.rimValue_section_neg hφ hTc ha).1).not_gt hd)
    have hrr₀ : r.1 ≤ r₀.1 := by
      rcases le_total r₀.1 a.1 with h' | h'
      · rw [uIcc_of_le h'] at hr
        linarith [hr.2]
      · rw [uIcc_of_ge h'] at hr
        exact hr.2
    have hdr : 0 < C.rimGauge l r := lt_trans (div_pos hδ hc) hd
    have hd₀ : δ / c < C.rimGauge l r₀ := hd.trans_le (C.rimGauge_mono hφ hrpos hrr₀)
    have hmk : ∀ {x : Ioo (-1 : ℝ) 1}, δ / c < C.rimGauge l x →
        ∃ T : Ioo (-1 : ℝ) 1, IsOnCut C c δ (C.window (l, rimSide l x)) T ∧
          C.depth * T < c ∧ C.rimGauge l x * (C.depth * T) = δ := fun {x} hx => by
      obtain ⟨T, hT⟩ := hB.toIsThin.exists_isOnCut hφ (x := C.window (l, rimSide l x)) hx.le
      refine ⟨T, hT, (hB.gauge_of_isOnCut hT).2.2 hx, ?_⟩
      rw [← C.gauge_rimPoint hT.pos.le]
      exact hT.eq
    obtain ⟨T, hT, hTlt, hTd⟩ := hmk hd
    obtain ⟨T₀, hT₀, hT₀lt, hT₀d⟩ := hmk hd₀
    have hv₀ : C.rimValue δ l r₀ T₀ ≤ 0 := by
      have hne := sign_ne_zero_of_le hl
      have hle := ((C.rimPoint_mem_gapSurface_iff hne ht₀ δ).1 hz).1
      rw [← hT₀d] at hle
      rcases (le_of_mul_le_mul_left (le_of_mul_le_mul_left hle ((div_pos hδ hc).trans hd₀))
        hD).lt_or_eq with h | h
      · exact (hB.rimValue_neg hl ht₀ hr₀ hz h hT₀lt.le).le
      · obtain rfl : t₀ = T₀ := Subtype.ext h
        exact ((C.rimPoint_mem_gapSurface_iff hne ht₀ δ).1 hz).2.le
    exact hB.exists_rimPoint_of_value_le hl hT.pos.le hTlt.le hTd.le
      (hB.rimValue_cut_le hφ hl (ha0.trans hra) hrr₀ hT hT₀ hv₀) fun _ => hTlt

end Bounds.IsGapThin

end Canon.Sutured.CutCollar

end
