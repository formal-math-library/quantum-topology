/-
The planar domain of the reference configuration and the intervals it leaves free.
-/
import Canon.Lemmas.Analysis.DefiningQuotient
import Canon.Lemmas.Manifold3.TunnelFilling.ReferenceFunction
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# The planar domain of the reference configuration

Over the plane `z = 0` the reference configuration with `t` tunnels is the part `innerEdge t x ≤ y²`
of the closed unit disc.  The edge `innerEdge t x` is positive exactly over the holes of the
standard handlebody of genus `t + 1`, so it is a positive multiple of a smooth function which is
`r² - (x - c)²` near the hole of centre `c`.

## Main results

* `Manifold3.TunnelFilling.refPlane_nonneg_iff`: the planar domain.
* `Manifold3.TunnelFilling.fderiv_refPlane_ne_zero`: its boundary is regular.
* `Manifold3.TunnelFilling.exists_holeEdge_eq_mul`: the comparison with the holes.
-/

open scoped ContDiff Topology
open Set Filter

noncomputable section

namespace Manifold3.TunnelFilling

/-- Two functions with the same negative set have the same zeros at the regular zeros of the
first. -/
theorem eq_zero_of_neg_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : E → ℝ}
    {p : E} (hf : f p = 0) (hdf : fderiv ℝ f p ≠ 0) (hg : ContinuousAt g p)
    (h : ∀ᶠ x in 𝓝 p, (f x < 0 ↔ g x < 0)) : g p = 0 := by
  have h1 : 0 ≤ g p := not_lt.1 fun hlt => absurd (h.self_of_nhds.2 hlt) (by rw [hf]; simp)
  refine le_antisymm (not_lt.1 fun hlt => hdf ?_) h1
  refine IsLocalMin.fderiv_eq_zero ?_
  filter_upwards [h, hg.eventually (eventually_gt_nhds hlt)] with x hx hx'
  rw [hf]
  exact not_lt.1 fun hlt' => absurd (hx.1 hlt') (not_lt.2 hx'.le)

variable {t : ℕ}

/-- The planar function of the reference configuration. -/
def refPlane (t : ℕ) (p : ℝ × ℝ) : ℝ := refFn t (p.1, p.2, 0)

/-- The boundary level of the tunnels over the line `y = z = 0`. -/
def lineLevel (t : ℕ) (x : ℝ) : ℝ := 1 - 2 * coverSum t x 0

/-- The squared half-width of the planar hole at `x`. -/
def innerEdge (t : ℕ) (x : ℝ) : ℝ :=
  (span t x - √(span t x ^ 2 - 4 * drop t x * bendSq (reach t) (lineLevel t x))) / 2

/-- The planar function is smooth. -/
theorem contDiff_refPlane (t : ℕ) : ContDiff ℝ ∞ (refPlane t) :=
  (contDiff_refFn t).comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const))

/-- The span squared exceeds four times the drop by the squared margin. -/
theorem span_sq_sub (t : ℕ) (x : ℝ) : span t x ^ 2 - 4 * drop t x = margin t ^ 2 := by
  unfold span drop margin
  ring

/-- The drop times the value of the level is at most the drop. -/
theorem drop_mul_le (t : ℕ) (x : ℝ) :
    drop t x * bendSq (reach t) (lineLevel t x) ≤ drop t x := by
  by_cases h : coverSum t x 0 = 0
  · rw [lineLevel, h, mul_zero, sub_zero, bendSq_one (one_lt_reach t), mul_one]
  · obtain ⟨hx, -⟩ := abs_le_of_coverSum_ne_zero le_rfl h
    have hpos : 0 ≤ drop t x :=
      (drop_pos (hx.trans_lt (by unfold inner; linarith [rad_pos t]))).le
    refine mul_le_of_le_one_right hpos ?_
    rw [← bendSq_one (one_lt_reach t)]
    refine (strictMono_bendSq (one_lt_reach t)).monotone ?_
    have := (coverSum_mem_Icc (t := t) (x := x) le_rfl).1
    unfold lineLevel
    linarith

/-- The radicand of the edge is at least the squared margin. -/
theorem margin_sq_le (t : ℕ) (x : ℝ) :
    margin t ^ 2 ≤ span t x ^ 2 - 4 * drop t x * bendSq (reach t) (lineLevel t x) := by
  nlinarith [span_sq_sub t x, drop_mul_le t x]

/-- The edge is smooth. -/
theorem contDiff_innerEdge (t : ℕ) : ContDiff ℝ ∞ (innerEdge t) := by
  have hc : ContDiff ℝ ∞ (span t) := contDiff_const.sub (contDiff_const.mul (contDiff_id.pow 2))
  have hP : ContDiff ℝ ∞ (drop t) :=
    (contDiff_const.sub (contDiff_id.pow 2)).mul (contDiff_const.sub (contDiff_id.pow 2))
  have hw : ContDiff ℝ ∞ (lineLevel t) :=
    contDiff_const.sub (contDiff_const.mul (ContDiff.sum fun i _ => contDiff_cover.comp
      ((((contDiff_id.sub contDiff_const).pow 2).div_const _).add contDiff_const)))
  refine (hc.sub (((hc.pow 2).sub ((contDiff_const.mul hP).mul
    ((contDiff_bendSq (one_lt_reach t)).comp hw))).sqrt fun x => ?_)).div_const 2
  exact ((pow_pos (margin_pos t) 2).trans_le (margin_sq_le t x)).ne'

/-- The edge is at most the edge of the solid torus. -/
theorem innerEdge_le (t : ℕ) (x : ℝ) : innerEdge t x ≤ inner t ^ 2 - x ^ 2 := by
  have h : margin t ≤ √(span t x ^ 2 - 4 * drop t x * bendSq (reach t) (lineLevel t x)) :=
    Real.le_sqrt_of_sq_le (margin_sq_le t x)
  unfold innerEdge span margin at *
  linarith

/-- Where no tunnel is felt the edge is the edge of the solid torus. -/
theorem innerEdge_eq {x : ℝ} (h : coverSum t x 0 = 0) :
    innerEdge t x = inner t ^ 2 - x ^ 2 := by
  have h1 : span t x ^ 2 - 4 * drop t x * bendSq (reach t) (lineLevel t x) = margin t ^ 2 := by
    rw [lineLevel, h, mul_zero, sub_zero, bendSq_one (one_lt_reach t), mul_one]
    exact span_sq_sub t x
  rw [innerEdge, h1, Real.sqrt_sq (margin_pos t).le]
  unfold span margin
  ring

/-- Below the middle of the solid torus, the edge is the smaller root of a quadratic. -/
theorem innerEdge_le_iff {x s : ℝ} (hs : 2 * s ≤ span t x) :
    innerEdge t x ≤ s ↔ drop t x * bendSq (reach t) (lineLevel t x) ≤ s * (span t x - s) := by
  have hD := (pow_pos (margin_pos t) 2).le.trans (margin_sq_le t x)
  have hsq := Real.sq_sqrt hD
  have h0 := Real.sqrt_nonneg (span t x ^ 2 - 4 * drop t x * bendSq (reach t) (lineLevel t x))
  have key : innerEdge t x ≤ s ↔
      (span t x - 2 * s) ^ 2 ≤ span t x ^ 2 - 4 * drop t x * bendSq (reach t) (lineLevel t x) := by
    rw [← Real.le_sqrt (sub_nonneg.2 hs) hD]
    unfold innerEdge
    constructor <;> intro h <;> linarith
  rw [key]
  constructor <;> intro h <;> nlinarith

/-- Where the level is negative the edge is negative. -/
theorem innerEdge_neg {x : ℝ} (h : lineLevel t x < 0) : innerEdge t x < 0 := by
  have hne : coverSum t x 0 ≠ 0 := fun h0 => by rw [lineLevel, h0] at h; linarith
  obtain ⟨hx, -⟩ := abs_le_of_coverSum_ne_zero le_rfl hne
  have hP := drop_pos (hx.trans_lt (by unfold inner; linarith [rad_pos t]))
  have hω : bendSq (reach t) (lineLevel t x) < 0 := by
    rw [← bendSq_zero (reach t)]
    exact strictMono_bendSq (one_lt_reach t) h
  have hlt : span t x < √(span t x ^ 2 - 4 * drop t x * bendSq (reach t) (lineLevel t x)) := by
    refine (le_abs_self _).trans_lt ?_
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith [mul_neg_of_pos_of_neg hP hω])
  unfold innerEdge
  linarith

/-- In the outer part of the disc the level is one. -/
theorem level_eq_one {x s u : ℝ} (h : inner t ^ 2 + margin t / 2 ≤ x ^ 2 + s) :
    level t x s u = 1 := by
  rw [level, cutR_eq_zero h]
  ring

/-- In the outer part of the disc the planar function is the torus. -/
theorem refPlane_eq {p : ℝ × ℝ} (h : inner t ^ 2 + margin t / 2 ≤ p.1 ^ 2 + p.2 ^ 2) :
    refPlane t p = torusFn t p.1 (p.2 ^ 2) / base t p.1 := by
  have hb := (base_pos t p.1).ne'
  simp only [refPlane, refFn, level_eq_one h, depth_eq le_rfl, add_zero,
    bendSq_one (one_lt_reach t)]
  rw [Real.smoothTransition.zero_of_nonpos (by norm_num), add_zero]
  field_simp
  ring

/-- Outside the unit disc the planar function is negative. -/
theorem refPlane_neg {p : ℝ × ℝ} (h : 1 < p.1 ^ 2 + p.2 ^ 2) : refPlane t p < 0 := by
  have hi : inner t ^ 2 + margin t / 2 ≤ 1 := by
    unfold margin
    nlinarith [inner_lt_one t, inner_pos t]
  rw [refPlane_eq (hi.trans h.le)]
  refine div_neg_of_neg_of_pos ?_ (base_pos t _)
  unfold torusFn
  exact mul_neg_of_neg_of_pos (sub_neg.2 h) (by nlinarith [inner_lt_one t, inner_pos t])

/-- Near the inner circle the planar function in terms of the line level. -/
theorem refPlane_eq_inner {p : ℝ × ℝ} (h : p.1 ^ 2 + p.2 ^ 2 ≤ inner t ^ 2 + margin t / 4) :
    refPlane t p = (torusFn t p.1 (p.2 ^ 2) + base t p.1 +
      Real.smoothTransition (-2 * lineLevel t p.1 - 1)) / base t p.1 -
      bendSq (reach t) (lineLevel t p.1) := by
  have hl : level t p.1 (p.2 ^ 2) 0 = lineLevel t p.1 := by
    rw [level, cutR_eq_one h, lineLevel, mul_one]
  simp only [refPlane, refFn, hl, depth_eq le_rfl, add_zero]

/-- Between the inner circle and the outer circle the planar function is nonnegative, and
positive strictly between. -/
theorem refPlane_pos_of_inner_lt {p : ℝ × ℝ} (h : inner t ^ 2 < p.1 ^ 2 + p.2 ^ 2)
    (h1 : p.1 ^ 2 + p.2 ^ 2 < 1) : 0 < refPlane t p := by
  have hT : 0 < torusFn t p.1 (p.2 ^ 2) := mul_pos (sub_pos.2 h1) (sub_pos.2 h)
  have hb := base_pos t p.1
  have hle : bendSq (reach t) (level t p.1 (p.2 ^ 2) 0) ≤ 1 := by
    rw [← bendSq_one (one_lt_reach t)]
    exact (strictMono_bendSq (one_lt_reach t)).monotone (level_mem_Icc le_rfl).2
  have hζ := Real.smoothTransition.nonneg (-2 * level t p.1 (p.2 ^ 2) 0 - 1)
  have h2 : 1 < (torusFn t p.1 (p.2 ^ 2) + base t p.1 +
      Real.smoothTransition (-2 * level t p.1 (p.2 ^ 2) 0 - 1)) / depth t p.1 0 := by
    rw [depth_eq le_rfl, add_zero, one_lt_div hb]
    exact lt_add_of_lt_of_nonneg (lt_add_of_pos_left _ hT) hζ
  simp only [refPlane, refFn]
  exact sub_pos.2 (hle.trans_lt h2)

/-- **The planar domain** of the reference configuration. -/
theorem refPlane_nonneg_iff {p : ℝ × ℝ} (h : p.1 ^ 2 + p.2 ^ 2 ≤ 1) :
    0 ≤ refPlane t p ↔ innerEdge t p.1 ≤ p.2 ^ 2 := by
  obtain ⟨x, y⟩ := p
  simp only at h ⊢
  have hm := margin_pos t
  rcases lt_or_ge (inner t ^ 2) (x ^ 2 + y ^ 2) with hv | hv
  · refine iff_of_true ?_ ((innerEdge_le t x).trans (sub_le_iff_le_add'.2 hv.le))
    rcases h.eq_or_lt with h1 | h1
    · rw [refPlane_eq (by simp only; unfold margin at hm ⊢; linarith)]
      simp [torusFn, h1]
    · exact (refPlane_pos_of_inner_lt (p := (x, y)) hv h1).le
  have hb := base_pos t x
  rw [refPlane_eq_inner (show x ^ 2 + y ^ 2 ≤ _ by linarith), sub_nonneg]
  simp only
  by_cases hq : coverSum t x 0 = 0
  · rw [lineLevel, hq, mul_zero, sub_zero, bendSq_one (one_lt_reach t),
      Real.smoothTransition.zero_of_nonpos (by norm_num), add_zero, one_le_div hb,
      le_add_iff_nonneg_left, innerEdge_eq hq]
    constructor <;> intro h2
    · by_contra hne
      rw [not_le] at hne
      unfold torusFn at h2
      have h3 : x ^ 2 + y ^ 2 < 1 := by unfold margin at hm; linarith
      nlinarith [mul_neg_of_pos_of_neg (sub_pos.2 h3)
        (show x ^ 2 + y ^ 2 - inner t ^ 2 < 0 from sub_neg.2 (lt_sub_iff_add_lt'.1 hne))]
    · have : x ^ 2 + y ^ 2 = inner t ^ 2 := le_antisymm hv (sub_le_iff_le_add'.1 h2)
      simp [torusFn, this]
  obtain ⟨hx, -⟩ := abs_le_of_coverSum_ne_zero le_rfl hq
  rw [base_eq_drop hx] at hb ⊢
  rw [torusFn_add_drop]
  have hnn : 0 ≤ y ^ 2 * (span t x - y ^ 2) := by
    refine mul_nonneg (sq_nonneg y) ?_
    unfold span margin at *
    nlinarith
  have hζ0 := Real.smoothTransition.nonneg (-2 * lineLevel t x - 1)
  rcases lt_or_ge (lineLevel t x) 0 with hw | hw
  · refine iff_of_true (le_trans ?_ (div_nonneg (add_nonneg hnn hζ0) hb.le))
      ((innerEdge_neg hw).le.trans (sq_nonneg y))
    rw [← bendSq_zero (reach t)]
    exact (strictMono_bendSq (one_lt_reach t)).monotone hw.le
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith), add_zero, le_div_iff₀ hb,
      mul_comm, innerEdge_le_iff (by unfold span margin at *; linarith)]

/-- The profile at the value `bendSq (5 / 4) (1 / 2)` is one half. -/
theorem cover_bend_half : cover (bendSq (5 / 4) (1 / 2)) = 1 / 2 := by
  rw [cover_eq (bendSq_sq_lt (by norm_num) _), unbendSq_bendSq (by norm_num),
    Real.smoothTransition_half]
  norm_num

/-- The profile is less than one half exactly beyond `bendSq (5 / 4) (1 / 2)`. -/
theorem cover_lt_half_iff {r : ℝ} : cover r < 1 / 2 ↔ bendSq (5 / 4) (1 / 2) < r := by
  constructor
  · intro h
    by_contra hle
    have := antitone_cover (not_lt.1 hle)
    rw [cover_bend_half] at this
    exact h.not_ge this
  · intro h
    rcases le_or_gt 1 r with h1 | h1
    · rw [cover_eq_zero h1]
      norm_num
    have h0 : 0 < r := lt_of_le_of_lt (by linarith [bend_half_mem.1]) h
    have hr : r ^ 2 < (5 / 4) ^ 2 := by nlinarith
    rw [← bendSq_unbendSq (by norm_num) hr] at h
    rw [cover_eq hr]
    linarith [Real.half_lt_smoothTransition
      ((strictMono_bendSq (by norm_num : (1 : ℝ) < 5 / 4)).lt_iff_lt.1 h)]

/-- The profile of a tunnel at a point of the line is less than one half exactly when the point
is more than two radii away from the chord. -/
theorem cover_line_lt_half_iff {x : ℝ} (i : Fin t) :
    cover ((x - gap t i) ^ 2 / widthSq t + 0 / heightSq t) < 1 / 2 ↔
      2 * rad t < |x - gap t i| := by
  have hβ : 0 < bendSq (5 / 4) (1 / 2) := lt_of_lt_of_le (by norm_num) bend_half_mem.1
  rw [cover_lt_half_iff, zero_div, add_zero, lt_div_iff₀ (widthSq_pos t),
    show bendSq (5 / 4) (1 / 2) * widthSq t = (2 * rad t) ^ 2 by
      unfold widthSq; field_simp,
    ← sq_abs (x - gap t i)]
  exact pow_lt_pow_iff_left₀ (mul_nonneg zero_le_two (rad_pos t).le) (abs_nonneg _) two_ne_zero

/-- The edge is positive exactly over the holes. -/
theorem innerEdge_pos_iff {x : ℝ} :
    0 < innerEdge t x ↔ ∃ j, |x - centre t j| < rad t := by
  rw [← hole_iff]
  constructor
  · intro h
    have hx : |x| < inner t := by
      refine abs_lt_of_sq_lt_sq ?_ (inner_pos t).le
      exact sub_pos.1 (h.trans_le (innerEdge_le t x))
    refine ⟨hx, fun i => (cover_line_lt_half_iff i).1 ?_⟩
    have hw : 0 < lineLevel t x := by
      by_contra hw
      have hspan : 0 < span t x := by
        have : x ^ 2 < inner t ^ 2 := by linarith [innerEdge_le t x]
        unfold span
        nlinarith [inner_lt_one t, inner_pos t]
      have h2 : drop t x * bendSq (reach t) (lineLevel t x) ≤ 0 * (span t x - 0) := by
        rw [zero_mul]
        refine mul_nonpos_of_nonneg_of_nonpos (drop_pos hx).le ?_
        rw [← bendSq_zero (reach t)]
        exact (strictMono_bendSq (one_lt_reach t)).monotone (not_lt.1 hw)
      exact absurd ((innerEdge_le_iff (le_trans (by norm_num) hspan.le)).2 h2) (not_le.2 h)
    by_cases hi : cover ((x - gap t i) ^ 2 / widthSq t + 0 / heightSq t) = 0
    · rw [hi]
      norm_num
    · rw [lineLevel, coverSum_eq le_rfl hi] at hw
      linarith
  · rintro ⟨hx, hgap⟩
    have hw : 0 < lineLevel t x := by
      by_cases h : coverSum t x 0 = 0
      · rw [lineLevel, h]
        norm_num
      · obtain ⟨i, hi⟩ := exists_of_coverSum_ne_zero h
        have := (cover_line_lt_half_iff i).2 (hgap i)
        rw [lineLevel, coverSum_eq le_rfl hi]
        linarith
    have h2 : 0 < drop t x * bendSq (reach t) (lineLevel t x) :=
      mul_pos (drop_pos hx) (by
        rw [← bendSq_zero (reach t)]
        exact strictMono_bendSq (one_lt_reach t) hw)
    by_contra hle
    have hspan : 0 ≤ span t x := by
      have : x ^ 2 < inner t ^ 2 := by
        rw [← sq_abs x]
        exact pow_lt_pow_left₀ hx (abs_nonneg x) two_ne_zero
      unfold span
      nlinarith [inner_lt_one t, inner_pos t]
    have := (innerEdge_le_iff (le_trans (by norm_num) hspan)).1 (not_lt.1 hle)
    linarith

/-- Near a point of the line at an end of a chord, the derivative of the level does not vanish. -/
theorem exists_hasDerivAt_lineLevel {x : ℝ} (h : lineLevel t x = 0) :
    ∃ d ≠ 0, HasDerivAt (lineLevel t) d x := by
  have hne : coverSum t x 0 ≠ 0 := fun h0 => by rw [lineLevel, h0] at h; norm_num at h
  obtain ⟨i, hi⟩ := exists_of_coverSum_ne_zero hne
  set φ : ℝ → ℝ := fun x => (x - gap t i) ^ 2 / widthSq t + 0 / heightSq t
  have hhalf : cover (φ x) = 1 / 2 := by
    have := coverSum_eq le_rfl hi
    simp only [lineLevel, this] at h
    linarith
  have hφ : HasDerivAt φ (2 * (x - gap t i) / widthSq t) x := by
    refine (((((hasDerivAt_id x).sub_const (gap t i)).pow 2).div_const _).add_const
      _).congr_deriv ?_
    simp
  have hloc : lineLevel t =ᶠ[𝓝 x] fun x => 1 - 2 * cover (φ x) := by
    filter_upwards [(contDiff_cover.continuous.continuousAt.comp
      hφ.continuousAt).eventually_ne hi] with y hy
    rw [lineLevel, coverSum_eq le_rfl hy]
  have h0 : 0 < φ x := not_le.1 fun h0 => by rw [cover_eq_one h0] at hhalf; norm_num at hhalf
  have h1 : φ x < 1 := not_le.1 fun h1 => hi (cover_eq_zero h1)
  have hxg : x - gap t i ≠ 0 := fun h2 => by simp [φ, h2] at h0
  refine ⟨-2 * (deriv cover (φ x) * (2 * (x - gap t i) / widthSq t)), ?_, ?_⟩
  · exact mul_ne_zero (by norm_num) (mul_ne_zero (deriv_cover_neg h0 h1).ne
      (div_ne_zero (mul_ne_zero two_ne_zero hxg) (widthSq_pos t).ne'))
  · exact (((((contDiff_cover.differentiable (by simp)) _).hasDerivAt.comp x hφ).const_mul
      (2 : ℝ)).const_sub 1).congr_of_eventuallyEq hloc |>.congr_deriv (by ring)

/-- Points of the axis at the inner circle feel no tunnel. -/
theorem eventually_coverSum_eq_zero {x : ℝ} (h : 1 - 3 * rad t < |x|) :
    ∀ᶠ y in 𝓝 x, coverSum t y 0 = 0 := by
  filter_upwards [continuous_abs.continuousAt.eventually (eventually_gt_nhds h)] with y hy
  by_contra hne
  exact absurd (abs_le_of_coverSum_ne_zero le_rfl hne).1 (not_le.2 hy)

/-- A point of the axis where the drop times the level vanishes is an end of a hole. -/
theorem lineLevel_eq_zero_of_innerEdge {x : ℝ} (h : innerEdge t x = 0)
    (hx : |x| ≤ 1 - 3 * rad t) : lineLevel t x = 0 := by
  have hxi : |x| < inner t := hx.trans_lt (by unfold inner; linarith [rad_pos t])
  have hx2 : x ^ 2 < inner t ^ 2 := by
    rw [← sq_abs x]
    exact pow_lt_pow_left₀ hxi (abs_nonneg x) two_ne_zero
  have hspan : 0 ≤ span t x := by
    unfold span
    nlinarith [inner_lt_one t, inner_pos t]
  have hD := (pow_pos (margin_pos t) 2).le.trans (margin_sq_le t x)
  have h1 : √(span t x ^ 2 - 4 * drop t x * bendSq (reach t) (lineLevel t x)) = span t x := by
    unfold innerEdge at h
    linarith
  have h2 := Real.sq_sqrt hD
  rw [h1] at h2
  have h3 : bendSq (reach t) (lineLevel t x) = 0 := by
    have : drop t x * bendSq (reach t) (lineLevel t x) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left (drop_pos hxi).ne'
  exact (strictMono_bendSq (one_lt_reach t)).injective (h3.trans (bendSq_zero _).symm)

/-- The edge has regular zeros. -/
theorem fderiv_innerEdge_ne_zero {x : ℝ} (h : innerEdge t x = 0) :
    fderiv ℝ (innerEdge t) x ≠ 0 := by
  have key : deriv (innerEdge t) x ≠ 0 := by
    rcases lt_or_ge (1 - 3 * rad t) |x| with hx | hx
    · have hloc : innerEdge t =ᶠ[𝓝 x] fun y => inner t ^ 2 - y ^ 2 :=
        (eventually_coverSum_eq_zero hx).mono fun y hy => innerEdge_eq hy
      have hx0 : x ≠ 0 := by
        rintro rfl
        rw [hloc.self_of_nhds] at h
        simp at h
        exact (inner_pos t).ne' h
      rw [hloc.deriv_eq, ((hasDerivAt_pow 2 x).const_sub _).deriv]
      simpa using hx0
    · have hw := lineLevel_eq_zero_of_innerEdge h hx
      obtain ⟨d, hd, hwd⟩ := exists_hasDerivAt_lineLevel hw
      have hxi : |x| < inner t := hx.trans_lt (by unfold inner; linarith [rad_pos t])
      have hx2 : x ^ 2 < inner t ^ 2 := by
        rw [← sq_abs x]
        exact pow_lt_pow_left₀ hxi (abs_nonneg x) two_ne_zero
      have hspan : 0 < span t x := by
        unfold span
        nlinarith [inner_lt_one t, inner_pos t]
      have hc : HasDerivAt (span t) (-(2 * (2 * x))) x :=
        (((hasDerivAt_pow 2 x).const_mul 2).const_sub _).congr_deriv (by norm_num)
      have hP : HasDerivAt (drop t) _ x :=
        ((hasDerivAt_pow 2 x).const_sub 1).mul ((hasDerivAt_pow 2 x).const_sub (inner t ^ 2))
      have hω : HasDerivAt (fun y => bendSq (reach t) (lineLevel t y))
          (deriv (bendSq (reach t)) 0 * d) x := by
        have h1 := ((contDiff_bendSq (one_lt_reach t)).differentiable (by simp) (lineLevel t x))
        have h2 := h1.hasDerivAt.comp x hwd
        rwa [hw] at h2
      have hD := (hc.pow 2).sub ((hP.const_mul 4).mul hω)
      have hDx : span t x ^ 2 - 4 * drop t x * bendSq (reach t) (lineLevel t x) = span t x ^ 2 := by
        simp [hw]
      have hE : HasDerivAt (innerEdge t) _ x := (hc.sub (hD.sqrt (by
        simp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
        rw [hDx]
        positivity))).div_const 2
      rw [hE.deriv]
      simp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, hw, bendSq_zero, mul_zero, zero_add,
        sub_zero, Real.sqrt_sq hspan.le, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      intro h0
      field_simp at h0
      have : drop t x * (deriv (bendSq (reach t)) 0 * d) = 0 := by linarith
      exact mul_ne_zero (drop_pos hxi).ne'
        (mul_ne_zero (deriv_bendSq_pos (one_lt_reach t) 0).ne' hd) this
  intro h0
  exact key (by rw [← fderiv_apply_one_eq_deriv, h0]; rfl)

/-- **The planar domain has regular boundary.** -/
theorem fderiv_refPlane_ne_zero {p : ℝ × ℝ} (h : refPlane t p = 0) :
    fderiv ℝ (refPlane t) p ≠ 0 := by
  obtain ⟨x, y⟩ := p
  have hd : DifferentiableAt ℝ (refPlane t) (x, y) :=
    (contDiff_refPlane t).differentiable (by simp) _
  intro h0
  have hline : ∀ γ : ℝ → ℝ × ℝ, ∀ γ' : ℝ × ℝ, ∀ s : ℝ, γ s = (x, y) → HasDerivAt γ γ' s →
      HasDerivAt (fun r => refPlane t (γ r)) 0 s := fun γ γ' s hs hγ => by
    have h1 : HasFDerivAt (refPlane t) (0 : ℝ × ℝ →L[ℝ] ℝ) (γ s) := by
      rw [hs, ← h0]
      exact hd.hasFDerivAt
    exact (h1.comp_hasDerivAt s hγ).congr_deriv rfl
  have hm := margin_pos t
  have hv1 : x ^ 2 + y ^ 2 ≤ 1 := not_lt.1 fun hlt =>
    absurd h (refPlane_neg (p := (x, y)) hlt).ne
  rcases hv1.eq_or_lt with hv | hv
  · -- the outer circle, along the radius
    have hin : inner t ^ 2 + margin t / 2 < 1 := by unfold margin at hm ⊢; linarith
    have hγ : HasDerivAt (fun r : ℝ => (r * x, r * y)) (x, y) (1 : ℝ) := by
      exact (HasDerivAt.prodMk ((hasDerivAt_id' (1 : ℝ)).mul_const x)
        ((hasDerivAt_id' (1 : ℝ)).mul_const y)).congr_deriv (by simp)
    have h1 := hline _ _ 1 (by simp) hγ
    have hloc : (fun r : ℝ => refPlane t (r * x, r * y) * base t (r * x)) =ᶠ[𝓝 1]
        fun r => (1 - r ^ 2) * (r ^ 2 - inner t ^ 2) := by
      have hc : ContinuousAt (fun r : ℝ => (r * x) ^ 2 + (r * y) ^ 2) 1 := by fun_prop
      filter_upwards [hc.eventually (eventually_ge_nhds
        (show inner t ^ 2 + margin t / 2 < (1 * x) ^ 2 + (1 * y) ^ 2 by simp; linarith))] with r hr
      rw [refPlane_eq (p := (r * x, r * y)) hr, div_mul_cancel₀ _ (base_pos t _).ne']
      simp only [torusFn]
      linear_combination (-(r ^ 4) * (x ^ 2 + y ^ 2 + 1) + r ^ 2 * (1 + inner t ^ 2)) * hv
    have hb : DifferentiableAt ℝ (fun r : ℝ => base t (r * x)) 1 := by
      have hbd : Differentiable ℝ (base t) := by
        have hcX : ContDiff ℝ ∞ (cutX t) := contDiff_const.sub
          (Real.smoothTransition.contDiff.comp
            (((contDiff_id.pow 2).sub contDiff_const).div_const _))
        exact ((hcX.mul ((contDiff_const.sub (contDiff_id.pow 2)).mul
          (contDiff_const.sub (contDiff_id.pow 2)))).add
            (contDiff_const.sub hcX)).differentiable (by simp)
      exact (hbd _).comp 1 (differentiableAt_id.mul_const x)
    have h2 := (h1.mul hb.hasDerivAt).congr_of_eventuallyEq hloc.symm
    have h3 := ((hasDerivAt_pow 2 (1 : ℝ)).const_sub 1).mul
      ((hasDerivAt_pow 2 (1 : ℝ)).sub_const (inner t ^ 2))
    have := h2.unique h3
    simp [h] at this
    unfold margin at hm
    linarith
  · -- the inner boundary
    have hv' : x ^ 2 + y ^ 2 ≤ inner t ^ 2 := not_lt.1 fun hlt =>
      absurd h (refPlane_pos_of_inner_lt (p := (x, y)) hlt hv).ne'
    have hlt4 : x ^ 2 + y ^ 2 < inner t ^ 2 + margin t / 4 := by linarith
    rcases ne_or_eq y 0 with hy | hy
    · have h1 := hline (fun r => (x, r)) (0, 1) y rfl
        ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))
      have hloc : (fun r => refPlane t (x, r)) =ᶠ[𝓝 y] fun r =>
          (torusFn t x (r ^ 2) + base t x + Real.smoothTransition (-2 * lineLevel t x - 1)) /
            base t x - bendSq (reach t) (lineLevel t x) := by
        have hc : ContinuousAt (fun r : ℝ => x ^ 2 + r ^ 2) y := by fun_prop
        filter_upwards [hc.eventually (eventually_le_nhds hlt4)] with r hr
        exact refPlane_eq_inner (p := (x, r)) hr
      have h2 : HasDerivAt (fun r => torusFn t x (r ^ 2))
          (2 * y * (1 + inner t ^ 2 - 2 * (x ^ 2 + y ^ 2))) y := by
        refine ((((hasDerivAt_pow 2 y).const_add (x ^ 2)).const_sub 1).mul
          (((hasDerivAt_pow 2 y).const_add (x ^ 2)).sub_const _)).congr_deriv ?_
        push_cast
        ring
      have h3 := h1.unique ((((((h2.add_const (base t x)).add_const
        (Real.smoothTransition (-2 * lineLevel t x - 1))).div_const _).sub_const
        _)).congr_of_eventuallyEq hloc)
      have hne : 1 + inner t ^ 2 - 2 * (x ^ 2 + y ^ 2) ≠ 0 := by
        unfold margin at hm
        intro h4
        linarith
      exact absurd h3.symm (div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hy) hne)
        (base_pos t x).ne')
    subst hy
    have hedge : innerEdge t x = 0 := by
      have hle := (refPlane_nonneg_iff (p := (x, 0)) hv1).1 h.ge
      refine le_antisymm (by simpa using hle) (not_lt.1 fun hlt => ?_)
      rcases lt_or_ge (lineLevel t x) 0 with hw | hw
      · have hne : coverSum t x 0 ≠ 0 := fun h5 => by rw [lineLevel, h5] at hw; linarith
        have hx := (abs_le_of_coverSum_ne_zero le_rfl hne).1
        have h6 := refPlane_eq_inner (t := t) (p := (x, (0 : ℝ))) hlt4.le
        simp only [h] at h6
        have hω : bendSq (reach t) (lineLevel t x) < 0 := by
          rw [← bendSq_zero (reach t)]
          exact strictMono_bendSq (one_lt_reach t) hw
        have : 0 ≤ (torusFn t x (0 ^ 2) + base t x +
            Real.smoothTransition (-2 * lineLevel t x - 1)) / base t x := by
          refine div_nonneg (add_nonneg ?_ (Real.smoothTransition.nonneg _)) (base_pos t x).le
          rw [base_eq_drop hx, torusFn_add_drop]
          simp
        linarith
      · by_cases hq : coverSum t x 0 = 0
        · rw [innerEdge_eq hq] at hlt
          have h6 := refPlane_eq_inner (t := t) (p := (x, (0 : ℝ))) hlt4.le
          simp only [h, lineLevel, hq, mul_zero, sub_zero, bendSq_one (one_lt_reach t)] at h6
          rw [Real.smoothTransition.zero_of_nonpos (by norm_num), add_zero, eq_comm,
            sub_eq_zero, div_eq_one_iff_eq (base_pos t x).ne', add_eq_right, torusFn] at h6
          rcases mul_eq_zero.1 h6 with h7 | h7 <;> linarith [sq_nonneg x]
        · have hx := (abs_le_of_coverSum_ne_zero le_rfl hq).1
          have h6 := refPlane_eq_inner (t := t) (p := (x, (0 : ℝ))) hlt4.le
          simp only [h] at h6
          rw [base_eq_drop hx, torusFn_add_drop, Real.smoothTransition.zero_of_nonpos
            (by linarith)] at h6
          simp at h6
          have h8 := (strictMono_bendSq (one_lt_reach t)).injective
            (h6.trans (bendSq_zero _).symm)
          have hspan : 0 ≤ span t x := by
            unfold span
            unfold margin at hm
            linarith
          rw [innerEdge, h8, bendSq_zero, mul_zero, sub_zero, Real.sqrt_sq hspan] at hlt
          linarith
    -- along the axis
    have h1 := hline (fun r => (r, 0)) (1, 0) x rfl
      ((hasDerivAt_id x).prodMk (hasDerivAt_const x (0 : ℝ)))
    have hc : ContinuousAt (fun r : ℝ => r ^ 2 + (0 : ℝ) ^ 2) x := by fun_prop
    have hloc4 : ∀ᶠ r in 𝓝 x, r ^ 2 + (0 : ℝ) ^ 2 ≤ inner t ^ 2 + margin t / 4 :=
      hc.eventually (eventually_le_nhds hlt4)
    rcases lt_or_ge (1 - 3 * rad t) |x| with hx | hx
    · have hev := eventually_coverSum_eq_zero (t := t) hx
      have hb : DifferentiableAt ℝ (base t) x := by
        have hcX : ContDiff ℝ ∞ (cutX t) := contDiff_const.sub
          (Real.smoothTransition.contDiff.comp
            (((contDiff_id.pow 2).sub contDiff_const).div_const _))
        exact ((hcX.mul ((contDiff_const.sub (contDiff_id.pow 2)).mul
          (contDiff_const.sub (contDiff_id.pow 2)))).add
            (contDiff_const.sub hcX)).differentiable (by simp) x
      have hloc : (fun r => refPlane t (r, 0) * base t r) =ᶠ[𝓝 x]
          fun r => (1 - r ^ 2) * (r ^ 2 - inner t ^ 2) := by
        filter_upwards [hev, hloc4] with r hr hr4
        rw [refPlane_eq_inner (p := (r, (0 : ℝ))) hr4]
        simp only [lineLevel, hr, mul_zero, sub_zero, bendSq_one (one_lt_reach t)]
        rw [Real.smoothTransition.zero_of_nonpos (by norm_num), add_zero, sub_mul,
          div_mul_cancel₀ _ (base_pos t r).ne']
        simp [torusFn]
      have h2 := (h1.mul hb.hasDerivAt).congr_of_eventuallyEq hloc.symm
      have h3 := h2.unique (((hasDerivAt_pow 2 x).const_sub 1).mul
        ((hasDerivAt_pow 2 x).sub_const (inner t ^ 2)))
      rw [innerEdge_eq hev.self_of_nhds] at hedge
      have hx2 : x ^ 2 = inner t ^ 2 := by linarith
      rw [h] at h3
      simp [hx2] at h3
      rcases h3 with h3 | h3
      · unfold margin at hm
        linarith
      · rw [h3] at hx2
        nlinarith [inner_pos t]
    · have hw := lineLevel_eq_zero_of_innerEdge hedge hx
      obtain ⟨d, hdne, hwd⟩ := exists_hasDerivAt_lineLevel hw
      have hne : ∀ᶠ r in 𝓝 x, coverSum t r 0 ≠ 0 := by
        filter_upwards [hwd.continuousAt.eventually (eventually_lt_nhds
          (show lineLevel t x < 1 by rw [hw]; exact one_pos))] with r hr h5
        rw [lineLevel, h5] at hr
        linarith
      have hloc : (fun r => refPlane t (r, 0)) =ᶠ[𝓝 x]
          fun r => -bendSq (reach t) (lineLevel t r) := by
        filter_upwards [hne, hloc4, hwd.continuousAt.eventually (eventually_gt_nhds
          (show -(1 / 2 : ℝ) < lineLevel t x by rw [hw]; norm_num))] with r hr hr4 hr5
        rw [refPlane_eq_inner (p := (r, (0 : ℝ))) hr4,
          base_eq_drop (abs_le_of_coverSum_ne_zero le_rfl hr).1, torusFn_add_drop,
          Real.smoothTransition.zero_of_nonpos (by linarith)]
        simp
      have h2 : HasDerivAt (fun r => -bendSq (reach t) (lineLevel t r))
          (-(deriv (bendSq (reach t)) (lineLevel t x) * d)) x :=
        (((contDiff_bendSq (one_lt_reach t)).differentiable (by simp) _).hasDerivAt.comp x hwd).neg
      exact absurd (h1.unique (h2.congr_of_eventuallyEq hloc)).symm
        (neg_ne_zero.2 (mul_ne_zero (deriv_bendSq_pos (one_lt_reach t) _).ne' hdne))

/-! ### The holes -/

/-- The bump about a centre. -/
def holeBump (t : ℕ) (j : Fin (t + 1)) (x : ℝ) : ℝ :=
  1 - Real.smoothTransition (((x - centre t j) ^ 2 - 2 * rad t ^ 2) / (4 * rad t ^ 2))

/-- A smooth function which is `r² - (x - c)²` near the holes and negative elsewhere. -/
def holeEdge (t : ℕ) (x : ℝ) : ℝ :=
  ∑ j, holeBump t j x * (rad t ^ 2 - (x - centre t j) ^ 2 + 1) - 1

/-- The function of the holes is smooth. -/
theorem contDiff_holeEdge (t : ℕ) : ContDiff ℝ ∞ (holeEdge t) :=
  (ContDiff.sum fun _ _ => (contDiff_const.sub (Real.smoothTransition.contDiff.comp
    ((((contDiff_id.sub contDiff_const).pow 2).sub contDiff_const).div_const _))).mul
      ((contDiff_const.sub ((contDiff_id.sub contDiff_const).pow 2)).add contDiff_const)).sub
    contDiff_const

/-- Where a bump is felt the others are not. -/
theorem holeBump_eq_zero {x : ℝ} {j : Fin (t + 1)} (h : (x - centre t j) ^ 2 < 6 * rad t ^ 2)
    {k : Fin (t + 1)} (hk : k ≠ j) : holeBump t k x = 0 := by
  have hr := rad_pos t
  have h1 : |x - centre t j| < 3 * rad t := abs_lt_of_sq_lt_sq (by nlinarith) (by linarith)
  have h2 := le_abs_centre_sub hk
  have h3 := abs_sub_le (centre t k) x (centre t j)
  rw [abs_sub_comm (centre t k) x] at h3
  have h5 : (3 * rad t) ^ 2 ≤ (x - centre t k) ^ 2 := by
    rw [← sq_abs (x - centre t k)]
    exact pow_le_pow_left₀ (mul_nonneg (by norm_num) hr.le) (by linarith) 2
  rw [holeBump, Real.smoothTransition.one_of_one_le, sub_self]
  rw [one_le_div (by positivity)]
  nlinarith

/-- Near a hole the function is `r² - (x - c)²`. -/
theorem holeEdge_eq {x : ℝ} {j : Fin (t + 1)} (h : (x - centre t j) ^ 2 ≤ 2 * rad t ^ 2) :
    holeEdge t x = rad t ^ 2 - (x - centre t j) ^ 2 := by
  have hr := rad_pos t
  rw [holeEdge, Finset.sum_eq_single j (fun k _ hk => by
    rw [holeBump_eq_zero (j := j) (by nlinarith) hk, zero_mul])
    (fun h => absurd (Finset.mem_univ j) h)]
  rw [holeBump, Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))]
  ring

/-- Away from the holes the function is negative. -/
theorem holeEdge_neg {x : ℝ} (h : ∀ j, 2 * rad t ^ 2 < (x - centre t j) ^ 2) :
    holeEdge t x < 0 := by
  have hr := rad_pos t
  by_cases hne : ∃ j, holeBump t j x ≠ 0
  · obtain ⟨j, hj⟩ := hne
    have hlt : (x - centre t j) ^ 2 < 6 * rad t ^ 2 := not_le.1 fun hle => hj (by
      rw [holeBump, Real.smoothTransition.one_of_one_le, sub_self]
      rw [one_le_div (by positivity)]
      linarith)
    rw [holeEdge, Finset.sum_eq_single j (fun k _ hk => by
      rw [holeBump_eq_zero hlt hk, zero_mul]) (fun h => absurd (Finset.mem_univ j) h)]
    have hv : rad t ^ 2 - (x - centre t j) ^ 2 < 0 := by nlinarith [h j]
    have h1 := Real.smoothTransition.nonneg
      (((x - centre t j) ^ 2 - 2 * rad t ^ 2) / (4 * rad t ^ 2))
    have h2 := Real.smoothTransition.le_one
      (((x - centre t j) ^ 2 - 2 * rad t ^ 2) / (4 * rad t ^ 2))
    unfold holeBump
    rcases le_or_gt 0 (rad t ^ 2 - (x - centre t j) ^ 2 + 1) with h3 | h3
    · nlinarith
    · nlinarith
  · simp only [not_exists, not_not] at hne
    simp [holeEdge, hne]

/-- A closed hole is where the function is nonnegative. -/
theorem exists_of_holeEdge_nonneg {x : ℝ} (h : 0 ≤ holeEdge t x) :
    ∃ j, (x - centre t j) ^ 2 ≤ rad t ^ 2 ∧
      holeEdge t x = rad t ^ 2 - (x - centre t j) ^ 2 := by
  by_contra hne
  simp only [not_exists, not_and] at hne
  by_cases hex : ∃ j, (x - centre t j) ^ 2 ≤ 2 * rad t ^ 2
  · obtain ⟨j, hj⟩ := hex
    have he := holeEdge_eq hj
    exact hne j (sub_nonneg.1 (h.trans he.le)) he
  · simp only [not_exists, not_le] at hex
    exact absurd h (not_le.2 (holeEdge_neg hex))

/-- The function of the holes is positive exactly over the holes. -/
theorem holeEdge_pos_iff {x : ℝ} : 0 < holeEdge t x ↔ ∃ j, |x - centre t j| < rad t := by
  constructor
  · intro h
    obtain ⟨j, -, hj⟩ := exists_of_holeEdge_nonneg h.le
    exact ⟨j, abs_lt_of_sq_lt_sq (sub_pos.1 (h.trans_le hj.le)) (rad_pos t).le⟩
  · rintro ⟨j, hj⟩
    have h2 : (x - centre t j) ^ 2 < rad t ^ 2 := by
      rw [← sq_abs (x - centre t j)]
      exact pow_lt_pow_left₀ hj (abs_nonneg _) two_ne_zero
    rw [holeEdge_eq ((le_add_of_le_of_nonneg h2.le (sq_nonneg _)).trans_eq (two_mul _).symm)]
    linarith

/-- The function of the holes has regular zeros. -/
theorem fderiv_holeEdge_ne_zero {x : ℝ} (h : holeEdge t x = 0) :
    fderiv ℝ (holeEdge t) x ≠ 0 := by
  obtain ⟨j, -, hj⟩ := exists_of_holeEdge_nonneg h.ge
  have hr := rad_pos t
  have hx : (x - centre t j) ^ 2 = rad t ^ 2 := by linarith
  have hloc : holeEdge t =ᶠ[𝓝 x] fun y => rad t ^ 2 - (y - centre t j) ^ 2 := by
    have hc : ContinuousAt (fun y : ℝ => (y - centre t j) ^ 2) x := by fun_prop
    filter_upwards [hc.eventually (eventually_le_nhds
      (show (x - centre t j) ^ 2 < 2 * rad t ^ 2 by nlinarith))] with y hy
    exact holeEdge_eq hy
  intro h0
  have h1 : deriv (holeEdge t) x = 0 := by rw [← fderiv_apply_one_eq_deriv, h0]; rfl
  rw [hloc.deriv_eq, ((((hasDerivAt_id' x).sub_const (centre t j)).fun_pow 2).const_sub _).deriv]
    at h1
  simp at h1
  rw [h1] at hx
  nlinarith

/-- **The edge is a positive multiple of the function of the holes.** -/
theorem exists_holeEdge_eq_mul (t : ℕ) : ∃ q : ℝ → ℝ, ContDiff ℝ ∞ q ∧ (∀ x, 0 < q x) ∧
    ∀ x, holeEdge t x = q x * innerEdge t x := by
  have hpos : ∀ x, (0 < innerEdge t x ↔ 0 < holeEdge t x) := fun x => by
    rw [innerEdge_pos_iff, holeEdge_pos_iff]
  have hzero : ∀ x, innerEdge t x = 0 ↔ holeEdge t x = 0 := fun x => by
    constructor <;> intro h
    · refine neg_eq_zero.1 (eq_zero_of_neg_iff (f := fun y => -innerEdge t y) (g := fun y =>
        -holeEdge t y) (by simp [h]) ?_ (contDiff_holeEdge t).continuous.neg.continuousAt
        (Eventually.of_forall fun y => by simp only [neg_lt_zero, hpos]))
      simpa [fderiv_fun_neg] using fderiv_innerEdge_ne_zero h
    · refine neg_eq_zero.1 (eq_zero_of_neg_iff (f := fun y => -holeEdge t y) (g := fun y =>
        -innerEdge t y) (by simp [h]) ?_ (contDiff_innerEdge t).continuous.neg.continuousAt
        (Eventually.of_forall fun y => by simp only [neg_lt_zero, hpos]))
      simpa [fderiv_fun_neg] using fderiv_holeEdge_ne_zero h
  obtain ⟨q, hq, hqpos, hqe⟩ := DefiningQuotient.exists_contDiffOn_pos_mul isOpen_univ
    (contDiff_innerEdge t).contDiffOn (contDiff_holeEdge t).contDiffOn
    (fun x _ h => fderiv_innerEdge_ne_zero h) (fun x _ h => fderiv_holeEdge_ne_zero h)
    (fun x _ => by
      rw [lt_iff_not_ge, lt_iff_not_ge, le_iff_lt_or_eq, le_iff_lt_or_eq, hpos x,
        eq_comm, hzero x, eq_comm])
    (fun x _ => hzero x)
  exact ⟨q, contDiffOn_univ.1 hq, fun x => hqpos x trivial, fun x => hqe x trivial⟩

end Manifold3.TunnelFilling
