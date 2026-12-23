/-
The square model of the symmetric contraction: a sphere in `ℂ × ℂ` which is two parallel
discs in each of the regions of the two caps and the middle squares elsewhere.
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.Complex.Basic

/-!
# The square model of the symmetric contraction

The unit torus has coordinates the directions of `v` and of `u` and its normal coordinate is the
height `|u|² - |v|²` on the unit sphere of `ℂ × ℂ`; the cap on the first curve is the region of
positive height, with disc coordinate `v`, and the cap on the second one is the mirror image.  The
point `(a, b, c)` of the unit sphere of three-space goes to `u = cos θ a + i b`,
`v = sin θ a + i c`, where the angle `θ` depends on `(b, c)` alone.  It is chosen so that the
height vanishes on two squares around `(± 1, 0, 0)`, and wherever the height is above `2 ε` the
image is exactly `(i b, a + i c)`: two copies of the disc, over the directions `± i` of `u`.

## Main results

* `TopologicalFour.Contraction.height_trichotomy`: the three regions of the model sphere.
* `TopologicalFour.Contraction.height_eq_zero`: the squares lie in the torus.
* `TopologicalFour.Contraction.retract_model`: the model is embedded.
-/

open Real Set Filter Topology

noncomputable section

namespace TopologicalFour.Contraction

variable {ε : ℝ}

/-- The denominator of the ratio which controls the angle. -/
def denom (ε : ℝ) (p : ℝ × ℝ) : ℝ :=
  1 - p.1 ^ 2 - p.2 ^ 2 + ε * smoothTransition (4 * (p.1 ^ 2 + p.2 ^ 2) - 2)

/-- The ratio which controls the angle: on the squares it is the cosine of twice the angle which
gives height zero. -/
def ratio (ε : ℝ) (p : ℝ × ℝ) : ℝ := (p.2 ^ 2 - p.1 ^ 2) / denom ε p

/-- The cutoff which rounds the angle off before the ratio reaches `± 1`. -/
def rounding (ε k : ℝ) : ℝ :=
  smoothTransition ((k ^ 2 - (1 - ε) ^ 2) / ((1 - ε / 2) ^ 2 - (1 - ε) ^ 2))

/-- The angle as a function of the ratio. -/
def angle (ε k : ℝ) : ℝ :=
  (1 - rounding ε k) * (arccos k / 2) + rounding ε k * (if k < 0 then π / 2 else 0)

/-- The coordinate `u` of the model sphere. -/
def modelU (ε : ℝ) (x : ℝ × ℝ × ℝ) : ℂ := ⟨cos (angle ε (ratio ε x.2)) * x.1, x.2.1⟩

/-- The coordinate `v` of the model sphere. -/
def modelV (ε : ℝ) (x : ℝ × ℝ × ℝ) : ℂ := ⟨sin (angle ε (ratio ε x.2)) * x.1, x.2.2⟩

/-- The height of a point of the model sphere over the torus. -/
def height (ε : ℝ) (x : ℝ × ℝ × ℝ) : ℝ :=
  Complex.normSq (modelU ε x) - Complex.normSq (modelV ε x)

/-- A left inverse of the model. -/
def retract (ε : ℝ) (w : ℂ × ℂ) : ℝ × ℝ × ℝ :=
  (cos (angle ε (ratio ε (w.1.im, w.2.im))) * w.1.re +
    sin (angle ε (ratio ε (w.1.im, w.2.im))) * w.2.re, w.1.im, w.2.im)

/-- A function which vanishes exactly on the model. -/
def transversal (ε : ℝ) (w : ℂ × ℂ) : ℝ :=
  sin (angle ε (ratio ε (w.1.im, w.2.im))) * w.1.re -
    cos (angle ε (ratio ε (w.1.im, w.2.im))) * w.2.re

/-- The unit sphere in the coordinates of the model. -/
def unitSphere : Set (ℝ × ℝ × ℝ) := {x | x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2 = 1}

/-- The model lies in the unit sphere. -/
theorem normSq_modelU_add_modelV (x : ℝ × ℝ × ℝ) :
    Complex.normSq (modelU ε x) + Complex.normSq (modelV ε x) =
      x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2 := by
  simp only [Complex.normSq_apply, modelU, modelV]
  linear_combination (x.1 ^ 2) * sin_sq_add_cos_sq (angle ε (ratio ε x.2))

/-- The height in terms of the angle. -/
theorem height_eq (x : ℝ × ℝ × ℝ) :
    height ε x = x.1 ^ 2 * cos (2 * angle ε (ratio ε x.2)) + x.2.1 ^ 2 - x.2.2 ^ 2 := by
  simp only [height, Complex.normSq_apply, modelU, modelV, cos_two_mul]
  linear_combination -(x.1 ^ 2) * sin_sq_add_cos_sq (angle ε (ratio ε x.2))

/-- The model is embedded. -/
theorem retract_model (x : ℝ × ℝ × ℝ) : retract ε (modelU ε x, modelV ε x) = x := by
  simp only [retract, modelU, modelV, Prod.mk.eta]
  refine Prod.ext ?_ rfl
  linear_combination x.1 * sin_sq_add_cos_sq (angle ε (ratio ε x.2))

/-- The transversal function vanishes on the model. -/
theorem transversal_model (x : ℝ × ℝ × ℝ) : transversal ε (modelU ε x, modelV ε x) = 0 := by
  simp only [transversal, modelU, modelV, Prod.mk.eta]
  ring

/-- The denominator is positive on the unit sphere. -/
theorem denom_pos (hε : 0 < ε) {x : ℝ × ℝ × ℝ} (hx : x ∈ unitSphere) : 0 < denom ε x.2 := by
  simp only [unitSphere, mem_ofPred_eq] at hx
  unfold denom
  rcases le_or_gt (3 / 4) (x.2.1 ^ 2 + x.2.2 ^ 2) with h | h
  · rw [smoothTransition.one_of_one_le (by linarith)]
    nlinarith [sq_nonneg x.1]
  · nlinarith [smoothTransition.nonneg (4 * (x.2.1 ^ 2 + x.2.2 ^ 2) - 2)]

/-- The rounding vanishes for small ratios. -/
theorem rounding_eq_zero (hε : 0 < ε) (hε' : ε ≤ 1) {k : ℝ} (h : |k| ≤ 1 - ε) :
    rounding ε k = 0 := by
  refine smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_ (by nlinarith))
  nlinarith [abs_mul_abs_self k, abs_nonneg k]

/-- The rounding is one for ratios close to `± 1` and beyond. -/
theorem rounding_eq_one (hε : 0 < ε) (hε' : ε ≤ 1) {k : ℝ} (h : 1 - ε / 2 ≤ |k|) :
    rounding ε k = 1 := by
  refine smoothTransition.one_of_one_le ((one_le_div (by nlinarith)).2 ?_)
  nlinarith [abs_mul_abs_self k, abs_nonneg k]

/-- The angle on the squares. -/
theorem angle_of_abs_le (hε : 0 < ε) (hε' : ε ≤ 1) {k : ℝ} (h : |k| ≤ 1 - ε) :
    angle ε k = arccos k / 2 := by simp [angle, rounding_eq_zero hε hε' h]

/-- The angle in the first cap. -/
theorem angle_of_le (hε : 0 < ε) (hε' : ε ≤ 1) {k : ℝ} (h : k ≤ -(1 - ε / 2)) :
    angle ε k = π / 2 := by
  have hk : k < 0 := by linarith
  simp [angle, rounding_eq_one hε hε' (k := k) (by rw [abs_of_neg hk]; linarith), hk]

/-- The angle in the second cap. -/
theorem angle_of_ge (hε : 0 < ε) (hε' : ε ≤ 1) {k : ℝ} (h : 1 - ε / 2 ≤ k) :
    angle ε k = 0 := by
  have hk : ¬ k < 0 := by linarith
  simp [angle, rounding_eq_one hε hε' (k := k) (h.trans (le_abs_self k)), hk]

/-- The angle is smooth. -/
theorem contDiff_angle (hε : 0 < ε) (hε' : ε ≤ 1 / 2) {n : ℕ∞} : ContDiff ℝ n (angle ε) := by
  refine contDiff_iff_contDiffAt.2 fun k => ?_
  rcases lt_or_ge (1 - ε / 2) |k| with h | h
  · rcases le_total 0 k with hk | hk
    · refine contDiffAt_const (c := (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds (show 1 - ε / 2 < k by rwa [abs_of_nonneg hk] at h)] with y hy
      exact angle_of_ge hε (by linarith) hy.le
    · refine contDiffAt_const (c := π / 2).congr_of_eventuallyEq ?_
      filter_upwards [gt_mem_nhds (show k < -(1 - ε / 2) by
        rw [abs_of_nonpos hk] at h; linarith)] with y hy
      exact angle_of_le hε (by linarith) hy.le
  · have hk := abs_le.1 h
    have harc : ContDiffAt ℝ n arccos k :=
      contDiffAt_arccos (by linarith) (by linarith)
    have hr : ContDiffAt ℝ n (rounding ε) k :=
      (smoothTransition.contDiff.comp (((contDiff_id.pow 2).sub contDiff_const).div_const _)
        ).contDiffAt
    rcases le_or_gt |k| (1 / 4) with h0 | h0
    · refine (harc.div_const 2).congr_of_eventuallyEq ?_
      filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds
        (show |k| < 1 - ε by linarith))] with y hy
      exact angle_of_abs_le hε (by linarith) hy.le
    · have hif : ContDiffAt ℝ n (fun y : ℝ => if y < 0 then π / 2 else 0) k := by
        rcases lt_or_ge k 0 with hk0 | hk0
        · exact contDiffAt_const.congr_of_eventuallyEq
            ((gt_mem_nhds hk0).mono fun y hy => if_pos hy)
        · have : 0 < k := by rw [abs_of_nonneg hk0] at h0; linarith
          exact contDiffAt_const.congr_of_eventuallyEq
            ((lt_mem_nhds this).mono fun y hy => if_neg (not_lt.2 hy.le))
      exact ((contDiffAt_const.sub hr).mul (harc.div_const 2)).add (hr.mul hif)

/-- The rounded cosine stays within `ε` of the ratio. -/
theorem abs_cos_angle_sub_le (hε : 0 < ε) (hε' : ε ≤ 1 / 2) {k : ℝ} (h : |k| ≤ 1) :
    |cos (2 * angle ε k) - k| ≤ ε := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  rcases le_or_gt |k| (1 - ε) with h0 | h0
  · rw [angle_of_abs_le hε (by linarith) h0, mul_div_cancel₀ _ two_ne_zero, cos_arccos h1 h2]
    simpa using hε.le
  have hr0 := smoothTransition.nonneg ((k ^ 2 - (1 - ε) ^ 2) / ((1 - ε / 2) ^ 2 - (1 - ε) ^ 2))
  have hr1 := smoothTransition.le_one ((k ^ 2 - (1 - ε) ^ 2) / ((1 - ε / 2) ^ 2 - (1 - ε) ^ 2))
  have ha0 := arccos_nonneg k
  have ha1 := arccos_le_pi k
  have hc := cos_arccos h1 h2
  by_cases hk : k < 0
  · have e : 2 * angle ε k = arccos k + rounding ε k * (π - arccos k) := by
      simp only [angle, if_pos hk]; ring
    have hle : arccos k ≤ 2 * angle ε k := by
      rw [e]; exact le_add_of_nonneg_right (mul_nonneg hr0 (by linarith))
    have hup : 2 * angle ε k ≤ π := by
      rw [e]; nlinarith [mul_le_mul_of_nonneg_right hr1 (show 0 ≤ π - arccos k by linarith),
        show rounding ε k = smoothTransition ((k ^ 2 - (1 - ε) ^ 2) /
          ((1 - ε / 2) ^ 2 - (1 - ε) ^ 2)) from rfl]
    have := cos_le_cos_of_nonneg_of_le_pi ha0 hup hle
    rw [abs_of_neg hk] at h0
    rw [abs_le]
    constructor <;> linarith [neg_one_le_cos (2 * angle ε k)]
  · have e : 2 * angle ε k = (1 - rounding ε k) * arccos k := by
      simp only [angle, if_neg hk]; ring
    have hlo : 0 ≤ 2 * angle ε k := by
      rw [e]; exact mul_nonneg (sub_nonneg.2 hr1) ha0
    have hle : 2 * angle ε k ≤ arccos k := by
      rw [e]; exact mul_le_of_le_one_left ha0 (sub_le_self _ hr0)
    have := cos_le_cos_of_nonneg_of_le_pi hlo ha1 hle
    rw [abs_of_nonneg (not_lt.1 hk)] at h0
    rw [abs_le]
    constructor <;> linarith [cos_le_one (2 * angle ε k)]

/-- In the region of the first cap the model is two parallel discs. -/
theorem model_of_ratio_le (hε : 0 < ε) (hε' : ε ≤ 1) {x : ℝ × ℝ × ℝ}
    (h : ratio ε x.2 ≤ -(1 - ε / 2)) :
    modelU ε x = ⟨0, x.2.1⟩ ∧ modelV ε x = ⟨x.1, x.2.2⟩ := by
  simp [modelU, modelV, angle_of_le hε hε' h]

/-- In the region of the second cap the model is two parallel discs. -/
theorem model_of_ratio_ge (hε : 0 < ε) (hε' : ε ≤ 1) {x : ℝ × ℝ × ℝ}
    (h : 1 - ε / 2 ≤ ratio ε x.2) :
    modelU ε x = ⟨x.1, x.2.1⟩ ∧ modelV ε x = ⟨0, x.2.2⟩ := by
  simp [modelU, modelV, angle_of_ge hε hε' h]

/-- **The three regions.**  Outside the thin slab of heights `|·| ≤ 2 ε` the model is in one of
the regions of the caps, with ratio beyond `± 1`. -/
theorem height_trichotomy (hε : 0 < ε) (hε' : ε ≤ 1 / 2) {x : ℝ × ℝ × ℝ} (hx : x ∈ unitSphere) :
    |height ε x| ≤ 2 * ε ∨ (ratio ε x.2 < -1 ∧ 0 < height ε x) ∨
      (1 < ratio ε x.2 ∧ height ε x < 0) := by
  have hd := denom_pos hε hx
  have he0 := smoothTransition.nonneg (4 * (x.2.1 ^ 2 + x.2.2 ^ 2) - 2)
  have he1 := smoothTransition.le_one (4 * (x.2.1 ^ 2 + x.2.2 ^ 2) - 2)
  set e := smoothTransition (4 * (x.2.1 ^ 2 + x.2.2 ^ 2) - 2)
  have hsum : x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2 = 1 := hx
  have hden : denom ε x.2 = x.1 ^ 2 + ε * e := by
    simp only [denom, e]; linarith
  have hk : ratio ε x.2 * denom ε x.2 = x.2.2 ^ 2 - x.2.1 ^ 2 := div_mul_cancel₀ _ hd.ne'
  rcases le_or_gt |ratio ε x.2| 1 with h | h
  · refine Or.inl ?_
    have h1 := abs_le.1 (abs_cos_angle_sub_le hε hε' h)
    have h2 := abs_le.1 h
    rw [hden] at hk
    have ha : x.1 ^ 2 ≤ 1 := by nlinarith
    rw [height_eq, abs_le]
    constructor <;> nlinarith [sq_nonneg x.1, mul_nonneg hε.le he0]
  rcases lt_abs.1 h with h | h
  · refine Or.inr (Or.inr ⟨h, ?_⟩)
    rw [hden] at hk
    rw [height_eq, angle_of_ge hε (by linarith) (by linarith), mul_zero, cos_zero]
    nlinarith [sq_nonneg x.1, mul_nonneg hε.le he0]
  · refine Or.inr (Or.inl ⟨by linarith, ?_⟩)
    rw [hden] at hk
    rw [height_eq, angle_of_le hε (by linarith) (by linarith),
      show 2 * (π / 2) = π by ring, cos_pi]
    nlinarith [sq_nonneg x.1, mul_nonneg hε.le he0]

/-- Above the slab the model is two parallel copies of the first disc. -/
theorem model_of_height_gt (hε : 0 < ε) (hε' : ε ≤ 1 / 2) {x : ℝ × ℝ × ℝ} (hx : x ∈ unitSphere)
    (h : 2 * ε < height ε x) :
    modelU ε x = ⟨0, x.2.1⟩ ∧ modelV ε x = ⟨x.1, x.2.2⟩ ∧ ratio ε x.2 < -1 := by
  rcases height_trichotomy hε hε' hx with h' | h' | h'
  · linarith [(abs_le.1 h').2]
  · exact ⟨(model_of_ratio_le hε (by linarith) (by linarith [h'.1])).1,
      (model_of_ratio_le hε (by linarith) (by linarith [h'.1])).2, h'.1⟩
  · linarith [h'.2]

/-- Below the slab the model is two parallel copies of the second disc. -/
theorem model_of_height_lt (hε : 0 < ε) (hε' : ε ≤ 1 / 2) {x : ℝ × ℝ × ℝ} (hx : x ∈ unitSphere)
    (h : height ε x < -(2 * ε)) :
    modelU ε x = ⟨x.1, x.2.1⟩ ∧ modelV ε x = ⟨0, x.2.2⟩ ∧ 1 < ratio ε x.2 := by
  rcases height_trichotomy hε hε' hx with h' | h' | h'
  · linarith [(abs_le.1 h').1]
  · linarith [h'.2]
  · exact ⟨(model_of_ratio_ge hε (by linarith) (by linarith [h'.1])).1,
      (model_of_ratio_ge hε (by linarith) (by linarith [h'.1])).2, h'.1⟩

/-- **The squares lie in the torus.** -/
theorem height_eq_zero (hε : 0 < ε) (hε' : ε ≤ 1 / 2) {x : ℝ × ℝ × ℝ} (hx : x ∈ unitSphere)
    (h : x.2.1 ^ 2 + x.2.2 ^ 2 ≤ 1 / 8) : height ε x = 0 := by
  have hsum : x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2 = 1 := hx
  have hden : denom ε x.2 = x.1 ^ 2 := by
    rw [denom, smoothTransition.zero_of_nonpos (by linarith)]; linarith
  have hd := denom_pos hε hx
  have hk : ratio ε x.2 * denom ε x.2 = x.2.2 ^ 2 - x.2.1 ^ 2 := div_mul_cancel₀ _ hd.ne'
  have hle : |ratio ε x.2| ≤ 1 - ε := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg x.2.1, sq_nonneg x.2.2]
  obtain ⟨h1, h2⟩ := abs_le.1 (hle.trans (by linarith : 1 - ε ≤ 1))
  rw [height_eq, angle_of_abs_le hε (by linarith) hle, mul_div_cancel₀ _ two_ne_zero,
    cos_arccos h1 h2]
  rw [hden] at hk
  linarith

/-- In the band around the first curve the model stays between its two copies of the first
disc: if `v` has positive real part then `u` has nonnegative real part. -/
theorem re_modelU_nonneg {x : ℝ × ℝ × ℝ} (hs : 0 ≤ sin (angle ε (ratio ε x.2)))
    (hc : 0 ≤ cos (angle ε (ratio ε x.2))) (h : 0 < (modelV ε x).re) :
    0 ≤ (modelU ε x).re := by
  have ha : 0 < x.1 := by
    by_contra! hle
    exact absurd h (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos hs hle))
  exact mul_nonneg hc ha.le

/-- The angle is between zero and a right angle. -/
theorem angle_mem_Icc (k : ℝ) : angle ε k ∈ Icc 0 (π / 2) := by
  have hr0 := smoothTransition.nonneg ((k ^ 2 - (1 - ε) ^ 2) / ((1 - ε / 2) ^ 2 - (1 - ε) ^ 2))
  have hr1 := smoothTransition.le_one ((k ^ 2 - (1 - ε) ^ 2) / ((1 - ε / 2) ^ 2 - (1 - ε) ^ 2))
  have h2 : (if k < 0 then π / 2 else 0 : ℝ) ∈ Icc 0 (π / 2) := by
    split_ifs <;> constructor <;> linarith [pi_pos]
  exact convex_Icc 0 (π / 2) ⟨by linarith [arccos_nonneg k], by linarith [arccos_le_pi k]⟩ h2
    (sub_nonneg.2 hr1) hr0 (sub_add_cancel 1 _)

end TopologicalFour.Contraction
