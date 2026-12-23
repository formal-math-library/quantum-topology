/-
Maps of the disk that move a point of the boundary and fix three others.
-/
import Canon.HeegaardFloer.Holomorphic.StripOperator
import Canon.Lemmas.HeegaardFloer.Translation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Moving a point of the left arc

The boundary arc of the unit disk from `-1` to `i` is the half-line `s = 0`, `t ≥ 0` of the strip.
For any two positive heights there is a map of the closed disk into itself that fixes `-i`, `-1` and
`i`, carries the point of the first height to that of the second and preserves the arcs between
them. It depends continuously on the heights and is the identity for equal ones.

## Main results

* `Published5.arcPoint q`: the point `(i q - 1) / (i q + 1)` of the left half of the circle, with
  `Published5.stripPoint_zero_eq_arcPoint`.
* `Published5.slide h k`: the map of the disk for the heights `h` and `k`.
-/

noncomputable section

open Complex Metric Set HeegaardFloer
open scoped Topology

namespace Published5

/-! ### The left arc -/

/-- The point `(i q - 1) / (i q + 1)` of the unit circle. -/
def arcPoint (q : ℝ) : ℂ :=
  (I * q - 1) / (I * q + 1)

/-- The denominator of `arcPoint` does not vanish. -/
theorem I_mul_add_one_ne_zero (q : ℝ) : I * q + 1 ≠ 0 := fun h => by
  simpa using congrArg re h

/-- The coordinates of `arcPoint`. -/
theorem arcPoint_eq (q : ℝ) :
    arcPoint q = ⟨-(1 - q ^ 2) / (1 + q ^ 2), 2 * q / (1 + q ^ 2)⟩ := by
  have h : (1 + q ^ 2 : ℝ) ≠ 0 := by positivity
  rw [arcPoint, div_eq_iff (I_mul_add_one_ne_zero q)]
  apply Complex.ext <;> simp <;> field_simp <;> ring

/-- A point of the left half of the circle other than `-i` and `i`, and each of these, is
`arcPoint q` for `q = im / (1 - re)`. -/
theorem eq_arcPoint {z : ℂ} (hz : ‖z‖ = 1) (hre : z.re ≤ 0) :
    z = arcPoint (z.im / (1 - z.re)) := by
  have h1 : z.re ^ 2 + z.im ^ 2 = 1 := by
    have := Complex.sq_norm z
    rw [hz, Complex.normSq_apply] at this
    nlinarith
  have h2 : 1 - z.re ≠ 0 := by linarith
  have h3 : 1 + (z.im / (1 - z.re)) ^ 2 = 2 / (1 - z.re) := by
    field_simp
    nlinarith
  have h4 : 1 - (z.im / (1 - z.re)) ^ 2 = -2 * z.re / (1 - z.re) := by
    field_simp
    nlinarith
  rw [arcPoint_eq, h3, h4]
  apply Complex.ext <;> simp only <;> field_simp

/-- The imaginary part of `arcPoint` increases between `0` and `1`. -/
theorem im_arcPoint_le_iff {q r : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) (hr : r ∈ Icc (0 : ℝ) 1)
    (h : q < 1 ∨ r < 1) : (arcPoint q).im ≤ (arcPoint r).im ↔ q ≤ r := by
  rw [arcPoint_eq, arcPoint_eq]
  simp only
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have key : 2 * q * (1 + r ^ 2) - 2 * r * (1 + q ^ 2) = 2 * ((q - r) * (1 - q * r)) := by ring
  have hqr : 0 < 1 - q * r := by rcases h with h | h <;> nlinarith [hq.1, hq.2, hr.1, hr.2]
  constructor
  · intro hle
    by_contra hc
    nlinarith [mul_pos (sub_pos.2 (not_le.1 hc)) hqr]
  · intro hle
    nlinarith [mul_nonneg (sub_nonneg.2 hle) hqr.le]

/-- The imaginary part of `arcPoint q` is non-negative for `0 ≤ q`. -/
theorem im_arcPoint_nonneg {q : ℝ} (hq : 0 ≤ q) : 0 ≤ (arcPoint q).im := by
  rw [arcPoint_eq]
  positivity

/-- The points of the left edge of the strip, in terms of half the height. -/
theorem stripPoint_zero_eq_arcPoint (h : ℝ) :
    stripPoint (0, h) = arcPoint (Real.tanh (Real.pi * h / 2)) := by
  have hw : Complex.exp (I * Real.pi * (((0, h) : ℝ × ℝ).1 + I * ((0, h) : ℝ × ℝ).2)) =
      (Real.exp (-(Real.pi * h / 2)) * Real.exp (-(Real.pi * h / 2)) : ℝ) := by
    rw [← Real.exp_add, Complex.ofReal_exp]
    congr 1
    push_cast
    linear_combination (Real.pi * h : ℂ) * I_mul_I
  have e1 := Real.exp_pos (Real.pi * h / 2)
  have e2 : Real.exp (-(Real.pi * h / 2)) = (Real.exp (Real.pi * h / 2))⁻¹ := Real.exp_neg _
  rw [stripPoint, hw, arcPoint, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq,
    Real.cosh_eq, e2]
  generalize Real.exp (Real.pi * h / 2) = e at e1
  have h1 : (e : ℂ) ≠ 0 := by exact_mod_cast e1.ne'
  have h2 : (e - e⁻¹) / 2 / ((e + e⁻¹) / 2) = (e ^ 2 - 1) / (e ^ 2 + 1) := by
    field_simp
  have h3 : ((e⁻¹ * e⁻¹ : ℝ) : ℂ) + I ≠ 0 := fun h => by
    simpa using congrArg im h
  have h4 : (e ^ 2 + 1 : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (e ^ 2 + 1 : ℝ) ≠ 0)
  rw [h2, div_eq_div_iff h3 (I_mul_add_one_ne_zero _)]
  push_cast
  field_simp
  ring_nf
  rw [show I ^ 3 = -I by rw [pow_succ, I_sq]; ring, I_sq]
  ring

/-! ### The map of the disk -/

/-- The points `arcPoint q` lie on the unit circle. -/
theorem norm_arcPoint (q : ℝ) : ‖arcPoint q‖ = 1 := by
  rw [arcPoint, norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.2 (I_mul_add_one_ne_zero q)),
    ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm]
  simp [Complex.normSq_apply]

/-- A point `arcPoint q` moves along the arc under the translations of the strip. -/
theorem diskTranslationFun_arcPoint {c q : ℝ} (hc : |c| < 1) (hq : q ∈ Icc (0 : ℝ) 1) :
    diskTranslationFun c (arcPoint q) = arcPoint ((q - c) / (1 - c * q)) := by
  have hc' := abs_lt.1 hc
  have h1 : (1 : ℝ) - c * q ≠ 0 := by nlinarith [hq.1, hq.2]
  have h1' : (1 : ℂ) - c * q ≠ 0 := by exact_mod_cast h1
  have h2 := I_mul_add_one_ne_zero q
  have h4 := I_mul_add_one_ne_zero ((q - c) / (1 - c * q))
  have h5 : arcPoint q * (I * q + 1) = I * q - 1 := div_mul_cancel₀ _ h2
  have h6 : arcPoint ((q - c) / (1 - c * q)) * (I * (q - c) + (1 - c * q)) =
      I * (q - c) - (1 - c * q) := by
    have e : arcPoint ((q - c) / (1 - c * q)) * (I * ((q - c) / (1 - c * q) : ℝ) + 1) =
      I * ((q - c) / (1 - c * q) : ℝ) - 1 := div_mul_cancel₀ _ h4
    have e1 : I * ((q - c) / (1 - c * q) : ℝ) * (1 - c * q) = I * (q - c) := by
      push_cast
      rw [mul_assoc, div_mul_cancel₀ _ h1']
    linear_combination (1 - c * q : ℂ) * e - (arcPoint ((q - c) / (1 - c * q)) - 1) * e1
  have h7 : I * (q - c) + (1 - c * q) ≠ 0 := fun h => by
    have := congrArg re h
    simp at this
    exact h1 this
  rw [diskTranslationFun, div_eq_iff (one_add_I_mul_ne_zero hc (norm_arcPoint q).le)]
  generalize arcPoint ((q - c) / (1 - c * q)) = P at h6 ⊢
  generalize arcPoint q = Q at h5 ⊢
  apply mul_right_cancel₀ h2
  apply mul_right_cancel₀ h7
  linear_combination (I * (q - c) + (1 - c * q)) * ((1 - P * I * c) * h5 - h6 -
    (c * q * (1 + P)) * I_mul_I)

/-- The coordinate of the disk that is `q` at the point `arcPoint q` of the upper left arc and zero
on the lower half. -/
def rise (z : ℂ) : ℝ :=
  max z.im 0 / (1 + max (-z.re) 0)

/-- On the unit disk the coordinate lies between zero and one. -/
theorem rise_mem {z : ℂ} (hz : ‖z‖ ≤ 1) : rise z ∈ Icc (0 : ℝ) 1 := by
  have h1 : 0 < 1 + max (-z.re) 0 := by positivity
  refine ⟨by unfold rise; positivity, (div_le_one h1).2 ?_⟩
  have h2 : z.im ≤ 1 := (Complex.im_le_norm z).trans hz
  exact max_le (by linarith [le_max_right (-z.re) 0]) h1.le

/-- The parameter of the translation of the strip that moves `arcPoint q` when `arcPoint a` is to
go to `arcPoint b`, and `-1` and `i` are to stay. -/
def slideParam (a b q : ℝ) : ℝ :=
  q * (a - b) / (a * (1 - b) + b * (1 - a) * q)

variable {a b q : ℝ}

/-- The denominator of the parameter is positive. -/
theorem slide_denom_pos (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1) (hq : 0 ≤ q) :
    0 < a * (1 - b) + b * (1 - a) * q := by
  have h1 : 0 < a * (1 - b) := mul_pos ha.1 (sub_pos.2 hb.2)
  have h2 : 0 ≤ b * (1 - a) * q := mul_nonneg (mul_pos hb.1 (sub_pos.2 ha.2)).le hq
  linarith

/-- The parameter is that of a translation. -/
theorem abs_slideParam_lt (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1)
    (hq : q ∈ Icc (0 : ℝ) 1) : |slideParam a b q| < 1 := by
  have h1 : 0 < a * (1 - b) := mul_pos ha.1 (sub_pos.2 hb.2)
  have h2 : 0 < b * (1 - a) := mul_pos hb.1 (sub_pos.2 ha.2)
  have h3 := slide_denom_pos ha hb hq.1
  rw [slideParam, abs_div, abs_of_pos h3, div_lt_one h3, abs_lt]
  constructor <;>
    nlinarith [hq.1, hq.2, mul_nonneg h2.le hq.1, mul_nonneg h1.le (sub_nonneg.2 hq.2)]

/-- The denominator of the moved point is positive. -/
theorem moved_denom_pos (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1)
    (hq : q ∈ Icc (0 : ℝ) 1) : 0 < a * (1 - b) * (1 - q) + b * (1 - a) * q := by
  have h1 : 0 < a * (1 - b) := mul_pos ha.1 (sub_pos.2 hb.2)
  have h2 : 0 < b * (1 - a) := mul_pos hb.1 (sub_pos.2 ha.2)
  rcases hq.1.eq_or_lt with h | h
  · rw [← h]; linarith
  · have := mul_nonneg h1.le (sub_nonneg.2 hq.2)
    have := mul_pos h2 h
    linarith

/-- Where the point `q` of the arc goes. -/
theorem sub_slideParam_div (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1)
    (hq : q ∈ Icc (0 : ℝ) 1) :
    (q - slideParam a b q) / (1 - slideParam a b q * q) =
      b * (1 - a) * q / (a * (1 - b) * (1 - q) + b * (1 - a) * q) := by
  have h1 := slide_denom_pos ha hb hq.1
  have h2 := moved_denom_pos ha hb hq
  have h3 : 1 - slideParam a b q * q ≠ 0 := by
    have := abs_lt.1 (abs_slideParam_lt ha hb hq)
    nlinarith [hq.1, hq.2]
  have hs : slideParam a b q * (a * (1 - b) + b * (1 - a) * q) = q * (a - b) :=
    div_mul_cancel₀ _ h1.ne'
  rw [div_eq_div_iff h3 h2.ne']
  refine mul_right_cancel₀ h1.ne' ?_
  linear_combination (b * (1 - a) * q ^ 2 - (a * (1 - b) * (1 - q) + b * (1 - a) * q)) * hs

/-- The moved point stays on the same side of the fourth vertex. -/
theorem slide_le_iff (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1) (hq : q ∈ Icc (0 : ℝ) 1) :
    (b * (1 - a) * q / (a * (1 - b) * (1 - q) + b * (1 - a) * q) ≤ b ↔ q ≤ a) ∧
      (b ≤ b * (1 - a) * q / (a * (1 - b) * (1 - q) + b * (1 - a) * q) ↔ a ≤ q) := by
  have h3 := moved_denom_pos ha hb hq
  have key : b * (a * (1 - b) * (1 - q) + b * (1 - a) * q) - b * (1 - a) * q =
      b * (1 - b) * (a - q) := by ring
  have h4 : 0 < b * (1 - b) := mul_pos hb.1 (sub_pos.2 hb.2)
  rw [div_le_iff₀ h3, le_div_iff₀ h3]
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun h => ?_, fun h => ?_⟩
  · by_contra hc
    nlinarith [mul_pos h4 (sub_pos.2 (not_le.1 hc))]
  · nlinarith [mul_nonneg h4.le (sub_nonneg.2 h)]
  · by_contra hc
    nlinarith [mul_pos h4 (sub_pos.2 (not_le.1 hc))]
  · nlinarith [mul_nonneg h4.le (sub_nonneg.2 h)]

/-- Half the height in the coordinate of the arc. -/
theorem tanh_mem {h : ℝ} (hh : 0 < h) : Real.tanh (Real.pi * h / 2) ∈ Ioo (0 : ℝ) 1 :=
  ⟨by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos ((Real.sinh_pos_iff.2 (by positivity))) (Real.cosh_pos _),
    (abs_lt.1 (Real.abs_tanh_lt_one _)).2⟩

/-- The points of positive height have norm one, negative real part and positive imaginary part. -/
theorem stripPoint_zero_mem {h : ℝ} (hh : 0 < h) : ‖stripPoint (0, h)‖ = 1 ∧
    (stripPoint (0, h)).re < 0 ∧ 0 < (stripPoint (0, h)).im := by
  obtain ⟨h0, h1⟩ := tanh_mem hh
  have h2 : 0 < 1 + Real.tanh (Real.pi * h / 2) ^ 2 := by positivity
  rw [stripPoint_zero_eq_arcPoint]
  refine ⟨norm_arcPoint _, ?_, ?_⟩ <;> rw [arcPoint_eq]
  · exact div_neg_of_neg_of_pos (by nlinarith) h2
  · exact div_pos (by linarith) h2

/-- The angle of a point with negative real part and positive imaginary part. -/
theorem arg_mem_of_neg_of_pos {z : ℂ} (hre : z.re < 0) (him : 0 < z.im) :
    z.arg ∈ Ioo (Real.pi / 2) Real.pi := by
  have h0 := Complex.arg_nonneg_iff.2 him.le
  refine ⟨?_, lt_of_le_of_ne (Complex.arg_le_pi _) fun h => him.ne' (Complex.arg_eq_pi_iff.1 h).2⟩
  by_contra hc
  exact hre.not_ge (Complex.abs_arg_le_pi_div_two_iff.1 (by rw [abs_of_nonneg h0]; linarith))

/-- A point of the unit circle is the exponential of its angle, and the imaginary part is the sine.
-/
theorem exp_arg_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) :
    Complex.exp (z.arg * I) = z ∧ Real.sin z.arg = z.im := by
  have h1 : Complex.exp (z.arg * I) = z := by
    have := Complex.norm_mul_exp_arg_mul_I z
    rwa [hz, ofReal_one, one_mul] at this
  refine ⟨h1, ?_⟩
  conv_rhs => rw [← h1]
  rw [Complex.exp_ofReal_mul_I_im]

/-- Between `π / 2` and `π` the sine decreases. -/
theorem sin_le_sin_of_le {s t : ℝ} (hs : Real.pi / 2 ≤ s) (hst : s ≤ t) (ht : t ≤ Real.pi) :
    Real.sin t ≤ Real.sin s := by
  rw [← Real.cos_sub_pi_div_two, ← Real.cos_sub_pi_div_two]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos]) (by linarith)

/-- The parameter of the map `slide` at a point of the disk. -/
def slideAt (h k : Ioi (0 : ℝ)) (z : ℂ) : ℝ :=
  slideParam (Real.tanh (Real.pi * h / 2)) (Real.tanh (Real.pi * k / 2)) (rise z)

theorem abs_slideAt_lt (h k : Ioi (0 : ℝ)) {z : ℂ} (hz : ‖z‖ ≤ 1) : |slideAt h k z| < 1 :=
  abs_slideParam_lt (tanh_mem h.2) (tanh_mem k.2) (rise_mem hz)

/-- The parameter is continuous in the heights and the point. -/
theorem continuous_slideAt : Continuous fun p : (Ioi (0 : ℝ) × Ioi (0 : ℝ)) ×
    closedBall (0 : ℂ) 1 => slideAt p.1.1 p.1.2 p.2 := by
  have ht : Continuous fun h : Ioi (0 : ℝ) => Real.tanh (Real.pi * h / 2) := by
    simp only [Real.tanh_eq_sinh_div_cosh]
    exact Continuous.div (by fun_prop) (by fun_prop) fun h => (Real.cosh_pos _).ne'
  have hr : Continuous fun z : closedBall (0 : ℂ) 1 => rise z := by
    unfold rise
    exact Continuous.div (by fun_prop) (by fun_prop) fun z => by positivity
  have h1 := ht.comp (continuous_fst.comp (continuous_fst (X := Ioi (0 : ℝ) × Ioi (0 : ℝ))
    (Y := closedBall (0 : ℂ) 1)))
  have h2 := ht.comp (continuous_snd.comp (continuous_fst (X := Ioi (0 : ℝ) × Ioi (0 : ℝ))
    (Y := closedBall (0 : ℂ) 1)))
  have h3 := hr.comp (continuous_snd (X := Ioi (0 : ℝ) × Ioi (0 : ℝ)) (Y := closedBall (0 : ℂ) 1))
  unfold slideAt slideParam
  exact (h3.mul (h1.sub h2)).div ((h1.mul (continuous_const.sub h2)).add
    ((h2.mul (continuous_const.sub h1)).mul h3)) fun p => (slide_denom_pos (tanh_mem p.1.1.2)
      (tanh_mem p.1.2.2) (rise_mem (mem_closedBall_zero_iff.1 p.2.2)).1).ne'

/-- The moved point of the disk is continuous in the heights and the point. -/
theorem continuous_slideFun : Continuous fun p : (Ioi (0 : ℝ) × Ioi (0 : ℝ)) ×
    closedBall (0 : ℂ) 1 => diskTranslationFun (slideAt p.1.1 p.1.2 p.2) p.2 := by
  have h := continuous_ofReal.comp continuous_slideAt
  unfold diskTranslationFun
  exact ((continuous_subtype_val.comp continuous_snd).sub (continuous_const.mul h)).div
    (continuous_const.add ((continuous_const.mul h).mul
      (continuous_subtype_val.comp continuous_snd))) fun p =>
    one_add_I_mul_ne_zero (abs_slideAt_lt _ _ (mem_closedBall_zero_iff.1 p.2.2))
      (mem_closedBall_zero_iff.1 p.2.2)

/-- The map of the closed disk that fixes `-i`, `-1`, `i` and carries the fourth vertex of the
rectangle of height `h` to that of height `k`. -/
def slide (h k : Ioi (0 : ℝ)) : C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1) where
  toFun z := ⟨diskTranslationFun (slideAt h k z) z, mem_closedBall_zero_iff.2
    (norm_diskTranslationFun_le (abs_slideAt_lt h k (mem_closedBall_zero_iff.1 z.2))
      (mem_closedBall_zero_iff.1 z.2))⟩
  continuous_toFun := Continuous.subtype_mk
    (continuous_slideFun.comp (continuous_const (y := (h, k)) |>.prodMk continuous_id)) _

/-- The value of `slide` at a point. -/
theorem coe_slide (h k : Ioi (0 : ℝ)) (z : closedBall (0 : ℂ) 1) :
    (slide h k z : ℂ) = diskTranslationFun (slideAt h k z) z := rfl

/-- The maps `slide` depend continuously on the heights. -/
theorem continuous_slide : Continuous fun p : Ioi (0 : ℝ) × Ioi (0 : ℝ) => slide p.1 p.2 :=
  ContinuousMap.continuous_of_continuous_uncurry _ (Continuous.subtype_mk continuous_slideFun _)

/-- For equal heights `slide` is the identity. -/
theorem slide_self (h : Ioi (0 : ℝ)) : slide h h = ContinuousMap.id _ :=
  ContinuousMap.ext fun z => Subtype.ext (by
    rw [coe_slide, show slideAt h h z = 0 by simp [slideAt, slideParam], diskTranslationFun_zero]
    rfl)

variable {h k : Ioi (0 : ℝ)} {z : closedBall (0 : ℂ) 1}

/-- On the lower half of the disk `slide` is the identity. -/
theorem slide_of_im_nonpos (hz : (z : ℂ).im ≤ 0) : slide h k z = z :=
  Subtype.ext (by
    rw [coe_slide, show slideAt h k z = 0 by simp [slideAt, slideParam, rise, max_eq_right hz],
      diskTranslationFun_zero])

/-- The map `slide` preserves the circle and the signs of the real parts. -/
theorem norm_slide (hz : ‖(z : ℂ)‖ = 1) : ‖(slide h k z : ℂ)‖ = 1 :=
  norm_diskTranslationFun_eq (abs_slideAt_lt h k hz.le) hz

theorem re_slide (h k : Ioi (0 : ℝ)) (z : closedBall (0 : ℂ) 1) :
    (0 ≤ (z : ℂ).re → 0 ≤ (slide h k z : ℂ).re) ∧ ((z : ℂ).re ≤ 0 → (slide h k z : ℂ).re ≤ 0) := by
  have h1 : 0 ≤ (1 - slideAt h k z ^ 2) / normSq (1 + I * slideAt h k z * z) := by
    have := abs_lt.1 (abs_slideAt_lt h k (mem_closedBall_zero_iff.1 z.2))
    exact div_nonneg (by nlinarith) (normSq_nonneg _)
  rw [coe_slide, re_diskTranslationFun]
  exact ⟨mul_nonneg h1, mul_nonpos_of_nonneg_of_nonpos h1⟩

/-- On the upper left arc `slide` moves `arcPoint q` along the arc. -/
theorem slide_arcPoint {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) (hz : (z : ℂ) = arcPoint q) :
    (slide h k z : ℂ) = arcPoint (Real.tanh (Real.pi * k / 2) *
      (1 - Real.tanh (Real.pi * h / 2)) * q / (Real.tanh (Real.pi * h / 2) *
        (1 - Real.tanh (Real.pi * k / 2)) * (1 - q) + Real.tanh (Real.pi * k / 2) *
          (1 - Real.tanh (Real.pi * h / 2)) * q)) := by
  have hr : rise (arcPoint q) = q := by
    have h1 : (0 : ℝ) < 1 + q ^ 2 := by positivity
    have h2 : 0 ≤ 1 - q ^ 2 := by nlinarith [hq.1, hq.2]
    rw [arcPoint_eq, rise]
    simp only
    rw [max_eq_left (div_nonneg (by linarith [hq.1]) h1.le), max_eq_left (by
      rw [neg_div, neg_neg]; exact div_nonneg h2 h1.le)]
    field_simp
    ring
  rw [coe_slide, hz, slideAt, hr, diskTranslationFun_arcPoint (abs_slideParam_lt (tanh_mem h.2)
    (tanh_mem k.2) hq) hq, sub_slideParam_div (tanh_mem h.2) (tanh_mem k.2) hq]

/-- On the upper left arc the map `slide` respects the side of the fourth vertex. -/
theorem im_slide (hz : ‖(z : ℂ)‖ = 1) (hre : (z : ℂ).re ≤ 0) (him : 0 ≤ (z : ℂ).im) :
    0 ≤ (slide h k z : ℂ).im ∧
      ((z : ℂ).im ≤ (stripPoint (0, h)).im → (slide h k z : ℂ).im ≤ (stripPoint (0, k)).im) ∧
      ((stripPoint (0, h)).im ≤ (z : ℂ).im → (stripPoint (0, k)).im ≤ (slide h k z : ℂ).im) := by
  have ha := tanh_mem h.2
  have hb := tanh_mem k.2
  have h1 : 0 < 1 - (z : ℂ).re := by linarith
  have hq : (z : ℂ).im / (1 - (z : ℂ).re) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg him h1.le, (div_le_one h1).2 (by
      linarith [(Complex.im_le_norm (z : ℂ)).trans hz.le])⟩
  have hs := slide_arcPoint (h := h) (k := k) hq (eq_arcPoint hz hre)
  have hm := slide_le_iff ha hb hq
  have hd := moved_denom_pos ha hb hq
  have hzq := eq_arcPoint hz hre
  rw [hs, stripPoint_zero_eq_arcPoint, stripPoint_zero_eq_arcPoint]
  generalize (z : ℂ).im / (1 - (z : ℂ).re) = q at hq hs hm hd hzq ⊢
  rw [hzq]
  generalize Real.tanh (Real.pi * h / 2) = a at *
  generalize Real.tanh (Real.pi * k / 2) = b at *
  have h2 : 0 ≤ b * (1 - a) * q := mul_nonneg (mul_pos hb.1 (sub_pos.2 ha.2)).le hq.1
  have hmq : b * (1 - a) * q / (a * (1 - b) * (1 - q) + b * (1 - a) * q) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg h2 hd.le, (div_le_one hd).2 (by
      linarith [mul_nonneg (mul_pos ha.1 (sub_pos.2 hb.2)).le (sub_nonneg.2 hq.2)])⟩
  have ha' : a ∈ Icc (0 : ℝ) 1 := ⟨ha.1.le, ha.2.le⟩
  have hb' : b ∈ Icc (0 : ℝ) 1 := ⟨hb.1.le, hb.2.le⟩
  refine ⟨im_arcPoint_nonneg hmq.1, fun hle => ?_, fun hle => ?_⟩
  · exact (im_arcPoint_le_iff hmq hb' (Or.inr hb.2)).2
      (hm.1.2 ((im_arcPoint_le_iff hq ha' (Or.inr ha.2)).1 hle))
  · exact (im_arcPoint_le_iff hb' hmq (Or.inl hb.2)).2
      (hm.2.2 ((im_arcPoint_le_iff ha' hq (Or.inl ha.2)).1 hle))

/-- The map `slide` fixes the vertices of the triangle and moves the fourth vertex. -/
theorem slide_vertices (z : closedBall (0 : ℂ) 1) :
    ((z : ℂ) = I → (slide h k z : ℂ) = I) ∧
      ((z : ℂ) = stripPoint (0, h.1) → (slide h k z : ℂ) = stripPoint (0, k.1)) := by
  have ha := tanh_mem h.2
  have hb := tanh_mem k.2
  refine ⟨fun hz => ?_, fun hz => ?_⟩
  · rw [coe_slide, hz]
    exact diskTranslationFun_I (abs_slideAt_lt h k (by simp))
  · rw [slide_arcPoint ⟨ha.1.le, ha.2.le⟩ (hz.trans (stripPoint_zero_eq_arcPoint h)),
      stripPoint_zero_eq_arcPoint]
    congr 1
    have h1 : 0 < 1 - Real.tanh (Real.pi * h / 2) := by linarith [ha.2]
    have h2 := ha.1
    field_simp
    ring

end Published5
