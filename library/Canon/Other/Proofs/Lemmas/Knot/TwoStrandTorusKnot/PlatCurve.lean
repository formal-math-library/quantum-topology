import Canon.Other.Proofs.Lemmas.Knot.TwoBridge.PlatModel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# The plat of one twisted band as a curve about its ring

The plat of the two horizontal cups twisted `2n + 1` half turns about `(1, 0)` is one closed curve.
In cylinder coordinates about the vertical line through `(1, 0)` it runs twice round the ring of
radius `8 / 5` about that line in the plane, its angle being given by a real lift.

## Main definitions

* `Canon.TwoStrandTorusKnot.platAngle`: the lift of the angle.
* `Canon.TwoStrandTorusKnot.platPoint`: the curve.

## Main results

* `Canon.TwoStrandTorusKnot.range_platPoint`
-/

noncomputable section

open Real Set Filter Function
open scoped ContDiff Topology

namespace Canon.TwoStrandTorusKnot

open PlatModel (cups straighten lowerMap platSet planeTwist twistCutoff verticalStretch)

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The abscissa of the straightened cup at the turn `w`. -/
def cupX (w : ℝ) : ℝ := verticalStretch (sin (2 * π * w)) * cos (2 * π * w)

/-- Half turns of the twist made up to the turn `w`. -/
def twistTurns (w : ℝ) : ℝ :=
  ⌊w⌋ + if Int.fract w ≤ 1 / 2 then 0 else twistCutoff ((cupX w - 1) ^ 2 + 1)

/-- The side of the cup at the turn `w`, a smooth sign away from the vertical parts. -/
def cupSide (w : ℝ) : ℝ := 2 * smoothTransition (5 * sin (π * w) + 1 / 2) - 1

/-- The lift of the angle of the twisted plat about the axis of its ring. -/
def platAngle (n : ℕ) (w : ℝ) : ℝ :=
  π / 2 + cupSide w * arctan (1 - cupX w) + (2 * n + 1) * π * twistTurns w

/-- The distance of the plat from the axis of its ring. -/
def platDistance (w : ℝ) : ℝ := √((cupX w - 1) ^ 2 + 1)

/-- The twisted plat as a curve of period `2`. -/
def platPoint (n : ℕ) (w : ℝ) : E :=
  !₂[1 + platDistance w * cos (platAngle n w), platDistance w * sin (platAngle n w),
    sin (2 * π * w)]

lemma contDiff_cupX : ContDiff ℝ ∞ cupX :=
  (PlatModel.contDiff_verticalStretch.comp (contDiff_const.mul contDiff_id).sin).mul
    (contDiff_const.mul contDiff_id).cos

lemma contDiff_cupSide : ContDiff ℝ ∞ cupSide :=
  (contDiff_const.mul (smoothTransition.contDiff.comp
    ((contDiff_const.mul (contDiff_const.mul contDiff_id).sin).add contDiff_const))).sub
    contDiff_const

lemma contDiff_platDistance : ContDiff ℝ ∞ platDistance :=
  (((contDiff_cupX.sub contDiff_const).pow 2).add contDiff_const).sqrt fun w => by positivity

lemma platDistance_pos (w : ℝ) : 0 < platDistance w := Real.sqrt_pos.2 (by positivity)

lemma cupX_add_one (w : ℝ) : cupX (w + 1) = cupX w := by
  simp only [cupX, mul_add, mul_one, sin_add_two_pi, cos_add_two_pi]

lemma cupX_add_intCast (w : ℝ) (j : ℤ) : cupX (w + j) = cupX w := by
  simp only [cupX, show 2 * π * (w + j) = 2 * π * w + j * (2 * π) by ring,
    sin_add_int_mul_two_pi, cos_add_int_mul_two_pi]

/-- Near the plane the cup is vertical. -/
lemma cupX_eq_one {w : ℝ} (hs : |sin (2 * π * w)| ≤ 1 / 4) (hc : 0 ≤ cos (2 * π * w)) :
    cupX w = 1 := by
  have h := PlatModel.verticalStretch_sq hs
  rw [show 1 - sin (2 * π * w) ^ 2 = cos (2 * π * w) ^ 2 by
    linarith [sin_sq_add_cos_sq (2 * π * w)], ← mul_pow] at h
  exact (pow_eq_one_iff_of_nonneg (mul_nonneg (PlatModel.verticalStretch_pos _).le hc)
    two_ne_zero).1 h

lemma cupX_nonpos {w : ℝ} (hc : cos (2 * π * w) ≤ 0) : cupX w ≤ 0 :=
  mul_nonpos_of_nonneg_of_nonpos (PlatModel.verticalStretch_pos _).le hc

lemma cupSide_add_one (w : ℝ) : cupSide (w + 1) = -cupSide w := by
  have h : ∀ x : ℝ, smoothTransition (1 - x) = 1 - smoothTransition x := fun x => by
    have hp := smoothTransition.pos_denom x
    unfold smoothTransition
    rw [sub_sub_cancel, add_comm (expNegInvGlue (1 - x))]
    field_simp
    ring
  have e : 5 * sin (π * (w + 1)) + 1 / 2 = 1 - (5 * sin (π * w) + 1 / 2) := by
    rw [mul_add, mul_one, sin_add_pi]
    ring
  rw [cupSide, cupSide, e, h]
  ring

lemma abs_cupSide_le (w : ℝ) : |cupSide w| ≤ 1 := by
  have h0 := smoothTransition.nonneg (5 * sin (π * w) + 1 / 2)
  have h1 := smoothTransition.le_one (5 * sin (π * w) + 1 / 2)
  rw [cupSide, abs_le]
  constructor <;> linarith

lemma sin_cos_two_pi_mul_intCast (i : ℤ) :
    sin (2 * π * i) = 0 ∧ cos (2 * π * i) = 1 := by
  rw [show 2 * π * i = 0 + i * (2 * π) by ring, sin_add_int_mul_two_pi, cos_add_int_mul_two_pi]
  simp

/-- The half turns on the upper and on the lower half. -/
lemma twistTurns_eq (j : ℤ) (w : ℝ) :
    (w - j ∈ Icc (0 : ℝ) (1 / 2) → twistTurns w = j) ∧
      (w - j ∈ Icc (1 / 2 : ℝ) 1 → twistTurns w = j + twistCutoff ((cupX w - 1) ^ 2 + 1)) := by
  constructor <;> intro h
  · have hf : ⌊w⌋ = j := Int.floor_eq_iff.2 ⟨by linarith [h.1], by linarith [h.2]⟩
    rw [twistTurns, if_pos (by rw [Int.fract, hf]; exact h.2), hf, add_zero]
  · rcases h.2.eq_or_lt with h1 | h1
    · have hw : w = ((j + 1 : ℤ) : ℝ) := by push_cast; linarith
      have hx : cupX w = 1 := by
        obtain ⟨hs, hc⟩ := sin_cos_two_pi_mul_intCast (j + 1)
        exact cupX_eq_one (by rw [hw, hs]; norm_num) (by rw [hw, hc]; norm_num)
      have hcut : twistCutoff ((1 - 1 : ℝ) ^ 2 + 1) = 1 :=
        smoothTransition.one_of_one_le (by norm_num)
      rw [twistTurns, hx, hcut, hw, Int.floor_intCast, Int.fract_intCast,
        if_pos (by norm_num)]
      push_cast
      ring
    · have hf : ⌊w⌋ = j := Int.floor_eq_iff.2 ⟨by linarith [h.1], by linarith⟩
      rcases h.1.eq_or_lt with h0 | h0
      · have hc : cos (2 * π * w) = -1 := by
          rw [show 2 * π * w = π + j * (2 * π) by
            rw [show w = j + 1 / 2 by linarith]; ring, cos_add_int_mul_two_pi, cos_pi]
        have hx := cupX_nonpos (w := w) (by rw [hc]; norm_num)
        have hcut : twistCutoff ((cupX w - 1) ^ 2 + 1) = 0 :=
          smoothTransition.zero_of_nonpos
            (div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by norm_num))
        rw [twistTurns, hcut, if_pos (by rw [Int.fract, hf]; linarith), hf]
      · rw [twistTurns, if_neg (by rw [Int.fract, hf]; linarith), hf]

lemma twistTurns_add_one (w : ℝ) : twistTurns (w + 1) = twistTurns w + 1 := by
  simp only [twistTurns, Int.floor_add_one, Int.fract_add_one, cupX_add_one]
  push_cast
  ring

lemma contDiff_twistTurns : ContDiff ℝ ∞ twistTurns := by
  have hG : ContDiff ℝ ∞ fun w => twistCutoff ((cupX w - 1) ^ 2 + 1) :=
    (smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)).comp
      (((contDiff_cupX.sub contDiff_const).pow 2).add contDiff_const)
  refine contDiff_iff_contDiffAt.2 fun w₀ => ?_
  set j := ⌊w₀⌋
  have hj := Int.floor_le w₀
  have hj' := Int.lt_floor_add_one w₀
  rcases hj.eq_or_lt with h0 | h0
  · -- at the plane on the right
    have hev : ∀ᶠ w in 𝓝 w₀, |sin (2 * π * w)| < 1 / 4 ∧ 0 < cos (2 * π * w) ∧
        |w - j| < 1 / 4 := by
      obtain ⟨hs, hc⟩ := sin_cos_two_pi_mul_intCast j
      refine ((continuous_sin.comp (by fun_prop : Continuous fun w => 2 * π * w)).abs.continuousAt
        |>.eventually (gt_mem_nhds ?_)).and (((continuous_cos.comp
          (by fun_prop : Continuous fun w => 2 * π * w)).continuousAt.eventually
            (lt_mem_nhds ?_)).and ((by fun_prop : Continuous fun w : ℝ => |w - j|).continuousAt
              |>.eventually (gt_mem_nhds ?_)))
      · simp only [comp_apply]
        rw [show 2 * π * w₀ = 2 * π * j from congrArg _ h0.symm, hs]
        norm_num
      · simp only [comp_apply]
        rw [show 2 * π * w₀ = 2 * π * j from congrArg _ h0.symm, hc]
        norm_num
      · show |w₀ - j| < 1 / 4
        rw [show w₀ - j = 0 from sub_eq_zero.2 h0.symm]
        norm_num
    refine (contDiffAt_const (c := (j : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hev] with w ⟨hs, hc, hw⟩
    obtain ⟨hw1, hw2⟩ := abs_lt.1 hw
    rcases le_total (j : ℝ) w with h | h
    · exact (twistTurns_eq j w).1 ⟨by linarith, by linarith⟩
    · rw [(twistTurns_eq (j - 1) w).2 ⟨by push_cast; linarith, by push_cast; linarith⟩,
        cupX_eq_one hs.le hc.le, show twistCutoff ((1 - 1 : ℝ) ^ 2 + 1) = 1 from
          smoothTransition.one_of_one_le (by norm_num)]
      push_cast
      ring
  · rcases lt_trichotomy w₀ (j + 1 / 2) with h | h | h
    · refine (contDiffAt_const (c := (j : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds h0 h] with w hw
      exact (twistTurns_eq j w).1 ⟨by linarith [hw.1], by linarith [hw.2]⟩
    · have hev : ∀ᶠ w in 𝓝 w₀, cos (2 * π * w) < 0 ∧ w ∈ Ioo (j : ℝ) (j + 1) := by
        refine ((continuous_cos.comp (by fun_prop : Continuous fun w => 2 * π * w)
          ).continuousAt.eventually (gt_mem_nhds ?_)).and (Ioo_mem_nhds h0 hj')
        rw [comp_apply, h, show 2 * π * ((j : ℝ) + 1 / 2) = π + (j : ℤ) * (2 * π) by ring,
          cos_add_int_mul_two_pi, cos_pi]
        norm_num
      refine (contDiffAt_const (c := (j : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hev] with w ⟨hc, hw⟩
      rcases le_total w (j + 1 / 2) with h' | h'
      · exact (twistTurns_eq j w).1 ⟨by linarith [hw.1], by linarith⟩
      · have hx := cupX_nonpos hc.le
        rw [(twistTurns_eq j w).2 ⟨by linarith, by linarith [hw.2]⟩,
          show twistCutoff ((cupX w - 1) ^ 2 + 1) = 0 from smoothTransition.zero_of_nonpos
            (div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by norm_num)), add_zero]
    · refine ((contDiffAt_const (c := (j : ℝ))).add hG.contDiffAt).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds h hj'] with w hw
      exact (twistTurns_eq j w).2 ⟨by linarith [hw.1], by linarith [hw.2]⟩

variable (n : ℕ)

lemma contDiff_platAngle : ContDiff ℝ ∞ (platAngle n) :=
  (contDiff_const.add (contDiff_cupSide.mul (contDiff_arctan.comp
    (contDiff_const.sub contDiff_cupX)))).add (contDiff_const.mul contDiff_twistTurns)

lemma platAngle_add_one (w : ℝ) : platAngle n (w + 1) =
    platAngle n w + (2 * n + 1) * π - 2 * (cupSide w * arctan (1 - cupX w)) := by
  rw [platAngle, platAngle, cupX_add_one, cupSide_add_one, twistTurns_add_one]
  ring

/-! ### The image -/

lemma platDistance_mul_cos_sin (w B : ℝ) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    platDistance w * cos (π / 2 + s * arctan (1 - cupX w) + B) =
        cos B * (s * (cupX w - 1)) - sin B ∧
      platDistance w * sin (π / 2 + s * arctan (1 - cupX w) + B) =
        sin B * (s * (cupX w - 1)) + cos B := by
  have hd := (platDistance_pos w).ne'
  have hc : cos (arctan (1 - cupX w)) = 1 / platDistance w := by
    rw [cos_arctan, platDistance]; ring_nf
  have hs' : sin (arctan (1 - cupX w)) = (1 - cupX w) / platDistance w := by
    rw [sin_arctan, platDistance]; ring_nf
  simp only [cos_add, sin_add, cos_pi_div_two, sin_pi_div_two]
  rcases hs with rfl | rfl <;> simp [cos_neg, sin_neg, hc, hs'] <;> constructor <;>
    field_simp <;> ring

lemma cupSide_eq (j : ℤ) {w : ℝ} (hw : w - j ∈ Icc (0 : ℝ) 1) :
    cupSide w = (-1 : ℝ) ^ j ∨ cupX w = 1 := by
  by_cases h : 1 / 10 ≤ sin (π * (w - j))
  · refine .inl ?_
    have e : sin (π * w) = (-1 : ℝ) ^ j * sin (π * (w - j)) := by
      rw [← sin_add_int_mul_pi]; ring_nf
    rcases Int.even_or_odd j with hj | hj
    · rw [hj.neg_one_zpow, one_mul] at e
      rw [cupSide, hj.neg_one_zpow, smoothTransition.one_of_one_le (by linarith)]
      norm_num
    · rw [hj.neg_one_zpow] at e ⊢
      rw [cupSide, smoothTransition.zero_of_nonpos (by linarith)]
      norm_num
  · refine .inr ?_
    have h0 : 0 ≤ sin (π * (w - j)) := sin_nonneg_of_nonneg_of_le_pi
      (mul_nonneg pi_pos.le hw.1) (mul_le_of_le_one_right pi_pos.le hw.2)
    have hsq : sin (π * (w - j)) ^ 2 ≤ 1 / 100 := by nlinarith
    have e2 : 2 * π * w = 2 * (π * (w - j)) + j * (2 * π) := by ring
    have hc : cos (2 * π * w) = 1 - 2 * sin (π * (w - j)) ^ 2 := by
      rw [e2, cos_add_int_mul_two_pi, cos_two_mul]
      linarith [sin_sq_add_cos_sq (π * (w - j))]
    refine cupX_eq_one (abs_le_of_sq_le_sq' ?_ (by norm_num) |> abs_le.2) (by nlinarith)
    nlinarith [sin_sq_add_cos_sq (2 * π * w)]

/-- A point of the cups, by the turn. -/
def cupPointAt (j : ℤ) (w : ℝ) : E := !₂[cos (2 * π * w), (-1 : ℝ) ^ j, sin (2 * π * w)]

lemma straighten_cupPointAt (j : ℤ) (w : ℝ) :
    straighten (cupPointAt j w) = !₂[cupX w, (-1 : ℝ) ^ j, sin (2 * π * w)] := by
  rw [PlatModel.straighten_apply]
  simp [cupPointAt, cupX]

lemma neg_one_zpow_eq_cos_sin (n : ℕ) (j : ℤ) :
    cos ((2 * n + 1) * π * j) = (-1 : ℝ) ^ j ∧ sin ((2 * n + 1) * π * j) = 0 := by
  have e : (2 * (n : ℝ) + 1) * π * j = j * π + ((n * j : ℤ) : ℝ) * (2 * π) := by push_cast; ring
  rw [e, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi, cos_int_mul_pi, sin_int_mul_pi]
  exact ⟨rfl, rfl⟩

/-- On a half turn the curve is the cup twisted by `t` half turns. -/
lemma platPoint_eq (j : ℤ) {w : ℝ} (hw : w - j ∈ Icc (0 : ℝ) 1) {t : ℝ}
    (ht : twistTurns w = j + t) :
    platPoint n w = !₂[1 + (cos ((2 * n + 1) * π * t) * (cupX w - 1) -
        sin ((2 * n + 1) * π * t) * (-1 : ℝ) ^ j),
      sin ((2 * n + 1) * π * t) * (cupX w - 1) + cos ((2 * n + 1) * π * t) * (-1 : ℝ) ^ j,
      sin (2 * π * w)] := by
  obtain ⟨hc, hs⟩ := neg_one_zpow_eq_cos_sin n j
  have hσ : (-1 : ℝ) ^ j = 1 ∨ (-1 : ℝ) ^ j = -1 := by
    rcases Int.even_or_odd j with h | h
    · exact .inl h.neg_one_zpow
    · exact .inr h.neg_one_zpow
  have hA : cupSide w * arctan (1 - cupX w) = (-1 : ℝ) ^ j * arctan (1 - cupX w) := by
    rcases cupSide_eq j hw with h | h
    · rw [h]
    · simp [h]
  obtain ⟨e0, e1⟩ := platDistance_mul_cos_sin w ((2 * n + 1) * π * t + (2 * n + 1) * π * j) hσ
  have hB : platAngle n w = π / 2 + (-1 : ℝ) ^ j * arctan (1 - cupX w) +
      ((2 * n + 1) * π * t + (2 * n + 1) * π * j) := by
    rw [platAngle, hA, ht]; ring
  rw [platPoint, hB, e0, e1, cos_add, sin_add, hc, hs]
  rcases hσ with h | h <;> rw [h] <;> ext k <;> fin_cases k <;> simp <;> ring

/-- On the upper half the curve is the straightened cup. -/
lemma platPoint_upper (j : ℤ) {w : ℝ} (hw : w - j ∈ Icc (0 : ℝ) (1 / 2)) :
    platPoint n w = straighten (cupPointAt j w) := by
  rw [platPoint_eq n j ⟨hw.1, hw.2.trans (by norm_num)⟩
    (((twistTurns_eq j w).1 hw).trans (add_zero _).symm), straighten_cupPointAt]
  ext k
  fin_cases k <;> simp

/-- On the lower half it is the cup moved by the twist. -/
lemma platPoint_lower (j : ℤ) {w : ℝ} (hw : w - j ∈ Icc (1 / 2 : ℝ) 1) :
    platPoint n w = lowerMap (planeTwist (1, 0) (2 * n + 1)) (cupPointAt j w) := by
  rw [platPoint_eq n j ⟨by linarith [hw.1], hw.2⟩ ((twistTurns_eq j w).2 hw),
    PlatModel.lowerMap_apply, straighten_cupPointAt, PlatModel.planeLift_apply]
  have hsq : ((-1 : ℝ) ^ j) ^ 2 = 1 := by
    rcases Int.even_or_odd j with h | h <;> simp [h.neg_one_zpow]
  ext k
  fin_cases k <;> simp [PlatModel.planeTwist_apply, PlatModel.twistFun, hsq]

lemma cupPointAt_mem (j : ℤ) (w : ℝ) : cupPointAt j w ∈ cups := by
  refine ⟨by simp [cupPointAt], ?_⟩
  rcases Int.even_or_odd j with h | h <;> simp [cupPointAt, h.neg_one_zpow]

lemma sin_two_pi_mul_eq (j : ℤ) (w : ℝ) : sin (2 * π * w) = sin (2 * π * (w - j)) := by
  rw [show 2 * π * w = 2 * π * (w - j) + j * (2 * π) by ring, sin_add_int_mul_two_pi]

lemma exists_cupPointAt {q : E} (hq : q ∈ cups) :
    ∃ (j : ℤ) (v : ℝ), v ∈ Ioc (-(1 / 2) : ℝ) (1 / 2) ∧ cupPointAt j (j + v) = q := by
  obtain ⟨h1, h2⟩ := hq
  obtain ⟨j, hj⟩ : ∃ j : ℤ, (-1 : ℝ) ^ j = q 1 := by
    rcases sq_eq_one_iff.1 h2 with h | h
    · exact ⟨0, by simp [h]⟩
    · exact ⟨1, by simp [h]⟩
  set z : ℂ := ⟨q 0, q 2⟩
  have hz : ‖z‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_mk, Real.sqrt_eq_one]
    linear_combination h1
  refine ⟨j, z.arg / (2 * π), ⟨?_, ?_⟩, ?_⟩
  · rw [lt_div_iff₀ two_pi_pos]; linarith [Complex.neg_pi_lt_arg z]
  · rw [div_le_iff₀ two_pi_pos]; linarith [Complex.arg_le_pi z]
  have e : 2 * π * ((j : ℝ) + z.arg / (2 * π)) = z.arg + (j : ℤ) * (2 * π) := by
    field_simp; ring
  have hc : cos z.arg = q 0 := by
    simpa [hz] using Complex.norm_mul_cos_arg z
  have hs : sin z.arg = q 2 := by
    simpa [hz] using Complex.norm_mul_sin_arg z
  ext k
  fin_cases k <;> simp [cupPointAt, e, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi, hc, hs, hj]

lemma cupPointAt_add_intCast (j i : ℤ) (w : ℝ) : cupPointAt j (w + i) = cupPointAt j w := by
  simp only [cupPointAt, show 2 * π * (w + i) = 2 * π * w + i * (2 * π) by ring,
    sin_add_int_mul_two_pi, cos_add_int_mul_two_pi]

/-- The curve runs through the plat. -/
theorem range_platPoint : range (platPoint n) = platSet (planeTwist (1, 0) (2 * n + 1)) := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨w, rfl⟩
    set j := ⌊w⌋
    have h0 := Int.floor_le w
    have h1 := Int.lt_floor_add_one w
    rcases le_total (w - j) (1 / 2) with h | h
    · refine .inl ⟨cupPointAt j w, ⟨cupPointAt_mem j w, ?_⟩,
        (platPoint_upper n j ⟨by linarith, h⟩).symm⟩
      show 0 ≤ cupPointAt j w 2
      simp only [cupPointAt, Matrix.cons_val, sin_two_pi_mul_eq j w]
      exact sin_nonneg_of_nonneg_of_le_pi (mul_nonneg two_pi_pos.le (by linarith))
        (by nlinarith [pi_pos])
    · refine .inr ⟨cupPointAt j w, ⟨cupPointAt_mem j w, ?_⟩,
        (platPoint_lower n j ⟨h, by linarith⟩).symm⟩
      show cupPointAt j w 2 ≤ 0
      simp only [cupPointAt, Matrix.cons_val, sin_two_pi_mul_eq j w]
      rw [← neg_neg (sin (2 * π * (w - j))), ← sin_sub_pi, neg_nonpos]
      exact sin_nonneg_of_nonneg_of_le_pi (by nlinarith [pi_pos]) (by nlinarith [pi_pos])
  · rintro _ (⟨q, ⟨hq, hz⟩, rfl⟩ | ⟨q, ⟨hq, hz⟩, rfl⟩) <;>
      obtain ⟨j, v, ⟨hv, hv'⟩, rfl⟩ := exists_cupPointAt hq <;>
      simp only [mem_ofPred_eq, cupPointAt, Matrix.cons_val, sin_two_pi_mul_eq j (j + v),
        add_sub_cancel_left] at hz
    · have h0 : 0 ≤ v := by
        by_contra hlt
        exact absurd hz (not_le.2 (sin_neg_of_neg_of_neg_pi_lt
          (mul_neg_of_pos_of_neg two_pi_pos (not_le.1 hlt)) (by nlinarith [pi_pos])))
      exact ⟨j + v, platPoint_upper n j ⟨by linarith, by linarith⟩⟩
    · rcases le_or_gt v 0 with h0 | h0
      · refine ⟨j + v + 1, ?_⟩
        rw [platPoint_lower n j ⟨by linarith, by linarith⟩,
          show (j : ℝ) + v + 1 = j + v + ((1 : ℤ) : ℝ) by norm_num, cupPointAt_add_intCast]
      · rcases hv'.eq_or_lt with h1 | h1
        · exact ⟨j + v, platPoint_lower n j ⟨by linarith, by linarith⟩⟩
        · exact absurd hz (not_le.2 (sin_pos_of_pos_of_lt_pi (by positivity)
            (by nlinarith [pi_pos])))

end Canon.TwoStrandTorusKnot

end
