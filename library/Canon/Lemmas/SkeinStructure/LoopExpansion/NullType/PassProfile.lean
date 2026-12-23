/-
The coordinates of a knot banded to a parallel, as functions of one parameter.
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# The profile of a band sum in a solid torus

A curve that runs along a meridian circle is banded to a parallel.  On the parameter `w` of the
arc inside the band the three coordinates of the sum are `passAngle` along the meridian,
`passTurn` along the parallel, in turns, and `passDepth` from the meridian to the parallel.  For
`w ≤ 0` and `1 ≤ w` the curve is the meridian, for `1 / 3 ≤ w ≤ 2 / 3` it is the parallel, and
between it runs in a band.

## Main statements

* `SkeinStructure.NullType.passDepth_eq_zero_iff`, `passDepth_eq_one_iff`: the two sides.
* `SkeinStructure.NullType.deriv_passAngle_nonneg`, `eq_of_passAngle_eq`: the angle rises, and
  stands only on the parallel.
* `SkeinStructure.NullType.exists_mem_band`: between the sides the curve lies in the band.
-/

open Real Set Filter
open scoped ContDiff Topology

noncomputable section

namespace SkeinStructure.NullType

/-- The transition over the first third. -/
def passStep (w : ℝ) : ℝ := smoothTransition (3 * w)

/-- One on the middle third, zero outside the unit interval. -/
def passCut (w : ℝ) : ℝ := passStep w * passStep (1 - w)

/-- The angle along the meridian arc. -/
def passAngle (w : ℝ) : ℝ := w + (1 / 2 - w) * passCut w

/-- The number of turns along the parallel. -/
def passTurn (w : ℝ) : ℝ := w * passCut w + (1 - passStep (1 - w))

/-- The depth on the first half. -/
def passEnter (w : ℝ) : ℝ :=
  3 * w * passStep w / (3 * w * passStep w + (1 - 2 * w) * (1 - passStep w))

/-- The depth towards the parallel. -/
def passDepth (w : ℝ) : ℝ := passEnter w * passEnter (1 - w)

/-- The transition has values in `[0, 1]`. -/
theorem passStep_mem (w : ℝ) : passStep w ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

/-- The transition is zero up to `0`. -/
theorem passStep_eq_zero_iff {w : ℝ} : passStep w = 0 ↔ w ≤ 0 := by
  rw [passStep, smoothTransition.zero_iff_nonpos]
  constructor <;> intro h <;> linarith

/-- The transition is one from `1 / 3` on. -/
theorem passStep_eq_one_iff {w : ℝ} : passStep w = 1 ↔ 1 / 3 ≤ w := by
  rw [passStep, smoothTransition.eq_one_iff_one_le]
  constructor <;> intro h <;> linarith

/-- Of a point and its reflection one is past the transition. -/
theorem passStep_or (w : ℝ) : passStep w = 1 ∨ passStep (1 - w) = 1 := by
  rw [passStep_eq_one_iff, passStep_eq_one_iff]
  rcases le_or_gt (1 / 3) w with h | h
  exacts [Or.inl h, Or.inr (by linarith)]

/-- The transition is smooth. -/
theorem contDiff_passStep : ContDiff ℝ ∞ passStep :=
  smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)

/-- The cut is smooth. -/
theorem contDiff_passCut : ContDiff ℝ ∞ passCut :=
  contDiff_passStep.mul (contDiff_passStep.comp (contDiff_const.sub contDiff_id))

/-- The angle is smooth. -/
theorem contDiff_passAngle : ContDiff ℝ ∞ passAngle :=
  contDiff_id.add ((contDiff_const.sub contDiff_id).mul contDiff_passCut)

/-- The turn is smooth. -/
theorem contDiff_passTurn : ContDiff ℝ ∞ passTurn :=
  (contDiff_id.mul contDiff_passCut).add
    (contDiff_const.sub (contDiff_passStep.comp (contDiff_const.sub contDiff_id)))

/-- The two parts of the denominator of the depth. -/
theorem passEnter_parts (w : ℝ) :
    0 ≤ 3 * w * passStep w ∧ 0 ≤ (1 - 2 * w) * (1 - passStep w) ∧
      0 < 3 * w * passStep w + (1 - 2 * w) * (1 - passStep w) := by
  obtain ⟨h0, h1⟩ := passStep_mem w
  rcases le_or_gt w 0 with h | h
  · rw [passStep_eq_zero_iff.2 h]
    exact ⟨by simp, by linarith, by linarith⟩
  rcases le_or_gt (1 / 3) w with h' | h'
  · rw [passStep_eq_one_iff.2 h']
    exact ⟨by linarith, by simp, by linarith⟩
  · have hp : 0 < passStep w := h0.lt_of_ne fun e => h.not_ge (passStep_eq_zero_iff.1 e.symm)
    have h2 : 0 ≤ (1 - 2 * w) * (1 - passStep w) := mul_nonneg (by linarith) (by linarith)
    exact ⟨by positivity, h2, by positivity⟩

/-- The depth on the first half is smooth. -/
theorem contDiff_passEnter : ContDiff ℝ ∞ passEnter :=
  ((contDiff_const.mul contDiff_id).mul contDiff_passStep).div
    (((contDiff_const.mul contDiff_id).mul contDiff_passStep).add
      ((contDiff_const.sub (contDiff_const.mul contDiff_id)).mul
        (contDiff_const.sub contDiff_passStep))) fun w => (passEnter_parts w).2.2.ne'

/-- The depth is smooth. -/
theorem contDiff_passDepth : ContDiff ℝ ∞ passDepth :=
  contDiff_passEnter.mul (contDiff_passEnter.comp (contDiff_const.sub contDiff_id))

/-- The depth on the first half has values in `[0, 1]`. -/
theorem passEnter_mem (w : ℝ) : passEnter w ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨h1, h2, h3⟩ := passEnter_parts w
  exact ⟨div_nonneg h1 h3.le, (div_le_one h3).2 (le_add_of_nonneg_right h2)⟩

/-- The depth on the first half is zero up to `0`. -/
theorem passEnter_eq_zero_iff {w : ℝ} : passEnter w = 0 ↔ w ≤ 0 := by
  rw [passEnter, div_eq_zero_iff, or_iff_left (passEnter_parts w).2.2.ne']
  simp only [mul_eq_zero, passStep_eq_zero_iff]
  constructor
  · rintro ((h | h) | h)
    · norm_num at h
    · exact h.le
    · exact h
  · exact Or.inr

/-- The depth on the first half is one from `1 / 3` on. -/
theorem passEnter_eq_one_iff {w : ℝ} : passEnter w = 1 ↔ 1 / 3 ≤ w := by
  rw [passEnter, div_eq_one_iff_eq (passEnter_parts w).2.2.ne']
  constructor
  · intro h
    have h' : (1 - 2 * w) * (1 - passStep w) = 0 := by linarith
    rcases mul_eq_zero.1 h' with h' | h'
    · linarith
    · exact passStep_eq_one_iff.1 (by linarith)
  · intro h
    rw [passStep_eq_one_iff.2 h]
    ring

/-- The depth has values in `[0, 1]`. -/
theorem passDepth_mem (w : ℝ) : passDepth w ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (passEnter_mem w).1 (passEnter_mem _).1,
    mul_le_one₀ (passEnter_mem w).2 (passEnter_mem _).1 (passEnter_mem _).2⟩

/-- The depth is zero on the meridian. -/
theorem passDepth_eq_zero_iff {w : ℝ} : passDepth w = 0 ↔ w ≤ 0 ∨ 1 ≤ w := by
  rw [passDepth, mul_eq_zero, passEnter_eq_zero_iff, passEnter_eq_zero_iff, sub_nonpos]

/-- The depth is one on the parallel. -/
theorem passDepth_eq_one_iff {w : ℝ} : passDepth w = 1 ↔ w ∈ Icc (1 / 3 : ℝ) (2 / 3) := by
  constructor
  · intro h
    have h1 := passEnter_mem w
    have h2 := passEnter_mem (1 - w)
    rw [passDepth] at h
    have e1 : passEnter w = 1 := by nlinarith [h1.1, h1.2, h2.1, h2.2]
    have e2 : passEnter (1 - w) = 1 := by rwa [e1, one_mul] at h
    rw [passEnter_eq_one_iff] at e1 e2
    exact ⟨e1, by linarith⟩
  · rintro ⟨h, h'⟩
    rw [passDepth, passEnter_eq_one_iff.2 h, passEnter_eq_one_iff.2 (by linarith : 1 / 3 ≤ 1 - w),
      one_mul]

/-- The cut has values in `[0, 1]`. -/
theorem passCut_mem (w : ℝ) : passCut w ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (passStep_mem w).1 (passStep_mem _).1,
    mul_le_one₀ (passStep_mem w).2 (passStep_mem _).1 (passStep_mem _).2⟩

/-- The cut is one on the middle third alone. -/
theorem passCut_eq_one_iff {w : ℝ} : passCut w = 1 ↔ w ∈ Icc (1 / 3 : ℝ) (2 / 3) := by
  constructor
  · intro h
    rcases passStep_or w with e | e <;> rw [passCut, e] at h <;>
      simp only [one_mul, mul_one] at h <;> rw [passStep_eq_one_iff] at h e <;>
      exact ⟨by linarith, by linarith⟩
  · rintro ⟨h, h'⟩
    rw [passCut, passStep_eq_one_iff.2 h, passStep_eq_one_iff.2 (by linarith : 1 / 3 ≤ 1 - w),
      one_mul]

/-- The cut is zero outside the unit interval. -/
theorem passCut_eq_zero {w : ℝ} (h : w ≤ 0 ∨ 1 ≤ w) : passCut w = 0 := by
  rcases h with h | h
  · rw [passCut, passStep_eq_zero_iff.2 h, zero_mul]
  · rw [passCut, passStep_eq_zero_iff.2 (by linarith : 1 - w ≤ 0), mul_zero]

/-- Outside the unit interval the angle is the parameter. -/
theorem passAngle_eq_of_depth_zero {w : ℝ} (h : w ≤ 0 ∨ 1 ≤ w) : passAngle w = w := by
  rw [passAngle, passCut_eq_zero h, mul_zero, add_zero]

/-- Nothing turns up to `0`. -/
theorem passTurn_eq_zero {w : ℝ} (h : w ≤ 0) : passTurn w = 0 := by
  rw [passTurn, passCut_eq_zero (Or.inl h), passStep_eq_one_iff.2 (by linarith : 1 / 3 ≤ 1 - w)]
  ring

/-- The turn is complete from `1` on. -/
theorem passTurn_eq_one {w : ℝ} (h : 1 ≤ w) : passTurn w = 1 := by
  rw [passTurn, passCut_eq_zero (Or.inr h), passStep_eq_zero_iff.2 (by linarith : 1 - w ≤ 0)]
  ring

/-- On the middle third the angle stands at `1 / 2`. -/
theorem passAngle_of_mem {w : ℝ} (h : w ∈ Icc (1 / 3 : ℝ) (2 / 3)) : passAngle w = 1 / 2 := by
  rw [passAngle, passCut_eq_one_iff.2 h]
  ring

/-- On the middle third the turn is the parameter. -/
theorem passTurn_of_mem {w : ℝ} (h : w ∈ Icc (1 / 3 : ℝ) (2 / 3)) : passTurn w = w := by
  rw [passTurn, passCut_eq_one_iff.2 h, passStep_eq_one_iff.2 (by linarith [h.2] : 1 / 3 ≤ 1 - w)]
  ring

/-- The derivative of the transition is not negative. -/
theorem deriv_passStep_nonneg (w : ℝ) : 0 ≤ deriv passStep w :=
  (show Monotone passStep from fun a b hab =>
    smoothTransition.monotone (by linarith)).deriv_nonneg

/-- The transition has its derivative. -/
theorem hasDerivAt_passStep (w : ℝ) : HasDerivAt passStep (deriv passStep w) w :=
  (contDiff_passStep.differentiable (by simp) w).hasDerivAt

/-- The cut has its derivative. -/
theorem hasDerivAt_passCut (w : ℝ) : HasDerivAt passCut (deriv passCut w) w :=
  (contDiff_passCut.differentiable (by simp) w).hasDerivAt

/-- The cut rises up to the middle and falls after it. -/
theorem mul_deriv_passCut_nonneg (w : ℝ) : 0 ≤ (1 / 2 - w) * deriv passCut w := by
  rcases lt_trichotomy w (1 / 2) with h | h | h
  · refine mul_nonneg (by linarith) ?_
    have he : passCut =ᶠ[𝓝 w] passStep := by
      filter_upwards [Iio_mem_nhds (show w < 2 / 3 by linarith)] with v hv
      rw [mem_Iio] at hv
      rw [passCut, passStep_eq_one_iff.2 (by linarith : 1 / 3 ≤ 1 - v), mul_one]
    rw [he.deriv_eq]
    exact deriv_passStep_nonneg w
  · simp [h]
  · refine mul_nonneg_of_nonpos_of_nonpos (by linarith) ?_
    have he : passCut =ᶠ[𝓝 w] fun v => passStep (1 - v) := by
      filter_upwards [Ioi_mem_nhds (show 1 / 3 < w by linarith)] with v hv
      rw [mem_Ioi] at hv
      rw [passCut, passStep_eq_one_iff.2 hv.le, one_mul]
    have hd : HasDerivAt (fun v => passStep (1 - v)) (deriv passStep (1 - w) * -1) w :=
      (hasDerivAt_passStep (1 - w)).comp w ((hasDerivAt_id w).const_sub 1)
    rw [he.deriv_eq, hd.deriv]
    linarith [deriv_passStep_nonneg (1 - w)]

/-- The derivative of the angle. -/
theorem hasDerivAt_passAngle (w : ℝ) :
    HasDerivAt passAngle (1 - passCut w + (1 / 2 - w) * deriv passCut w) w := by
  have h := (hasDerivAt_id' w).add (((hasDerivAt_id' w).const_sub (1 / 2)).mul
    (hasDerivAt_passCut w))
  exact h.congr_deriv (by ring)

/-- The angle does not fall, and stands only on the parallel. -/
theorem deriv_passAngle_nonneg (w : ℝ) :
    0 ≤ deriv passAngle w ∧ (deriv passAngle w = 0 → w ∈ Icc (1 / 3 : ℝ) (2 / 3)) := by
  rw [(hasDerivAt_passAngle w).deriv]
  have h1 := (passCut_mem w).2
  have h2 := mul_deriv_passCut_nonneg w
  exact ⟨by linarith, fun h => passCut_eq_one_iff.1 (by linarith)⟩

/-- The angle does not fall. -/
theorem monotone_passAngle : Monotone passAngle :=
  monotone_of_deriv_nonneg (contDiff_passAngle.differentiable (by simp))
    fun w => (deriv_passAngle_nonneg w).1

/-- Two parameters with one angle lie on the parallel. -/
theorem eq_of_passAngle_eq {w w' : ℝ} (h : w < w') (he : passAngle w = passAngle w') :
    w ∈ Icc (1 / 3 : ℝ) (2 / 3) ∧ w' ∈ Icc (1 / 3 : ℝ) (2 / 3) := by
  have hmid : ∀ v ∈ Ioo w w', v ∈ Icc (1 / 3 : ℝ) (2 / 3) := by
    intro v hv
    refine (deriv_passAngle_nonneg v).2 ?_
    have he' : passAngle =ᶠ[𝓝 v] fun _ => passAngle w := by
      filter_upwards [Ioo_mem_nhds hv.1 hv.2] with u hu
      exact le_antisymm (he ▸ monotone_passAngle hu.2.le) (monotone_passAngle hu.1.le)
    rw [he'.deriv_eq, deriv_const]
  have hc : Icc w w' ⊆ Icc (1 / 3 : ℝ) (2 / 3) := by
    rw [← closure_Ioo h.ne]
    exact closure_minimal hmid isClosed_Icc
  exact ⟨hc (left_mem_Icc.2 h.le), hc (right_mem_Icc.2 h.le)⟩

/-- Where a function with values in `[0, 1]` takes one of these values its derivative vanishes. -/
theorem deriv_eq_zero_of_mem_unit {f : ℝ → ℝ} (hf : ∀ v, f v ∈ Icc (0 : ℝ) 1) {w : ℝ}
    (h : f w = 0 ∨ f w = 1) : deriv f w = 0 := by
  rcases h with h | h
  · exact IsLocalMin.deriv_eq_zero (Eventually.of_forall fun v => h.le.trans (hf v).1)
  · exact IsLocalMax.deriv_eq_zero (Eventually.of_forall fun v => (hf v).2.trans h.ge)

/-- Where the depth is extreme its derivative vanishes. -/
theorem deriv_passDepth_eq_zero {w : ℝ} (h : passDepth w = 0 ∨ passDepth w = 1) :
    deriv passDepth w = 0 :=
  deriv_eq_zero_of_mem_unit passDepth_mem h

/-- On the meridian the angle is the parameter and on the parallel it stands. -/
theorem deriv_passAngle_of_depth {w : ℝ} :
    ((w ≤ 0 ∨ 1 ≤ w) → deriv passAngle w = 1) ∧
      (w ∈ Icc (1 / 3 : ℝ) (2 / 3) → deriv passAngle w = 0) := by
  rw [(hasDerivAt_passAngle w).deriv]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [passCut_eq_zero h,
      deriv_eq_zero_of_mem_unit passCut_mem (Or.inl (passCut_eq_zero h))]
    ring
  · rw [passCut_eq_one_iff.2 h,
      deriv_eq_zero_of_mem_unit passCut_mem (Or.inr (passCut_eq_one_iff.2 h))]
    ring

/-- On the meridian nothing turns and on the parallel the turn is the parameter. -/
theorem deriv_passTurn_of_depth {w : ℝ} :
    ((w ≤ 0 ∨ 1 ≤ w) → deriv passTurn w = 0) ∧
      (w ∈ Icc (1 / 3 : ℝ) (2 / 3) → deriv passTurn w = 1) := by
  have hd : HasDerivAt passTurn (1 * passCut w + w * deriv passCut w +
      -(deriv passStep (1 - w) * -1)) w :=
    ((hasDerivAt_id' w).mul (hasDerivAt_passCut w)).add
      (((hasDerivAt_passStep (1 - w)).comp w ((hasDerivAt_id w).const_sub 1)).const_sub 1)
  rw [hd.deriv]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h1 : deriv passStep (1 - w) = 0 := deriv_eq_zero_of_mem_unit passStep_mem (by
      rcases h with h | h
      · exact Or.inr (passStep_eq_one_iff.2 (by linarith))
      · exact Or.inl (passStep_eq_zero_iff.2 (by linarith)))
    rw [passCut_eq_zero h, h1, deriv_eq_zero_of_mem_unit passCut_mem (Or.inl (passCut_eq_zero h))]
    ring
  · have h1 : deriv passStep (1 - w) = 0 := deriv_eq_zero_of_mem_unit passStep_mem
      (Or.inr (passStep_eq_one_iff.2 (by linarith [h.2])))
    rw [passCut_eq_one_iff.2 h, h1,
      deriv_eq_zero_of_mem_unit passCut_mem (Or.inr (passCut_eq_one_iff.2 h))]
    ring

/-- The reflection of the arc. -/
theorem pass_one_sub (w : ℝ) :
    passAngle (1 - w) = 1 - passAngle w ∧ passTurn (1 - w) = 1 - passTurn w ∧
      passDepth (1 - w) = passDepth w := by
  have hs : passCut (1 - w) = passCut w := by
    rw [passCut, passCut, sub_sub_cancel, mul_comm]
  refine ⟨?_, ?_, by rw [passDepth, passDepth, sub_sub_cancel, mul_comm]⟩
  · rw [passAngle, passAngle, hs]
    ring
  · have key : (1 - passStep w) * (1 - passStep (1 - w)) = 0 := by
      rcases passStep_or w with e | e <;> rw [e] <;> ring
    rw [passTurn, passTurn, hs, sub_sub_cancel]
    simp only [passCut]
    linear_combination key

/-- On the first third the curve lies in the band. -/
theorem exists_mem_band_first {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1 / 3) :
    ∃ y ∈ Icc (-1 : ℝ) 1, passAngle w = 1 / 2 + (1 - passDepth w) * y / 2 ∧
      passTurn w = -(passDepth w * y) / 3 := by
  obtain ⟨n1, n2, hP⟩ := passEnter_parts w
  obtain ⟨s0, s1⟩ := passStep_mem w
  have hstep : passStep (1 - w) = 1 := passStep_eq_one_iff.2 (by linarith)
  have hdepth : passDepth w = passEnter w := by
    rw [passDepth, passEnter_eq_one_iff.2 (by linarith : 1 / 3 ≤ 1 - w), mul_one]
  refine ⟨-(3 * w * passStep w + (1 - 2 * w) * (1 - passStep w)), ⟨?_, by linarith⟩, ?_, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_right (show 3 * w ≤ 1 by linarith) s0,
      mul_le_mul_of_nonneg_right (show 1 - 2 * w ≤ 1 by linarith)
        (show 0 ≤ 1 - passStep w by linarith)]
  · rw [hdepth, passEnter, passAngle, passCut, hstep, mul_neg, one_sub_mul,
      div_mul_cancel₀ _ hP.ne']
    ring
  · rw [hdepth, passEnter, passTurn, passCut, hstep, mul_neg, div_mul_cancel₀ _ hP.ne']
    ring

/-- **Between the meridian and the parallel the curve lies in the band.** -/
theorem exists_mem_band {w : ℝ} (h : w ∈ Icc (0 : ℝ) (1 / 3) ∪ Icc (2 / 3 : ℝ) 1) :
    ∃ y ∈ Icc (-1 : ℝ) 1, ∃ k : ℤ, passAngle w = 1 / 2 + (1 - passDepth w) * y / 2 ∧
      passTurn w = -(passDepth w * y) / 3 + k := by
  rcases h with h | h
  · obtain ⟨y, hy, e1, e2⟩ := exists_mem_band_first h.1 h.2
    exact ⟨y, hy, 0, e1, by simp [e2]⟩
  · obtain ⟨y, hy, e1, e2⟩ := exists_mem_band_first (w := 1 - w) (by linarith [h.2])
      (by linarith [h.1])
    obtain ⟨p1, p2, p3⟩ := pass_one_sub w
    rw [p1, p3] at e1
    rw [p2, p3] at e2
    refine ⟨-y, ⟨by linarith [hy.2], by linarith [hy.1]⟩, 1, by linarith, ?_⟩
    push_cast
    linarith

end SkeinStructure.NullType

end
