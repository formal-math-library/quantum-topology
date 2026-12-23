/-
The direction of the trisecants of a long trefoil.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The angle of a chord of the long trefoil

In the long trefoil `(t³ - 3t, t⁴ - 4t², t⁵ - 10t)` the chord of two points in one plane
orthogonal to the first axis has, in that plane, the direction `(p u, -q u)`, where `u` is the
third parameter in the plane, `p u = u³ - 2u` and `q u = u⁴ - 3u² + 1`.  The vector
`(q u, p u)` turns clockwise as `u` grows; `chordAngle` is its continuous angle.

## Main results

* `SurfaceKnot.TwistSpun.sin_chordAngle`, `SurfaceKnot.TwistSpun.cos_chordAngle`;
* `SurfaceKnot.TwistSpun.strictAnti_chordAngle`;
* the values at `√3`, `1` and at the roots of `u³ - 3u = ±1`.
-/

noncomputable section

open Real Set

namespace SurfaceKnot.TwistSpun

/-- The first coordinate of the chord direction. -/
def chordP (u : ℝ) : ℝ := u ^ 3 - 2 * u

/-- The second coordinate of the chord direction, negated. -/
def chordQ (u : ℝ) : ℝ := u ^ 4 - 3 * u ^ 2 + 1

theorem hasDerivAt_chordP (u : ℝ) : HasDerivAt chordP (3 * u ^ 2 - 2) u := by
  have := (hasDerivAt_pow 3 u).sub ((hasDerivAt_id' u).const_mul 2)
  exact this.congr_deriv (by push_cast; ring)

theorem hasDerivAt_chordQ (u : ℝ) : HasDerivAt chordQ (4 * u ^ 3 - 6 * u) u := by
  have := ((hasDerivAt_pow 4 u).sub ((hasDerivAt_pow 2 u).const_mul 3)).add_const 1
  exact this.congr_deriv (by push_cast; ring)

theorem chordWronskian_eq (u : ℝ) :
    (3 * u ^ 2 - 2) * chordQ u - chordP u * (4 * u ^ 3 - 6 * u) = -((u ^ 2 - 1) ^ 3 + 3) := by
  simp only [chordP, chordQ]
  ring

theorem chordWronskian_neg (u : ℝ) :
    (3 * u ^ 2 - 2) * chordQ u - chordP u * (4 * u ^ 3 - 6 * u) < 0 := by
  rw [chordWronskian_eq]
  nlinarith [sq_nonneg u, sq_nonneg (u ^ 2 - 1), sq_nonneg (u ^ 2 - 2)]

/-- The squared length of the chord direction. -/
def chordNormSq (u : ℝ) : ℝ := chordP u ^ 2 + chordQ u ^ 2

theorem chordNormSq_pos (u : ℝ) : 0 < chordNormSq u := by
  refine lt_of_le_of_ne (by unfold chordNormSq; positivity) fun h => ?_
  have h' := h.symm
  unfold chordNormSq at h'
  have hp : chordP u = 0 := by nlinarith [sq_nonneg (chordP u), sq_nonneg (chordQ u)]
  have hq : chordQ u = 0 := by nlinarith [sq_nonneg (chordP u), sq_nonneg (chordQ u)]
  have := chordWronskian_neg u
  rw [hp, hq] at this
  linarith

/-- The speed at which the chord direction turns. -/
def chordSpeed (u : ℝ) : ℝ :=
  ((3 * u ^ 2 - 2) * chordQ u - chordP u * (4 * u ^ 3 - 6 * u)) / chordNormSq u

theorem chordSpeed_neg (u : ℝ) : chordSpeed u < 0 :=
  div_neg_of_neg_of_pos (chordWronskian_neg u) (chordNormSq_pos u)

theorem continuous_chordSpeed : Continuous chordSpeed :=
  Continuous.div (by unfold chordP chordQ; fun_prop)
    (by unfold chordNormSq chordP chordQ; fun_prop) fun u => (chordNormSq_pos u).ne'

/-- The continuous angle of `(q u, p u)` that is zero at zero. -/
def chordAngle (u : ℝ) : ℝ := ∫ s in (0 : ℝ)..u, chordSpeed s

@[simp] theorem chordAngle_zero : chordAngle 0 = 0 := intervalIntegral.integral_same

theorem hasDerivAt_chordAngle (u : ℝ) : HasDerivAt chordAngle (chordSpeed u) u :=
  intervalIntegral.integral_hasDerivAt_right (continuous_chordSpeed.intervalIntegrable _ _)
    (continuous_chordSpeed.stronglyMeasurableAtFilter _ _) continuous_chordSpeed.continuousAt

theorem continuous_chordAngle : Continuous chordAngle :=
  continuous_iff_continuousAt.2 fun u => (hasDerivAt_chordAngle u).continuousAt

theorem strictAnti_chordAngle : StrictAnti chordAngle :=
  strictAnti_of_deriv_neg (f := chordAngle) fun u => by
    rw [(hasDerivAt_chordAngle u).deriv]
    exact chordSpeed_neg u

theorem chordAngle_neg (u : ℝ) : chordAngle (-u) = -chordAngle u := by
  have h : ∀ x, HasDerivAt (fun y => chordAngle (-y) + chordAngle y) 0 x := fun x => by
    have h1 := (hasDerivAt_chordAngle (-x)).comp x (hasDerivAt_neg x)
    have h2 := h1.add (hasDerivAt_chordAngle x)
    have he : chordSpeed (-x) = chordSpeed x := by
      simp only [chordSpeed, chordNormSq, chordP, chordQ]
      ring_nf
    exact h2.congr_deriv (by rw [he]; ring)
  have := is_const_of_deriv_eq_zero (fun x => (h x).differentiableAt) (fun x => (h x).deriv) u 0
  simp only [neg_zero, chordAngle_zero, add_zero] at this
  linarith

/-- The components of the direction in the turning frame. -/
theorem chord_frame (u : ℝ) :
    chordQ u * sin (chordAngle u) = chordP u * cos (chordAngle u) ∧
      chordQ u * cos (chordAngle u) + chordP u * sin (chordAngle u) = √(chordNormSq u) := by
  have hn : ∀ x, HasDerivAt (fun y => √(chordNormSq y))
      ((chordP x * (3 * x ^ 2 - 2) + chordQ x * (4 * x ^ 3 - 6 * x)) / √(chordNormSq x)) x :=
    fun x => by
      have h1 : HasDerivAt chordNormSq
          (2 * (chordP x * (3 * x ^ 2 - 2) + chordQ x * (4 * x ^ 3 - 6 * x))) x := by
        have := ((hasDerivAt_chordP x).pow 2).add ((hasDerivAt_chordQ x).pow 2)
        exact this.congr_deriv (by push_cast; ring)
      exact (h1.sqrt (chordNormSq_pos x).ne').congr_deriv (by ring)
  have hne : ∀ x, √(chordNormSq x) ≠ 0 := fun x => (sqrt_pos.2 (chordNormSq_pos x)).ne'
  have hsq : ∀ x, √(chordNormSq x) ^ 2 = chordP x ^ 2 + chordQ x ^ 2 :=
    fun x => sq_sqrt (chordNormSq_pos x).le
  have hb : ∀ x, HasDerivAt (fun y =>
      (chordQ y * sin (chordAngle y) - chordP y * cos (chordAngle y)) / √(chordNormSq y)) 0 x :=
    fun x => by
      have h1 := (((hasDerivAt_chordQ x).mul (hasDerivAt_chordAngle x).sin).sub
        ((hasDerivAt_chordP x).mul (hasDerivAt_chordAngle x).cos)).div (hn x) (hne x)
      refine h1.congr_deriv ?_
      simp only [chordSpeed, Pi.mul_apply, Pi.sub_apply]
      have h := hne x
      have hN := (chordNormSq_pos x).ne'
      field_simp
      simp only [sq_sqrt (chordNormSq_pos x).le]
      simp only [chordNormSq]
      ring
  have ha : ∀ x, HasDerivAt (fun y =>
      (chordQ y * cos (chordAngle y) + chordP y * sin (chordAngle y)) / √(chordNormSq y)) 0 x :=
    fun x => by
      have h1 := (((hasDerivAt_chordQ x).mul (hasDerivAt_chordAngle x).cos).add
        ((hasDerivAt_chordP x).mul (hasDerivAt_chordAngle x).sin)).div (hn x) (hne x)
      refine h1.congr_deriv ?_
      simp only [chordSpeed, Pi.mul_apply, Pi.add_apply]
      have h := hne x
      have hN := (chordNormSq_pos x).ne'
      field_simp
      simp only [sq_sqrt (chordNormSq_pos x).le]
      simp only [chordNormSq]
      ring
  have hP : chordP 0 = 0 := by simp [chordP]
  have hQ : chordQ 0 = 1 := by simp [chordQ]
  have hN : √(chordNormSq 0) = 1 := by simp [chordNormSq, hP, hQ]
  constructor
  · have := is_const_of_deriv_eq_zero (fun x => (hb x).differentiableAt) (fun x => (hb x).deriv) u 0
    rw [hP, hQ, hN, chordAngle_zero] at this
    simp only [sin_zero, mul_zero, zero_mul, sub_self, zero_div] at this
    rw [div_eq_zero_iff] at this
    linarith [this.resolve_right (hne u)]
  · have := is_const_of_deriv_eq_zero (fun x => (ha x).differentiableAt) (fun x => (ha x).deriv) u 0
    rw [hP, hQ, hN, chordAngle_zero] at this
    simp only [cos_zero, sin_zero, one_mul, mul_zero, add_zero, div_one] at this
    rw [div_eq_one_iff_eq (hne u)] at this
    exact this

theorem sin_chordAngle (u : ℝ) : √(chordNormSq u) * sin (chordAngle u) = chordP u := by
  obtain ⟨h1, h2⟩ := chord_frame u
  linear_combination -(sin (chordAngle u)) * h2 + cos (chordAngle u) * h1 +
    chordP u * sin_sq_add_cos_sq (chordAngle u)

theorem cos_chordAngle (u : ℝ) : √(chordNormSq u) * cos (chordAngle u) = chordQ u := by
  obtain ⟨h1, h2⟩ := chord_frame u
  linear_combination -(cos (chordAngle u)) * h2 - sin (chordAngle u) * h1 +
    chordQ u * sin_sq_add_cos_sq (chordAngle u)

/-- The chord direction in the frame turned by `φ`. -/
theorem chord_mul_sin_sub (φ u : ℝ) :
    √(chordNormSq u) * sin (φ - chordAngle u) = sin φ * chordQ u - cos φ * chordP u := by
  rw [sin_sub]
  linear_combination sin φ * cos_chordAngle u - cos φ * sin_chordAngle u

/-- The chord direction in the frame turned by `φ`. -/
theorem chord_mul_cos_sub (φ u : ℝ) :
    √(chordNormSq u) * cos (φ - chordAngle u) = cos φ * chordQ u + sin φ * chordP u := by
  rw [cos_sub]
  linear_combination cos φ * cos_chordAngle u + sin φ * sin_chordAngle u

theorem chordP_neg_of_mem {u : ℝ} (hu : u ∈ Ioo 0 √2) : chordP u < 0 := by
  have h2 := sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have : chordP u = u * (u - √2) * (u + √2) := by simp only [chordP]; linear_combination u * h2
  rw [this]
  exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hu.1 (by linarith [hu.2]))
    (by linarith [hu.1, sqrt_nonneg (2 : ℝ)])

theorem chordP_pos_of_lt {u : ℝ} (hu : √2 < u) : 0 < chordP u := by
  have h2 := sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have : chordP u = u * (u - √2) * (u + √2) := by simp only [chordP]; linear_combination u * h2
  rw [this]
  have h0 := sqrt_nonneg (2 : ℝ)
  exact mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)

theorem chordAngle_mem_first {u : ℝ} (hu : u ∈ Ioo 0 √2) : chordAngle u ∈ Ioo (-π) 0 := by
  refine ⟨?_, by simpa using strictAnti_chordAngle hu.1⟩
  by_contra h
  obtain ⟨v, hv, hv'⟩ := intermediate_value_Icc' hu.1.le continuous_chordAngle.continuousOn
    (show -π ∈ Icc (chordAngle u) (chordAngle 0) from ⟨not_lt.1 h, by simp [pi_pos.le]⟩)
  have hv0 : v ≠ 0 := fun e => by simp [e, pi_ne_zero] at hv'
  have := sin_chordAngle v
  rw [hv'] at this
  simp only [sin_neg, sin_pi, neg_zero, mul_zero] at this
  have := chordP_neg_of_mem ⟨lt_of_le_of_ne hv.1 (Ne.symm hv0), hv.2.trans_lt hu.2⟩
  linarith

theorem chordAngle_sqrt_two : chordAngle √2 = -π := by
  have h0 : (0 : ℝ) < √2 := by positivity
  have hle : -π ≤ chordAngle √2 := by
    by_contra h
    obtain ⟨v, hv, hv'⟩ := intermediate_value_Icc' h0.le continuous_chordAngle.continuousOn
      (show -π ∈ Icc (chordAngle √2) (chordAngle 0) from ⟨(not_le.1 h).le, by simp [pi_pos.le]⟩)
    have hv0 : v ≠ 0 := fun e => by simp [e, pi_ne_zero] at hv'
    rcases eq_or_lt_of_le hv.2 with e | e
    · rw [e] at hv'; linarith [not_le.1 h]
    · linarith [(chordAngle_mem_first ⟨lt_of_le_of_ne hv.1 (Ne.symm hv0), e⟩).1]
  refine le_antisymm ?_ hle
  have hs : sin (chordAngle √2) = 0 := by
    have := sin_chordAngle √2
    have hp : chordP √2 = 0 := by
      simp only [chordP]; linear_combination √2 * sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    rw [hp, mul_eq_zero] at this
    exact this.resolve_left (sqrt_pos.2 (chordNormSq_pos _)).ne'
  obtain ⟨k, hk⟩ := sin_eq_zero_iff.1 hs
  have hneg : chordAngle √2 < 0 := by simpa using strictAnti_chordAngle h0
  have : (k : ℝ) < 0 := by nlinarith [pi_pos]
  have : k ≤ -1 := by
    have : k < 0 := by exact_mod_cast this
    omega
  have : (k : ℝ) ≤ -1 := by exact_mod_cast this
  nlinarith [pi_pos]

theorem chordAngle_mem_second {u : ℝ} (hu : √2 < u) : chordAngle u ∈ Ioo (-(2 * π)) (-π) := by
  refine ⟨?_, by simpa [chordAngle_sqrt_two] using strictAnti_chordAngle hu⟩
  by_contra h
  obtain ⟨v, hv, hv'⟩ := intermediate_value_Icc' hu.le continuous_chordAngle.continuousOn
    (show -(2 * π) ∈ Icc (chordAngle u) (chordAngle √2) from
      ⟨not_lt.1 h, by rw [chordAngle_sqrt_two]; linarith [pi_pos]⟩)
  have hv0 : v ≠ √2 := fun e => by
    rw [e, chordAngle_sqrt_two] at hv'; linarith [pi_pos]
  have := sin_chordAngle v
  rw [hv'] at this
  simp only [sin_neg, sin_two_pi, neg_zero, mul_zero] at this
  have := chordP_pos_of_lt (lt_of_le_of_ne hv.1 (Ne.symm hv0))
  linarith

/-- An angle in an interval of length `π` is known from the direction. -/
theorem chordAngle_eq_of_mem {u a T : ℝ} (hu : chordAngle u ∈ Ioo a (a + π))
    (hT : T ∈ Icc a (a + π))
    (h0 : chordP u * cos T = chordQ u * sin T) : chordAngle u = T := by
  have hs : sin (chordAngle u - T) = 0 := by
    have h := chord_mul_sin_sub T u
    have : √(chordNormSq u) * sin (T - chordAngle u) = 0 := by rw [h]; linarith
    rw [mul_eq_zero] at this
    rw [← neg_sub, sin_neg, this.resolve_left (sqrt_pos.2 (chordNormSq_pos _)).ne', neg_zero]
  have := (sin_eq_zero_iff_of_lt_of_lt (by linarith [hu.1, hT.2]) (by linarith [hu.2, hT.1])).1 hs
  linarith

theorem chordAngle_one : chordAngle 1 = -(3 * π / 4) := by
  have h2 : (1 : ℝ) < √2 := by
    rw [lt_sqrt zero_le_one]; norm_num
  have hm := chordAngle_mem_first ⟨one_pos, h2⟩
  refine chordAngle_eq_of_mem (a := -π) ⟨hm.1, by simpa using hm.2⟩
    ⟨by linarith [pi_pos], by linarith [pi_pos]⟩ ?_
  rw [show -(3 * π / 4) = π / 4 - π by ring, cos_sub_pi, sin_sub_pi, cos_pi_div_four,
    sin_pi_div_four]
  norm_num [chordP, chordQ]

theorem chordAngle_sqrt_three : chordAngle √3 = -(5 * π / 3) := by
  have h3 := sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have hm := chordAngle_mem_second (u := √3) (sqrt_lt_sqrt (by norm_num) (by norm_num))
  refine chordAngle_eq_of_mem (a := -(2 * π)) ⟨hm.1, by linarith [hm.2]⟩
    ⟨by linarith [pi_pos], by linarith [pi_pos]⟩ ?_
  rw [show -(5 * π / 3) = π / 3 - 2 * π by ring, cos_sub_two_pi, sin_sub_two_pi, cos_pi_div_three,
    sin_pi_div_three]
  have hP : chordP √3 = √3 := by simp only [chordP]; linear_combination √3 * h3
  have hQ : chordQ √3 = 1 := by simp only [chordQ]; linear_combination (√3 ^ 2) * h3
  rw [hP, hQ]
  ring

end SurfaceKnot.TwistSpun
