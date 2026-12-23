import Canon.Other.Proofs.Knot.Sphere.Basic
import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# A one-bridge model of the `(-2, 3, 2n + 1)` pretzel knot

The tori `|z₂| = r` of the three-sphere in `ℂ²` fill it between two circles. The model knot
crosses the inner solid torus `|z₂| < 1/2` in a chord, goes down on one side along a path that
turns once along the inner circle, once across, `n` times along and once across, passes a bottom
arc and comes back up at a fixed point of the tori. In this form the exterior is the inner solid
torus less the chord with one disc attached.

## Main definitions

* `Canon.PretzelTwoThree.torusVector`
* `Canon.PretzelTwoThree.modelPoint`
* `Canon.PretzelTwoThree.modelKnot`

## Main results

* `Canon.PretzelTwoThree.sphereImage_modelKnot`
-/

noncomputable section

open Real Set Function
open scoped ContDiff Topology

namespace Canon.PretzelTwoThree

/-- The smooth step from zero at `a` to one at `b`. -/
def step (a b t : ℝ) : ℝ := smoothTransition ((t - a) / (b - a))

lemma contDiff_step (a b : ℝ) : ContDiff ℝ ∞ (step a b) :=
  smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

lemma step_of_le {a b t : ℝ} (hab : a < b) (h : t ≤ a) : step a b t = 0 :=
  smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

lemma step_of_ge {a b t : ℝ} (hab : a < b) (h : b ≤ t) : step a b t = 1 :=
  smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by linarith)]; linarith)

lemma step_pos {a b t : ℝ} (hab : a < b) (h : a < t) : 0 < step a b t :=
  smoothTransition.pos_of_pos (div_pos (by linarith) (by linarith))

lemma step_lt_one {a b t : ℝ} (hab : a < b) (h : t < b) : step a b t < 1 :=
  smoothTransition.lt_one_of_lt_one (by rw [div_lt_one (by linarith)]; linarith)

lemma step_nonneg (a b t : ℝ) : 0 ≤ step a b t := smoothTransition.nonneg _

lemma step_le_one (a b t : ℝ) : step a b t ≤ 1 := smoothTransition.le_one _

lemma step_strictMonoOn {a b : ℝ} (hab : a < b) : StrictMonoOn (step a b) (Icc a b) := by
  intro x hx y hy hxy
  have h : ∀ t ∈ Icc a b, (t - a) / (b - a) ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨div_nonneg (by linarith [ht.1]) (by linarith), by rw [div_le_one (by linarith)]; linarith [ht.2]⟩
  exact smoothTransition_strictMonoOn (h x hx) (h y hy)
    (div_lt_div_of_pos_right (by linarith) (by linarith))

/-- The point of the three-sphere at the angles `u` along the inner circle and `w` around it, with
signed distance `r` from it: `(√(1 - r²) e^(2πiu), r e^(2πiw))`. -/
def torusVector (u w r : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  !₂[√(1 - r ^ 2) * cos (2 * π * u), √(1 - r ^ 2) * sin (2 * π * u), r * cos (2 * π * w),
    r * sin (2 * π * w)]

lemma torusVector_sq {u w r : ℝ} (hr : r ^ 2 ≤ 1) :
    torusVector u w r 0 ^ 2 + torusVector u w r 1 ^ 2 + torusVector u w r 2 ^ 2 +
      torusVector u w r 3 ^ 2 = 1 := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 1 - r ^ 2 by linarith)
  have hu := Real.sin_sq_add_cos_sq (2 * π * u)
  have hw := Real.sin_sq_add_cos_sq (2 * π * w)
  simp only [torusVector, PiLp.toLp_apply, Matrix.cons_val]
  linear_combination h + √(1 - r ^ 2) ^ 2 * hu + r ^ 2 * hw

/-- The distance from the inner circle along the knot, signed. -/
def knotRadius (t : ℝ) : ℝ := 19 / 20 * sin (π * t)

lemma contDiff_knotRadius : ContDiff ℝ ∞ knotRadius := by unfold knotRadius; fun_prop

lemma abs_knotRadius_le (t : ℝ) : |knotRadius t| ≤ 19 / 20 := by
  rw [knotRadius, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 19 / 20)]
  exact mul_le_of_le_one_right (by norm_num) (abs_sin_le_one _)

lemma knotRadius_sq_lt_one (t : ℝ) : knotRadius t ^ 2 < 1 := by
  have := abs_knotRadius_le t
  rw [← sq_abs]
  nlinarith [abs_nonneg (knotRadius t)]

lemma hasDerivAt_knotRadius (t : ℝ) :
    HasDerivAt knotRadius (19 / 20 * (cos (π * t) * π)) t :=
  ((((hasDerivAt_id t).const_mul π).sin).const_mul _).congr_deriv (by simp)

/-- The sideways shift of the chord, by the signed distance from the inner circle. -/
def chordShift (r : ℝ) : ℝ := (step (1 / 10) (1 / 5) r - step (1 / 10) (1 / 5) (-r)) / 4

lemma contDiff_chordShift : ContDiff ℝ ∞ chordShift :=
  ((contDiff_step _ _).sub ((contDiff_step _ _).comp contDiff_neg)).div_const _

lemma chordShift_neg (r : ℝ) : chordShift (-r) = -chordShift r := by
  rw [chordShift, chordShift, neg_neg]; ring

lemma chordShift_of_abs_le {r : ℝ} (h : |r| ≤ 1 / 10) : chordShift r = 0 := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 h
  rw [chordShift, step_of_le (by norm_num) h₂, step_of_le (by norm_num) (by linarith)]
  norm_num

lemma chordShift_of_ge {r : ℝ} (h : 1 / 5 ≤ r) : chordShift r = 1 / 4 := by
  rw [chordShift, step_of_ge (by norm_num) h, step_of_le (by norm_num) (by linarith)]
  norm_num

/-- The share of the bottom arc that is passed. -/
def capShare (t : ℝ) : ℝ := step (9 / 20) (11 / 20) t

/-- The angle along the inner circle of the point of the model knot at the time `t`. -/
def longAngle (n : ℤ) (t : ℝ) : ℝ :=
  1 / 2 + chordShift (knotRadius t) * (1 - 2 * capShare t) + step (22 / 100) (25 / 100) t +
    n * step (30 / 100) (33 / 100) t

/-- The angle around the inner circle of the point of the model knot at the time `t`. -/
def shortAngle (t : ℝ) : ℝ :=
  1 / 4 + step (26 / 100) (29 / 100) t + step (34 / 100) (37 / 100) t + capShare t / 2

lemma contDiff_longAngle (n : ℤ) : ContDiff ℝ ∞ (longAngle n) := by
  have h₁ : ContDiff ℝ ∞ fun t => chordShift (knotRadius t) :=
    contDiff_chordShift.comp contDiff_knotRadius
  have h₂ : ContDiff ℝ ∞ capShare := contDiff_step _ _
  exact ((contDiff_const.add (h₁.mul (contDiff_const.sub (contDiff_const.mul h₂)))).add
    (contDiff_step _ _)).add (contDiff_const.mul (contDiff_step _ _))

lemma contDiff_shortAngle : ContDiff ℝ ∞ shortAngle :=
  ((contDiff_const.add (contDiff_step _ _)).add (contDiff_step _ _)).add
    ((contDiff_step _ _).div_const _)

/-- The model knot of `(-2, 3, 2n + 1)` on one period, in the ambient space of the sphere. -/
def modelVector (n : ℤ) (t : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  torusVector (longAngle n t) (shortAngle t) (knotRadius t)

lemma contDiff_modelVector (n : ℤ) : ContDiff ℝ ∞ (modelVector n) := by
  have hs : ContDiff ℝ ∞ fun t => √(1 - knotRadius t ^ 2) :=
    (contDiff_const.sub (contDiff_knotRadius.pow 2)).sqrt fun t =>
      (sub_pos.2 (knotRadius_sq_lt_one t)).ne'
  have hu := contDiff_longAngle n
  have hw := contDiff_shortAngle
  have hr := contDiff_knotRadius
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i <;> simp [modelVector, torusVector] <;> fun_prop

lemma knotRadius_add_one (t : ℝ) : knotRadius (t + 1) = -knotRadius t := by
  rw [knotRadius, knotRadius, mul_add, mul_one, sin_add_pi, mul_neg]

lemma abs_knotRadius_le_of_abs_le {t : ℝ} (h : |t| ≤ 1 / 40) : |knotRadius t| ≤ 1 / 10 := by
  have h₁ : |sin (π * t)| ≤ π * (1 / 40) := (Real.abs_sin_le_abs).trans (by
    rw [abs_mul, abs_of_pos pi_pos]; gcongr)
  rw [knotRadius, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 19 / 20)]
  nlinarith [pi_lt_d2, abs_nonneg (sin (π * t))]

/-- Near the middle of the chord a full period changes nothing. -/
lemma modelVector_add_one {n : ℤ} {t : ℝ} (h : |t| ≤ 1 / 40) :
    modelVector n (t + 1) = modelVector n t := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 h
  have hr := abs_knotRadius_le_of_abs_le h
  have e₁ : longAngle n t = 1 / 2 := by
    simp only [longAngle, chordShift_of_abs_le hr]
    rw [step_of_le (by norm_num) (by linarith), step_of_le (by norm_num) (by linarith)]
    ring
  have e₂ : longAngle n (t + 1) = 1 / 2 + ((1 + n : ℤ) : ℝ) := by
    simp only [longAngle, knotRadius_add_one, chordShift_neg, chordShift_of_abs_le hr]
    rw [step_of_ge (by norm_num) (by linarith), step_of_ge (by norm_num) (by linarith)]
    push_cast; ring
  have e₃ : shortAngle t = 1 / 4 := by
    simp only [shortAngle, capShare]
    rw [step_of_le (by norm_num) (by linarith), step_of_le (by norm_num) (by linarith),
      step_of_le (by norm_num) (by linarith)]
    ring
  have e₄ : shortAngle (t + 1) = 1 / 4 + 2 + 1 / 2 := by
    simp only [shortAngle, capShare]
    rw [step_of_ge (by norm_num) (by linarith), step_of_ge (by norm_num) (by linarith),
      step_of_ge (by norm_num) (by linarith)]
    ring
  have c₁ : cos (2 * π * (1 / 2 + ((1 + n : ℤ) : ℝ))) = cos (2 * π * (1 / 2)) := by
    rw [show 2 * π * (1 / 2 + ((1 + n : ℤ) : ℝ)) = 2 * π * (1 / 2) + (1 + n : ℤ) * (2 * π) by ring,
      cos_add_int_mul_two_pi]
  have c₂ : sin (2 * π * (1 / 2 + ((1 + n : ℤ) : ℝ))) = sin (2 * π * (1 / 2)) := by
    rw [show 2 * π * (1 / 2 + ((1 + n : ℤ) : ℝ)) = 2 * π * (1 / 2) + (1 + n : ℤ) * (2 * π) by ring,
      sin_add_int_mul_two_pi]
  have c₃ : cos (2 * π * (1 / 4 + 2 + 1 / 2)) = -cos (2 * π * (1 / 4)) := by
    rw [show 2 * π * (1 / 4 + 2 + 1 / 2) = 2 * π * (1 / 4) + (2 : ℤ) * (2 * π) + π by
      push_cast; ring, cos_add_pi, cos_add_int_mul_two_pi]
  have c₄ : sin (2 * π * (1 / 4 + 2 + 1 / 2)) = -sin (2 * π * (1 / 4)) := by
    rw [show 2 * π * (1 / 4 + 2 + 1 / 2) = 2 * π * (1 / 4) + (2 : ℤ) * (2 * π) + π by
      push_cast; ring, sin_add_pi, sin_add_int_mul_two_pi]
  simp only [modelVector, torusVector, e₁, e₂, e₃, e₄, c₁, c₂, c₃, c₄, knotRadius_add_one,
    neg_sq, neg_mul_neg]

lemma modelVector_three_ne_one (n : ℤ) (t : ℝ) : modelVector n t 3 ≠ 1 := fun h => by
  have h₁ := abs_knotRadius_le t
  have h₂ : |modelVector n t 3| ≤ |knotRadius t| := by
    simp only [modelVector, torusVector, PiLp.toLp_apply, Matrix.cons_val]
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)
  rw [h, abs_one] at h₂
  linarith

/-- The point of the sphere on the model knot at the time `t` of one period. -/
def modelPoint (n : ℤ) (t : ℝ) : SphereThree :=
  SphereThree.mk' (modelVector n (Int.fract t)) (torusVector_sq (knotRadius_sq_lt_one _).le)

/-- The model knot as a periodic curve in space. -/
def modelCurve (n : ℤ) (t : ℝ) : EuclideanSpace ℝ (Fin 3) := ofSphereThree (modelPoint n t)

lemma modelPoint_ne_northPole (n : ℤ) (t : ℝ) : modelPoint n t ≠ SphereThree.northPole := by
  rw [Ne, SphereThree.eq_northPole_iff]
  exact modelVector_three_ne_one n _

lemma periodic_modelCurve (n : ℤ) : Periodic (modelCurve n) 1 := fun t => by
  simp [modelCurve, modelPoint]

/-- Near a time the periodic curve is the smooth curve of one period, translated. -/
lemma eventually_modelVector_fract (n : ℤ) (t : ℝ) :
    ∀ᶠ s in 𝓝 t, modelVector n (Int.fract s) = modelVector n (s - ⌊t⌋) := by
  rcases (Int.fract_nonneg t).eq_or_lt with h | h
  · have ht : t = ⌊t⌋ := by have := Int.fract_add_floor t; linarith
    filter_upwards [Metric.ball_mem_nhds t (show (0 : ℝ) < 1 / 40 by norm_num)] with s hs
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
    rcases le_or_gt (⌊t⌋ : ℝ) s with hle | hlt
    · rw [Int.fract, Int.floor_eq_iff.2 ⟨hle, by linarith⟩]
    · rw [Int.fract, Int.floor_eq_iff.2 (show ((⌊t⌋ - 1 : ℤ) : ℝ) ≤ s ∧ _ from
        ⟨by push_cast; linarith, by push_cast; linarith⟩)]
      rw [show s - ((⌊t⌋ - 1 : ℤ) : ℝ) = s - ⌊t⌋ + 1 by push_cast; ring]
      exact modelVector_add_one (abs_le.2 ⟨by linarith, by linarith⟩)
  · have hI : t ∈ Ioo (⌊t⌋ : ℝ) (⌊t⌋ + 1) :=
      ⟨by have := Int.fract_add_floor t; linarith, Int.lt_floor_add_one _⟩
    filter_upwards [isOpen_Ioo.mem_nhds hI] with s hs
    rw [Int.fract, Int.floor_eq_iff.2 ⟨hs.1.le, hs.2⟩]

lemma contDiff_modelVector_fract (n : ℤ) :
    ContDiff ℝ ∞ fun t => modelVector n (Int.fract t) := by
  exact contDiff_iff_contDiffAt.2 fun t =>
    ((contDiff_modelVector n).comp (contDiff_id.sub contDiff_const)).contDiffAt.congr_of_eventuallyEq
      (eventually_modelVector_fract n t)

lemma contDiff_modelCurve (n : ℤ) : ContDiff ℝ ∞ (modelCurve n) := by
  have hv := contDiff_euclidean.1 (contDiff_modelVector_fract n)
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i <;> simp [modelCurve, modelPoint, ofSphereThree, SphereThree.mk'] <;>
    exact (hv _).div (contDiff_const.sub (hv 3)) fun t =>
      sub_ne_zero.2 (Ne.symm (modelVector_three_ne_one n _))

lemma exists_int_of_cos_sin {a b : ℝ} (hc : cos (2 * π * a) = cos (2 * π * b))
    (hs : sin (2 * π * a) = sin (2 * π * b)) : ∃ k : ℤ, a = b + k := by
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hc hs)
  exact ⟨k, by apply mul_left_cancel₀ two_pi_pos.ne'; linarith⟩

lemma sqrt_one_sub_knotRadius_pos (t : ℝ) : 0 < √(1 - knotRadius t ^ 2) :=
  sqrt_pos.2 (sub_pos.2 (knotRadius_sq_lt_one t))

/-- The fixed side of the knot avoids the moving side. -/
lemma angles_ne_of_symm {n : ℤ} {s : ℝ} (h0 : 0 < s) (h : s < 1 / 2) {k j : ℤ}
    (hu : longAngle n s = longAngle n (1 - s) + k) (hw : shortAngle s = shortAngle (1 - s) + j) :
    False := by
  have hR : knotRadius (1 - s) = knotRadius s := by
    rw [knotRadius, knotRadius, mul_sub, mul_one, sin_pi_sub]
  simp only [longAngle, hR] at hu
  simp only [shortAngle] at hw
  rw [step_of_ge (t := 1 - s) (by norm_num : (22 : ℝ) / 100 < 25 / 100) (by linarith),
    step_of_ge (t := 1 - s) (by norm_num : (30 : ℝ) / 100 < 33 / 100) (by linarith)] at hu
  rw [step_of_ge (t := 1 - s) (by norm_num : (26 : ℝ) / 100 < 29 / 100) (by linarith),
    step_of_ge (t := 1 - s) (by norm_num : (34 : ℝ) / 100 < 37 / 100) (by linarith)] at hw
  rcases le_or_gt s (9 / 20) with hs | hs
  · have c0 : capShare s = 0 := step_of_le (by norm_num) hs
    have c1 : capShare (1 - s) = 1 := step_of_ge (by norm_num) (by linarith)
    rw [c0, c1] at hu hw
    have hhalf : ∀ m : ℤ, ((m : ℝ)) ≠ 1 / 2 := fun m hm => by
      have h1 : ((2 * m : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by push_cast; linarith
      have := Int.cast_injective h1
      omega
    rcases le_or_gt s (26 / 100) with a | a
    · rw [step_of_le (by norm_num) a, step_of_le (t := s) (by norm_num) (by linarith)] at hw
      exact hhalf (-j - 2) (by push_cast; linarith)
    rcases le_or_gt s (29 / 100) with b | b
    · rw [step_of_le (t := s) (by norm_num : (30 : ℝ) / 100 < 33 / 100) (by linarith),
        step_of_ge (t := s) (by norm_num : (22 : ℝ) / 100 < 25 / 100) (by linarith)] at hu
      have hq : chordShift (knotRadius s) = 1 / 4 := chordShift_of_ge (by
        rw [knotRadius]
        nlinarith [Real.mul_le_sin (by positivity : 0 ≤ π * s)
          (by nlinarith [pi_pos] : π * s ≤ π / 2),
          show 2 / π * (π * s) = 2 * s by field_simp])
      rw [hq] at hu
      exact hhalf (n + k) (by push_cast; linarith)
    rcases le_or_gt s (34 / 100) with c | c
    · rw [step_of_ge (by norm_num) b.le, step_of_le (t := s) (by norm_num) c] at hw
      exact hhalf (-j - 1) (by push_cast; linarith)
    rcases le_or_gt s (37 / 100) with d | d
    · rw [step_of_ge (t := s) (by norm_num : (30 : ℝ) / 100 < 33 / 100) (by linarith),
        step_of_ge (t := s) (by norm_num : (22 : ℝ) / 100 < 25 / 100) (by linarith)] at hu
      have hq : chordShift (knotRadius s) = 1 / 4 := chordShift_of_ge (by
        rw [knotRadius]
        nlinarith [Real.mul_le_sin (by positivity : 0 ≤ π * s)
          (by nlinarith [pi_pos] : π * s ≤ π / 2),
          show 2 / π * (π * s) = 2 * s by field_simp])
      rw [hq] at hu
      exact hhalf k (by linarith)
    · rw [step_of_ge (t := s) (by norm_num : (26 : ℝ) / 100 < 29 / 100) (by linarith),
        step_of_ge (t := s) (by norm_num : (34 : ℝ) / 100 < 37 / 100) (by linarith)] at hw
      exact hhalf (-j) (by push_cast; linarith)
  · rw [step_of_ge (t := s) (by norm_num : (26 : ℝ) / 100 < 29 / 100) (by linarith),
      step_of_ge (t := s) (by norm_num : (34 : ℝ) / 100 < 37 / 100) (by linarith)] at hw
    have hlt : capShare s < capShare (1 - s) :=
      step_strictMonoOn (by norm_num) ⟨hs.le, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
    have h1 : 0 ≤ capShare s := step_nonneg _ _ _
    have h2 : capShare (1 - s) ≤ 1 := step_le_one _ _ _
    have hj : ((-1 : ℤ) : ℝ) < (j : ℝ) ∧ (j : ℝ) < ((0 : ℤ) : ℝ) :=
      ⟨by push_cast; linarith, by push_cast; linarith⟩
    have := Int.cast_lt.1 hj.1
    have := Int.cast_lt.1 hj.2
    omega

/-- The model knot is injective on a period. -/
lemma modelVector_injOn (n : ℤ) : InjOn (modelVector n) (Ico 0 1) := by
  intro s hs t ht he
  have hsin : ∀ {x : ℝ}, x ∈ Ico (0 : ℝ) 1 → 0 ≤ knotRadius x := fun hx =>
    mul_nonneg (by norm_num) (sin_nonneg_of_nonneg_of_le_pi (mul_nonneg pi_pos.le hx.1)
      (mul_le_of_le_one_right pi_pos.le hx.2.le))
  have e0 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 0) he
  have e1 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 1) he
  have e2 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 2) he
  have e3 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 3) he
  simp only [modelVector, torusVector, PiLp.toLp_apply, Matrix.cons_val] at e0 e1 e2 e3
  have hr : knotRadius s = knotRadius t := by
    have a := Real.sin_sq_add_cos_sq (2 * π * shortAngle s)
    have b := Real.sin_sq_add_cos_sq (2 * π * shortAngle t)
    have c2 := congrArg (· ^ 2) e2
    have c3 := congrArg (· ^ 2) e3
    simp only [mul_pow] at c2 c3
    have : knotRadius s ^ 2 = knotRadius t ^ 2 := by
      linear_combination c2 + c3 - knotRadius s ^ 2 * a + knotRadius t ^ 2 * b
    exact (sq_eq_sq₀ (hsin hs) (hsin ht)).1 this
  have hcase : s = t ∨ s = 1 - t := by
    have hh : sin (π * s) = sin (π * t) := by simpa [knotRadius] using hr
    have key : ∀ {x : ℝ}, x ∈ Ico (0 : ℝ) 1 → ∃ y ∈ Icc (0 : ℝ) (1 / 2),
        (x = y ∨ x = 1 - y) ∧ sin (π * x) = sin (π * y) := fun {x} hx => by
      rcases le_or_gt x (1 / 2) with h | h
      · exact ⟨x, ⟨hx.1, h⟩, .inl rfl, rfl⟩
      · exact ⟨1 - x, ⟨by linarith [hx.2], by linarith⟩, .inr (by ring), by
          rw [mul_sub, mul_one, sin_pi_sub]⟩
    obtain ⟨a, ha, ha', hsa⟩ := key hs
    obtain ⟨b, hb, hb', hsb⟩ := key ht
    have hab : π * a = π * b := Real.strictMonoOn_sin.injOn
      ⟨by nlinarith [pi_pos, ha.1], by nlinarith [pi_pos, ha.2]⟩
      ⟨by nlinarith [pi_pos, hb.1], by nlinarith [pi_pos, hb.2]⟩ (by rw [← hsa, ← hsb, hh])
    have := mul_left_cancel₀ pi_pos.ne' hab
    subst this
    rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl <;> norm_num
  refine hcase.elim id fun hst => ?_
  by_contra hne
  obtain ⟨k, hk⟩ := exists_int_of_cos_sin
    (mul_left_cancel₀ (sqrt_one_sub_knotRadius_pos s).ne' (e0.trans (by rw [hr])))
    (mul_left_cancel₀ (sqrt_one_sub_knotRadius_pos s).ne' (e1.trans (by rw [hr])))
  have hs0 : 0 < s := by linarith [ht.2]
  have hr0 : knotRadius s ≠ 0 := by
    have := sin_pos_of_pos_of_lt_pi (mul_pos pi_pos hs0) (mul_lt_of_lt_one_right pi_pos hs.2)
    rw [knotRadius]; positivity
  obtain ⟨j, hj⟩ := exists_int_of_cos_sin (mul_left_cancel₀ hr0 (e2.trans (by rw [hr])))
    (mul_left_cancel₀ hr0 (e3.trans (by rw [hr])))
  rcases lt_or_gt_of_ne hne with h | h
  · exact angles_ne_of_symm hs0 (by linarith)
      (show longAngle n s = longAngle n (1 - s) + (k : ℤ) by rw [hst, sub_sub_cancel]; exact hst ▸ hk)
      (show shortAngle s = shortAngle (1 - s) + (j : ℤ) by rw [hst, sub_sub_cancel]; exact hst ▸ hj)
  · have ht0 : 0 < t := by linarith [hs.2]
    refine angles_ne_of_symm ht0 (by linarith) (n := n) (k := -k) (j := -j) ?_ ?_
    · rw [show (1 : ℝ) - t = s from hst.symm, hk]; push_cast; ring
    · rw [show (1 : ℝ) - t = s from hst.symm, hj]; push_cast; ring

lemma hasDerivAt_shortAngle_half :
    HasDerivAt shortAngle (deriv (step (9 / 20) (11 / 20)) (1 / 2) / 2) (1 / 2) := by
  have h : ∀ a b : ℝ, a < b → b < 1 / 2 → HasDerivAt (step a b) 0 (1 / 2) := fun a b hab hb =>
    (hasDerivAt_const (1 / 2 : ℝ) (1 : ℝ)).congr_of_eventuallyEq
      (by filter_upwards [Ioi_mem_nhds hb] with x hx using step_of_ge hab (le_of_lt hx))
  have hc := (((contDiff_step (9 / 20) (11 / 20)).differentiable (by simp)) (1 / 2)).hasDerivAt
  refine ((((hasDerivAt_const (1 / 2 : ℝ) (1 / 4 : ℝ)).add (h _ _ ?_ ?_)).add (h _ _ ?_ ?_)).add
    (hc.div_const 2)).congr_deriv (by simp) <;> norm_num

lemma deriv_step_half : deriv (step (9 / 20) (11 / 20)) (1 / 2) = 20 := by
  have hd : HasDerivAt (fun t : ℝ => (t - 9 / 20) / (11 / 20 - 9 / 20)) 10 (1 / 2) :=
    (((hasDerivAt_id _).sub_const _).div_const _).congr_deriv (by norm_num)
  have hs := HasDerivAt.comp (h₂ := smoothTransition)
    (h := fun t : ℝ => (t - 9 / 20) / (11 / 20 - 9 / 20)) (1 / 2 : ℝ)
    (by rw [show ((1 : ℝ) / 2 - 9 / 20) / (11 / 20 - 9 / 20) = 1 / 2 by norm_num]
        exact smoothTransition_hasDerivAt_half) hd
  exact hs.deriv.trans (by norm_num)

lemma knotRadius_half : knotRadius (1 / 2) = 19 / 20 := by
  rw [knotRadius, show π * (1 / 2) = π / 2 by ring, sin_pi_div_two, mul_one]

/-- Stereographic projection does not hide a velocity: the coordinates in the sphere of a curve of
velocity zero have velocity zero. -/
lemma hasDerivAt_modelVector_zero {n : ℤ} {t : ℝ} (h : deriv (modelCurve n) t = 0) (i : Fin 4) :
    HasDerivAt (fun s => modelVector n (Int.fract s) i) 0 t := by
  have hc : HasDerivAt (modelCurve n) 0 t :=
    h ▸ ((contDiff_modelCurve n).differentiable (by simp) t).hasDerivAt
  have hφ : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => (toSphereThree p).1 i := by
    have hne : ∀ p : EuclideanSpace ℝ (Fin 3), sqLength p + 1 ≠ 0 :=
      fun p => (sqLength_add_one_pos p).ne'
    have hsq : ContDiff ℝ ∞ sqLength := by unfold sqLength; fun_prop
    fin_cases i <;> simp [toSphereThree, SphereThree.mk'] <;>
      exact ContDiff.div (by fun_prop) (hsq.add contDiff_const) hne
  have hcomp := (hφ.differentiable (by simp) (modelCurve n t)).hasFDerivAt.comp_hasDerivAt t hc
  rw [map_zero] at hcomp
  refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
  simp only [comp_apply, modelCurve, toSphereThree_ofSphereThree (modelPoint_ne_northPole n s)]
  rfl

lemma deriv_modelCurve_ne_zero (n : ℤ) (t : ℝ) : deriv (modelCurve n) t ≠ 0 := fun h => by
  have hk := eventually_modelVector_fract n t
  set k : ℝ := ((⌊t⌋ : ℤ) : ℝ)
  have hz : ∀ i, HasDerivAt (fun s => modelVector n (s - k) i) 0 t := fun i =>
    (hasDerivAt_modelVector_zero h i).congr_of_eventuallyEq
      (hk.mono fun s hs => (congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v i) hs).symm)
  have hx0 : 0 ≤ t - k := sub_nonneg.2 (Int.floor_le t)
  have hx1 : t - k < 1 := by have := Int.lt_floor_add_one t; linarith
  have hr : HasDerivAt (fun s => knotRadius (s - k)) (19 / 20 * (cos (π * (t - k)) * π)) t :=
    (hasDerivAt_knotRadius _).comp_sub_const t k
  have hsq : HasDerivAt (fun s => knotRadius (s - k) ^ 2) 0 t := by
    refine ((((hz 2).pow 2).add ((hz 3).pow 2)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => ?_)).congr_deriv (by simp)
    simp only [modelVector, torusVector, PiLp.toLp_apply, Matrix.cons_val, Pi.add_apply,
      Pi.pow_apply]
    linear_combination -knotRadius (s - k) ^ 2 * sin_sq_add_cos_sq (2 * π * shortAngle (s - k))
  have h0 := (hr.pow 2).unique hsq
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at h0
  have h3 : HasDerivAt (fun s => knotRadius (s - k) * sin (2 * π * shortAngle (s - k))) 0 t := hz 3
  have hπ := pi_pos
  rcases mul_eq_zero.1 h0 with a | a
  · have ha : knotRadius (t - k) = 0 := by simpa using a
    rw [knotRadius, mul_eq_zero, or_iff_right (by norm_num)] at ha
    have hx : t - k = 0 := by
      by_contra hne
      exact (sin_pos_of_pos_of_lt_pi (mul_pos hπ (lt_of_le_of_ne hx0 (Ne.symm hne)))
        (mul_lt_of_lt_one_right hπ hx1)).ne' ha
    rw [hx, mul_zero, cos_zero] at hr
    have hloc : HasDerivAt (fun s => knotRadius (s - k) * sin (2 * π * shortAngle (s - k)))
        (19 / 20 * (1 * π)) t := by
      refine hr.congr_of_eventuallyEq ?_
      filter_upwards [Metric.ball_mem_nhds t (show (0 : ℝ) < 1 / 5 by norm_num)] with s hs
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
      simp only [shortAngle, capShare]
      rw [step_of_le (by norm_num) (by linarith), step_of_le (by norm_num) (by linarith),
        step_of_le (by norm_num) (by linarith),
        show 2 * π * (1 / 4 + 0 + 0 + 0 / 2) = π / 2 by ring, sin_pi_div_two, mul_one]
    have := hloc.unique h3
    nlinarith
  · have ha : cos (π * (t - k)) = 0 := by
      rcases mul_eq_zero.1 a with b | b
      · norm_num at b
      · exact (mul_eq_zero.1 b).resolve_right hπ.ne'
    have hx : t - k = 1 / 2 := by
      have h1 : π * (t - k) = π * (1 / 2) := strictAntiOn_cos.injOn
        ⟨by positivity, mul_le_of_le_one_right hπ.le hx1.le⟩ ⟨by positivity, by linarith⟩
        (by rw [ha, show π * (1 / 2) = π / 2 by ring, cos_pi_div_two])
      exact mul_left_cancel₀ hπ.ne' h1
    have hw : HasDerivAt (fun s => shortAngle (s - k)) (20 / 2) t := by
      have := hasDerivAt_shortAngle_half
      rw [deriv_step_half, ← hx] at this
      exact this.comp_sub_const t k
    have hrad : HasDerivAt (fun s => knotRadius (s - k)) 0 t := hr.congr_deriv (by simp [ha])
    have hprod := hrad.mul ((hw.const_mul (2 * π)).sin)
    have hval : shortAngle (1 / 2) = 5 / 2 := by
      simp only [shortAngle, capShare]
      rw [step_of_ge (by norm_num) (by norm_num), step_of_ge (by norm_num) (by norm_num), step,
        show ((1 : ℝ) / 2 - 9 / 20) / (11 / 20 - 9 / 20) = 1 / 2 by norm_num, smoothTransition_half]
      norm_num
    have := hprod.unique h3
    rw [hx, knotRadius_half, hval, show 2 * π * (5 / 2) = π + (2 : ℕ) * (2 * π) by push_cast; ring,
      cos_add_nat_mul_two_pi, cos_pi] at this
    nlinarith

/-- The model of the `(-2, 3, 2n + 1)` pretzel knot. -/
def modelKnot (n : ℤ) : Knot :=
  ⟨{  numComponents := 1
      curve := fun _ => modelCurve n
      smooth := fun _ => contDiff_modelCurve n
      periodic := fun _ => periodic_modelCurve n
      deriv_ne_zero := fun _ => deriv_modelCurve_ne_zero n
      eq_imp := fun i j s t h => ⟨Subsingleton.elim _ _, ⌊t⌋ - ⌊s⌋, by
        have h' : modelVector n (Int.fract s) = modelVector n (Int.fract t) := by
          have h1 := congrArg Subtype.val (congrArg toSphereThree h)
          rwa [modelCurve, modelCurve, toSphereThree_ofSphereThree (modelPoint_ne_northPole n s),
            toSphereThree_ofSphereThree (modelPoint_ne_northPole n t)] at h1
        have := modelVector_injOn n ⟨Int.fract_nonneg s, Int.fract_lt_one s⟩
          ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩ h'
        rw [Int.fract, Int.fract] at this
        push_cast; linarith⟩ }, rfl⟩

lemma image_modelKnot (n : ℤ) : (modelKnot n).1.image = range (modelCurve n) :=
  Subset.antisymm (iUnion_subset fun _ => subset_rfl)
    (subset_iUnion_of_subset (0 : Fin 1) subset_rfl)

/-- In the sphere the model knot is the curve of one period. -/
theorem sphereImage_modelKnot (n : ℤ) :
    (modelKnot n).1.sphereImage = range (modelPoint n) := by
  rw [Link.sphereImage, image_modelKnot, ← range_comp]
  exact congrArg range (funext fun t => toSphereThree_ofSphereThree (modelPoint_ne_northPole n t))

end Canon.PretzelTwoThree

end
