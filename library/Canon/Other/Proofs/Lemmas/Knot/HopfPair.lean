import Canon.Other.Proofs.Knot.Link.Basic
import Canon.Other.Proofs.Lemmas.Knot.GaussIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Two once-linked circles

The unit circle in the horizontal plane and a unit circle that rises through its centre have
Gauss double integral `4π`.
-/

noncomputable section

open Set MeasureTheory Real
open scoped RealInnerProductSpace

namespace Canon.HopfPair

open GaussIntegral

/-- The unit circle in the horizontal plane, run anticlockwise. -/
def horizontalCircle (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[cos (2 * π * t), sin (2 * π * t), 0]

/-- A unit circle in the plane `y = 0` that moves upwards at the origin when `t = 0`. -/
def verticalCircle (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[1 - cos (2 * π * t), 0, sin (2 * π * t)]

lemma contDiff_horizontalCircle : ContDiff ℝ 1 horizontalCircle :=
  contDiff_euclidean.2 fun j => by fin_cases j <;> simp [horizontalCircle] <;> fun_prop

lemma contDiff_verticalCircle : ContDiff ℝ 1 verticalCircle :=
  contDiff_euclidean.2 fun j => by fin_cases j <;> simp [verticalCircle] <;> fun_prop

lemma periodic_horizontalCircle : Function.Periodic horizontalCircle 1 := fun t => by
  ext j; fin_cases j <;> simp [horizontalCircle, mul_add, cos_add_two_pi, sin_add_two_pi]

lemma periodic_verticalCircle : Function.Periodic verticalCircle 1 := fun t => by
  ext j; fin_cases j <;> simp [verticalCircle, mul_add, cos_add_two_pi, sin_add_two_pi]

lemma horizontalCircle_ne_verticalCircle (s t : ℝ) : horizontalCircle s ≠ verticalCircle t := by
  intro h
  have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h
  have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) h
  have h2 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) h
  simp [horizontalCircle, verticalCircle] at h0 h1 h2
  have hs := sin_sq_add_cos_sq (2 * π * s)
  have ht := sin_sq_add_cos_sq (2 * π * t)
  rw [h1] at hs
  rw [← h2] at ht
  rcases sq_eq_one_iff.1 (by linarith : cos (2 * π * s) ^ 2 = 1) with a | a <;>
    rcases sq_eq_one_iff.1 (by linarith : cos (2 * π * t) ^ 2 = 1) with b | b <;> linarith

lemma deriv_horizontalCircle (t : ℝ) : deriv horizontalCircle t =
    !₂[-(2 * π * sin (2 * π * t)), 2 * π * cos (2 * π * t), 0] := by
  have h := (contDiff_horizontalCircle.differentiable one_ne_zero t).hasDerivAt
  have ha : HasDerivAt (fun u : ℝ => 2 * π * u) (2 * π) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * π)
  ext j
  have hj := ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt t h)
  refine hj.unique ?_
  fin_cases j
  · exact ha.cos.congr_deriv (by simp [mul_comm])
  · exact ha.sin.congr_deriv (by simp [mul_comm])
  · exact hasDerivAt_const t (0 : ℝ)

/-- The vertical unit vector. -/
def up : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1

lemma norm_up : ‖up‖ = 1 := by simp [up]

lemma inner_up (p : EuclideanSpace ℝ (Fin 3)) : ⟪up, p⟫ = p 2 := by
  simp [up, EuclideanSpace.inner_single_left]

lemma triple_up (r q : EuclideanSpace ℝ (Fin 3)) : triple up r q = r 0 * q 1 - r 1 * q 0 := by
  simp [triple_def, up]

lemma isPole_up {t : ℝ} (h : 0 ≤ sin (2 * π * t)) :
    IsPole horizontalCircle verticalCircle up t := fun s => by
  have hn := norm_pos_iff.2 (sub_ne_zero.2 (horizontalCircle_ne_verticalCircle s t).symm)
  rw [inner_up]
  have e : (verticalCircle t - horizontalCircle s) 2 = sin (2 * π * t) := by
    simp [horizontalCircle, verticalCircle]
  rw [e]
  linarith

lemma isPole_down {t : ℝ} (h : sin (2 * π * t) ≤ 0) :
    IsPole horizontalCircle verticalCircle (-up) t := fun s => by
  have hn := norm_pos_iff.2 (sub_ne_zero.2 (horizontalCircle_ne_verticalCircle s t).symm)
  rw [inner_neg_left, inner_up]
  have e : (verticalCircle t - horizontalCircle s) 2 = sin (2 * π * t) := by
    simp [horizontalCircle, verticalCircle]
  rw [e]
  linarith

lemma polePotential_down (r q : EuclideanSpace ℝ (Fin 3)) (hr : r 2 = 0) :
    polePotential (-up) r q = -polePotential up r q := by
  rw [polePotential, polePotential, inner_neg_left, inner_up, hr]
  simp [triple_def]
  ring

lemma polePotential_up (r q : EuclideanSpace ℝ (Fin 3)) (hr : r 2 = 0) :
    polePotential up r q = (r 0 * q 1 - r 1 * q 0) / (r 0 ^ 2 + r 1 ^ 2) := by
  rw [polePotential, inner_up, hr, add_zero, triple_up, ← sq, ← real_inner_self_eq_norm_sq,
    inner_fin_three, hr]
  simp [sq]

lemma primitive_of_eq_centre {δ : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ} (h : δ t = 0) :
    primitive horizontalCircle δ up t = -(2 * π) := by
  rw [primitive, intervalIntegral.integral_congr (g := fun _ => -(2 * π)) fun s _ => ?_]
  · simp
  · rw [polePotential_up _ _ (by simp [h, horizontalCircle]), deriv_horizontalCircle, h]
    simp [horizontalCircle]
    linear_combination (-(2 * π)) * sin_sq_add_cos_sq (2 * π * s)

lemma primitive_of_eq_outside {δ : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ} (hv : δ t = !₂[2, 0, 0]) :
    primitive horizontalCircle δ up t = 0 := by
  have hden : ∀ s : ℝ, 2 - cos (2 * π * s) ≠ 0 := fun s => by
    have := cos_le_one (2 * π * s); linarith
  have hd : ∀ s, HasDerivAt (fun u => arctan (sin (2 * π * u) / (2 - cos (2 * π * u))))
      (polePotential up (δ t - horizontalCircle s) (deriv horizontalCircle s))
      s := fun s => by
    have ha : HasDerivAt (fun u : ℝ => 2 * π * u) (2 * π) s := by
      simpa using (hasDerivAt_id s).const_mul (2 * π)
    refine ((ha.sin.div (ha.cos.const_sub 2) (hden s)).arctan).congr_deriv ?_
    rw [polePotential_up _ _ (by rw [hv]; simp [horizontalCircle]), deriv_horizontalCircle, hv]
    have h0 := hden s
    have h1 : (2 - cos (2 * π * s)) ^ 2 + sin (2 * π * s) ^ 2 ≠ 0 := by positivity
    simp [horizontalCircle]
    field_simp
    try ring
  have hi : IntervalIntegrable (fun s => polePotential up
      (δ t - horizontalCircle s) (deriv horizontalCircle s)) volume 0 1 := by
    refine Continuous.intervalIntegrable ?_ 0 1
    have hq := contDiff_horizontalCircle.continuous_deriv le_rfl
    have hc := contDiff_horizontalCircle.continuous
    simp only [polePotential, triple_def]
    have hne : ∀ s, δ t - horizontalCircle s ≠ 0 := fun s => by
      intro h0
      have e0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h0
      simp [hv, horizontalCircle] at e0
      exact hden s e0
    have hpole : ∀ s, ‖δ t - horizontalCircle s‖ + ⟪up, δ t - horizontalCircle s⟫ ≠ 0 := fun s => by
      rw [inner_up]
      simp [hv, horizontalCircle]
      intro h0
      exact hne s (by rw [hv, ← h0]; rfl)
    fun_prop (disch := intro s; exact mul_ne_zero (norm_ne_zero_iff.2 (hne s)) (hpole s))
  rw [primitive, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s) hi]
  simp

lemma primitive_down {δ : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ} (ht : δ t 2 = 0) :
    primitive horizontalCircle δ (-up) t = -primitive horizontalCircle δ up t := by
  rw [primitive, primitive, ← intervalIntegral.integral_neg]
  exact intervalIntegral.integral_congr fun s _ =>
    polePotential_down _ _ (by simp [horizontalCircle, ht])

open scoped ContDiff in
/-- The positive Hopf link built from the two circles. -/
def hopfLink : Link where
  numComponents := 2
  curve := ![horizontalCircle, verticalCircle]
  smooth i := by
    fin_cases i <;> refine contDiff_euclidean.2 fun j => ?_ <;> fin_cases j <;>
      simp [horizontalCircle, verticalCircle] <;> fun_prop
  periodic i := by
    fin_cases i
    · exact periodic_horizontalCircle
    · exact periodic_verticalCircle
  deriv_ne_zero i t := by
    fin_cases i
    · intro h
      change deriv horizontalCircle t = 0 at h
      rw [deriv_horizontalCircle] at h
      have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h
      have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) h
      simp [pi_ne_zero] at h0 h1
      have := sin_sq_add_cos_sq (2 * π * t)
      simp [h0, h1] at this
    · intro h
      have hd := ((contDiff_verticalCircle.differentiable one_ne_zero) t).hasDerivAt
      change deriv verticalCircle t = 0 at h
      rw [h] at hd
      have ha : HasDerivAt (fun u : ℝ => 2 * π * u) (2 * π) t := by
        simpa using (hasDerivAt_id t).const_mul (2 * π)
      have h0 := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt t hd).unique
        (ha.cos.const_sub 1)
      have h2 := ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt t hd).unique
        ha.sin
      simp [pi_ne_zero] at h0 h2
      have := sin_sq_add_cos_sq (2 * π * t)
      simp [h0, h2] at this
  eq_imp i j s t h := by
    have key : ∀ a b, cos (2 * π * a) = cos (2 * π * b) → sin (2 * π * a) = sin (2 * π * b) →
        ∃ k : ℤ, b = a + k := fun a b hc hs => by
      obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp (Real.Angle.cos_sin_inj hc hs :
        ((2 * π * a : ℝ) : Real.Angle) = ((2 * π * b : ℝ) : Real.Angle))
      refine ⟨-k, ?_⟩
      have hp : (2 * π) ≠ 0 := by positivity
      push_cast
      apply mul_left_cancel₀ hp
      linear_combination -hk
    fin_cases i <;> fin_cases j
    · refine ⟨rfl, key s t ?_ ?_⟩
      · simpa [horizontalCircle] using congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h
      · simpa [horizontalCircle] using congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) h
    · exact absurd h (horizontalCircle_ne_verticalCircle s t)
    · exact absurd h.symm (horizontalCircle_ne_verticalCircle t s)
    · refine ⟨rfl, key s t ?_ ?_⟩
      · simpa [verticalCircle] using congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h
      · simpa [verticalCircle] using congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) h

/-- The double integral of the two circles is `4π`. -/
theorem integral_density :
    ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, density horizontalCircle verticalCircle s t = 4 * π := by
  have hJ := continuous_inner_integral contDiff_horizontalCircle contDiff_verticalCircle
    horizontalCircle_ne_verticalCircle
  rw [← intervalIntegral.integral_add_adjacent_intervals (hJ.intervalIntegrable 0 (1 / 2))
    (hJ.intervalIntegrable (1 / 2) 1),
    integral_density_eq_primitive_sub contDiff_horizontalCircle contDiff_verticalCircle
      periodic_horizontalCircle horizontalCircle_ne_verticalCircle norm_up (by norm_num)
      fun t ht => isPole_up <| sin_nonneg_of_nonneg_of_le_pi
        (mul_nonneg (by positivity) ht.1) (by nlinarith [ht.2, pi_pos]),
    integral_density_eq_primitive_sub contDiff_horizontalCircle contDiff_verticalCircle
      periodic_horizontalCircle horizontalCircle_ne_verticalCircle (a := -up)
      (by rw [norm_neg, norm_up]) (by norm_num) fun t ht => isPole_down <| by
        have h2 : sin (2 * π * t) = -sin (2 * π - 2 * π * t) := by rw [sin_two_pi_sub, neg_neg]
        rw [h2, neg_nonpos]
        exact sin_nonneg_of_nonneg_of_le_pi (by nlinarith [ht.2, pi_pos])
          (by nlinarith [ht.1, pi_pos]),
    primitive_down (t := 1) (by simp [verticalCircle]), primitive_down (t := 1 / 2) (by
      simp only [verticalCircle, show 2 * π * (1 / 2) = π by ring, sin_pi]; simp), primitive_of_eq_outside (t := 1 / 2) (by
      rw [verticalCircle, show 2 * π * (1 / 2) = π by ring, cos_pi, sin_pi]; norm_num),
    show primitive horizontalCircle verticalCircle up 1 =
      primitive horizontalCircle verticalCircle up 0 by simp [primitive, periodic_verticalCircle.eq],
    primitive_of_eq_centre (t := 0) (by ext j; fin_cases j <;> simp [verticalCircle])]
  ring

end Canon.HopfPair
