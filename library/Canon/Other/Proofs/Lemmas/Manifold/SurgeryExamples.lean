import Canon.Other.Proofs.Lemmas.Analysis.TurnAngle
import Canon.Other.Proofs.Lemmas.Knot.CircleFraming
import Canon.Other.Proofs.Lemmas.Knot.CirclePlusFraming
import Canon.Other.Proofs.Lemmas.Manifold.FullTwist
import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Example links for surgery moves

Two concentric circles and the crescent that a band makes from them, with the polar chart in
which that band is flat, and a Hopf link in standard position for a twist.
-/

noncomputable section

open Real
open scoped ContDiff

namespace Canon.SurgeryExamples

/-- A smooth step from `-1` to `1`. -/
def step (u : ℝ) : ℝ := 2 * smoothTransition (2 * u + 1 / 2) - 1

lemma contDiff_step : ContDiff ℝ ∞ step := by unfold step; fun_prop

lemma step_of_le {u : ℝ} (h : u ≤ -(1/4)) : step u = -1 := by
  rw [step, smoothTransition.zero_of_nonpos (by linarith : 2 * u + 1 / 2 ≤ 0)]; norm_num

lemma step_of_ge {u : ℝ} (h : 1/4 ≤ u) : step u = 1 := by
  rw [step, smoothTransition.one_of_one_le (by linarith : 1 ≤ 2 * u + 1 / 2)]; norm_num

lemma hasDerivAt_expNegInvGlue {x : ℝ} (hx : 0 < x) :
    HasDerivAt expNegInvGlue (exp (-x⁻¹) * (x ^ 2)⁻¹) x := by
  have h : HasDerivAt (fun y : ℝ => exp (-y⁻¹)) (exp (-x⁻¹) * (x ^ 2)⁻¹) x := by
    simpa using (hasDerivAt_inv hx.ne').neg.exp
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds hx] with y hy
  simp [expNegInvGlue, hy.not_ge]

lemma hasDerivAt_step_zero : ∃ d, 0 < d ∧ HasDerivAt step d 0 := by
  have hp : (0:ℝ) < expNegInvGlue (1/2) := expNegInvGlue.pos_of_pos (by norm_num)
  have h1 := hasDerivAt_expNegInvGlue (by norm_num : (0:ℝ) < 1/2)
  set d := exp (-(1/2:ℝ)⁻¹) * ((1/2:ℝ) ^ 2)⁻¹ with hd
  have hd0 : 0 < d := by positivity
  have h2 : HasDerivAt (fun y : ℝ => expNegInvGlue (1 - y)) (-d) (1/2) := by
    have := HasDerivAt.comp (1/2 : ℝ) (h := fun y : ℝ => 1 - y)
      (by norm_num; simpa using h1 : HasDerivAt expNegInvGlue d (1 - 1/2))
      ((hasDerivAt_id _).const_sub 1)
    simpa [Function.comp_def] using this
  have h3 : HasDerivAt smoothTransition (d / (2 * expNegInvGlue (1/2))) (1/2) := by
    have := h1.div (h1.add h2) (smoothTransition.pos_denom (1/2)).ne'
    refine this.congr_deriv ?_
    simp only [Pi.add_apply]
    rw [show (1:ℝ) - 1/2 = 1/2 by norm_num]
    field_simp
    ring
  refine ⟨2 * (d / (2 * expNegInvGlue (1/2)) * 2), by positivity, ?_⟩
  have h4 : HasDerivAt (fun u : ℝ => 2 * u + 1 / 2) 2 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).const_mul 2).add_const (1/2:ℝ)
  have := ((HasDerivAt.comp (0:ℝ) (h := fun u : ℝ => 2 * u + 1/2)
    (by simpa using h3) h4).const_mul 2).sub_const 1
  unfold step; simpa [Function.comp_def] using this

lemma smoothTransition_gt_half {x : ℝ} (h : 1/2 < x) : 1/2 < smoothTransition x := by
  have := smoothTransition_lt_half (x := 1 - x) (by linarith)
  rw [smoothTransition, div_lt_div_iff₀ (smoothTransition.pos_denom _) two_pos] at this
  rw [smoothTransition, div_lt_div_iff₀ two_pos (smoothTransition.pos_denom _)]
  simp only [sub_sub_cancel] at this
  linarith

lemma step_pos {u : ℝ} (h : 0 < u) : 0 < step u := by
  have := smoothTransition_gt_half (x := 2 * u + 1 / 2) (by linarith)
  unfold step; linarith

lemma step_neg {u : ℝ} (h : u < 0) : step u < 0 := by
  have := smoothTransition_lt_half (x := 2 * u + 1 / 2) (by linarith)
  unfold step; linarith

/-- The chart: polar coordinates with exponential radius. -/
def chart (q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[exp (q 0) * cos (arctan (q 1)), exp (q 0) * sin (arctan (q 1)), q 2]

/-- Its left inverse on the half-space. -/
def unchart (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[log (p 0 ^ 2 + p 1 ^ 2) / 2, p 1 / p 0, p 2]

lemma unchart_chart (q : EuclideanSpace ℝ (Fin 3)) : unchart (chart q) = q := by
  ext i
  fin_cases i <;> simp [unchart, chart]
  · rw [show (exp (q 0) * cos (arctan (q 1))) ^ 2 + (exp (q 0) * sin (arctan (q 1))) ^ 2
      = exp (q 0) ^ 2 * (sin (arctan (q 1)) ^ 2 + cos (arctan (q 1)) ^ 2) by ring,
      sin_sq_add_cos_sq, mul_one, log_pow, log_exp]
    simp
  · rw [mul_div_mul_left _ _ (exp_pos _).ne', ← tan_eq_sin_div_cos, tan_arctan]

lemma contDiff_chart : ContDiff ℝ ∞ chart := by
  have h : ∀ i : Fin 3, ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  refine contDiff_euclidean.2 fun j => ?_
  fin_cases j <;> simp [chart]
  · exact (contDiff_exp.comp (h 0)).mul (contDiff_cos.comp (contDiff_arctan.comp (h 1)))
  · exact (contDiff_exp.comp (h 0)).mul (contDiff_sin.comp (contDiff_arctan.comp (h 1)))
  · exact h 2

lemma fderiv_chart_injective (q : EuclideanSpace ℝ (Fin 3)) :
    Function.Injective (fderiv ℝ chart q) := by
  have hx : chart q 0 ≠ 0 := by
    simp [chart, exp_ne_zero, (cos_arctan_pos (q 1)).ne']
  have hne : chart q 0 ^ 2 + chart q 1 ^ 2 ≠ 0 := by positivity
  have h : ∀ i : Fin 3, DifferentiableAt ℝ (fun p : EuclideanSpace ℝ (Fin 3) => p i) (chart q) :=
    fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt
  have hu : DifferentiableAt ℝ unchart (chart q) := by
    refine differentiableAt_euclidean.2 fun j => ?_
    fin_cases j <;> simp [unchart]
    · exact DifferentiableAt.mul_const
        (DifferentiableAt.log (((h 0).pow 2).add ((h 1).pow 2)) hne) _
    · simp only [div_eq_mul_inv]; exact (h 1).mul ((h 0).inv hx)
    · exact h 2
  have hc := fderiv_comp q hu (contDiff_chart.differentiable (by simp) q)
  rw [show unchart ∘ chart = id from funext unchart_chart, fderiv_id] at hc
  exact Function.LeftInverse.injective fun v => (DFunLike.congr_fun hc v).symm

/-- The radial coordinate of the slid component. -/
def crescentRadius (t : ℝ) : ℝ := exp (step (cos (2 * π * t)))

/-- The angular coordinate of the slid component. -/
def crescentAngle (t : ℝ) : ℝ := π + 3 * π / 4 * sin (2 * π * t)

/-- The closed curve made from two concentric circles by a band. -/
def crescent (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[crescentRadius t * cos (crescentAngle t), crescentRadius t * sin (crescentAngle t), 0]

lemma contDiff_crescent : ContDiff ℝ ∞ crescent := by
  have hr : ContDiff ℝ ∞ crescentRadius :=
    contDiff_exp.comp (contDiff_step.comp (contDiff_cos.comp (contDiff_const.mul contDiff_id)))
  have ha : ContDiff ℝ ∞ crescentAngle := by unfold crescentAngle; fun_prop
  refine contDiff_euclidean.2 fun j => ?_
  fin_cases j <;> simp [crescent]
  · exact hr.mul (contDiff_cos.comp ha)
  · exact hr.mul (contDiff_sin.comp ha)
  · exact contDiff_const

lemma crescent_periodic : Function.Periodic crescent 1 := fun t => by
  simp [crescent, crescentRadius, crescentAngle, mul_add]

lemma deriv_crescent_ne_zero (t : ℝ) : deriv crescent t ≠ 0 := by
  intro h0
  have hl : HasDerivAt (fun u : ℝ => 2 * π * u) (2 * π) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * π)
  have hθ : HasDerivAt crescentAngle (3 * π / 4 * (cos (2 * π * t) * (2 * π))) t :=
    ((hl.sin).const_mul _).const_add _
  have hρ : HasDerivAt crescentRadius
      (crescentRadius t * (deriv step (cos (2 * π * t)) * (-sin (2 * π * t) * (2 * π)))) t :=
    (((contDiff_step.differentiable (by simp) _).hasDerivAt.comp t hl.cos).exp)
  have hd := ((contDiff_crescent.differentiable (by simp)) t).hasDerivAt
  rw [h0] at hd
  have hx := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt t hd
  have hy := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt t hd
  simp [Function.comp_def, crescent] at hx hy
  have ex := hx.unique (hρ.mul hθ.cos)
  have ey := hy.unique (hρ.mul hθ.sin)
  have hρ0 : crescentRadius t ≠ 0 := exp_ne_zero _
  have hcs := sin_sq_add_cos_sq (crescentAngle t)
  have e1 : crescentRadius t * (3 * π / 4 * (cos (2 * π * t) * (2 * π))) = 0 := by
    linear_combination sin (crescentAngle t) * ex - cos (crescentAngle t) * ey -
      crescentRadius t * (3 * π / 4 * (cos (2 * π * t) * (2 * π))) * hcs
  have e2 :
      crescentRadius t * (deriv step (cos (2 * π * t)) * (-sin (2 * π * t) * (2 * π))) = 0 := by
    linear_combination -cos (crescentAngle t) * ex - sin (crescentAngle t) * ey -
      crescentRadius t * (deriv step (cos (2 * π * t)) * (-sin (2 * π * t) * (2 * π))) * hcs
  have hc : cos (2 * π * t) = 0 := by simpa [hρ0, pi_ne_zero] using e1
  obtain ⟨d, hd0, hd'⟩ := hasDerivAt_step_zero
  rw [hc, hd'.deriv] at e2
  have hs : sin (2 * π * t) = 0 := by simpa [hρ0, pi_ne_zero, hd0.ne'] using e2
  simpa [hc, hs] using sin_sq_add_cos_sq (2 * π * t)

lemma crescent_eq_imp {s t : ℝ} (h : crescent s = crescent t) : ∃ k : ℤ, t = s + k := by
  have hx : crescentRadius s * cos (crescentAngle s) =
      crescentRadius t * cos (crescentAngle t) := by
    simpa [crescent] using congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h
  have hy : crescentRadius s * sin (crescentAngle s) =
      crescentRadius t * sin (crescentAngle t) := by
    simpa [crescent] using congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) h
  have hr : crescentRadius s = crescentRadius t := by
    refine (sq_eq_sq₀ (show 0 ≤ crescentRadius s from (exp_pos _).le) (exp_pos _).le).1 ?_
    show crescentRadius s ^ 2 = crescentRadius t ^ 2
    linear_combination (crescentRadius s * cos (crescentAngle s) +
      crescentRadius t * cos (crescentAngle t)) * hx + (crescentRadius s * sin (crescentAngle s) +
      crescentRadius t * sin (crescentAngle t)) * hy -
      crescentRadius s ^ 2 * sin_sq_add_cos_sq (crescentAngle s) +
      crescentRadius t ^ 2 * sin_sq_add_cos_sq (crescentAngle t)
  have ht0 : crescentRadius t ≠ 0 := exp_ne_zero _
  rw [hr] at hx hy
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp
    (Real.Angle.cos_sin_inj (mul_left_cancel₀ ht0 hx) (mul_left_cancel₀ ht0 hy))
  have hp := pi_pos
  have b1 := abs_le.1 (abs_sin_le_one (2 * π * s))
  have b2 := abs_le.1 (abs_sin_le_one (2 * π * t))
  have hk1 : (-1 : ℝ) < k := by unfold crescentAngle at hk; nlinarith
  have hk2 : (k : ℝ) < 1 := by unfold crescentAngle at hk; nlinarith
  have hk0 : k = 0 := by
    have : (-1 : ℤ) < k := by exact_mod_cast hk1
    have : k < 1 := by exact_mod_cast hk2
    omega
  have hsin : sin (2 * π * s) = sin (2 * π * t) := by
    unfold crescentAngle at hk
    rw [hk0] at hk
    push_cast at hk
    apply mul_left_cancel₀ (by positivity : (3 * π / 4 : ℝ) ≠ 0)
    linarith
  have hst : step (cos (2 * π * s)) = step (cos (2 * π * t)) := exp_injective hr
  have hcos : cos (2 * π * s) = cos (2 * π * t) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (show cos (2 * π * s) ^ 2 = cos (2 * π * t) ^ 2 by
      rw [cos_sq', cos_sq', hsin]) with h | h
    · exact h
    · rcases lt_trichotomy (cos (2 * π * t)) 0 with hc | hc | hc
      · have := step_neg hc; have := step_pos (u := cos (2 * π * s)) (by linarith); linarith
      · simpa [hc] using h
      · have := step_pos hc; have := step_neg (u := cos (2 * π * s)) (by linarith); linarith
  exact exists_int_of_cos_sin hcos hsin

/-- A horizontal circle about the vertical axis. -/
def circle (r z t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[r * cos (2 * π * t), r * sin (2 * π * t), z]

/-- The vertical unit vector. -/
def ez : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1

lemma contDiff_circle (r z : ℝ) : ContDiff ℝ ∞ (circle r z) := by
  refine contDiff_euclidean.2 fun j => ?_
  fin_cases j <;> simp [circle] <;> fun_prop

lemma circle_periodic (r z : ℝ) : Function.Periodic (circle r z) 1 := fun t => by
  simp [circle, mul_add]

lemma deriv_circle (r z t : ℝ) : deriv (circle r z) t =
    !₂[r * (-sin (2 * π * t) * (2 * π)), r * (cos (2 * π * t) * (2 * π)), 0] := by
  have hl : HasDerivAt (fun u : ℝ => 2 * π * u) (2 * π) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * π)
  have hd := ((contDiff_circle r z).differentiable (by simp) t).hasDerivAt
  have hj := fun j : Fin 3 => (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt t hd
  have h0 := hj 0
  have h1 := hj 1
  have h2 := hj 2
  simp [Function.comp_def, circle] at h0 h1 h2
  ext j
  fin_cases j
  · simpa [circle] using h0.unique (hl.cos.const_mul r)
  · simpa [circle] using h1.unique (hl.sin.const_mul r)
  · simpa [circle] using h2.unique (hasDerivAt_const t z)

lemma deriv_circle_ne_zero {r : ℝ} (hr : r ≠ 0) (z t : ℝ) : deriv (circle r z) t ≠ 0 := by
  intro h
  rw [deriv_circle] at h
  have h0 : sin (2 * π * t) = 0 := by
    simpa [hr, pi_ne_zero] using congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h
  have h1 : cos (2 * π * t) = 0 := by
    simpa [hr, pi_ne_zero] using congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) h
  simpa [h0, h1] using sin_sq_add_cos_sq (2 * π * t)

lemma circle_eq_imp {r r' z z' s t : ℝ} (hr : 0 < r) (hr' : 0 < r')
    (h : circle r z s = circle r' z' t) : r = r' ∧ z = z' ∧ ∃ k : ℤ, t = s + k := by
  have hx : r * cos (2 * π * s) = r' * cos (2 * π * t) := by
    simpa [circle] using congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h
  have hy : r * sin (2 * π * s) = r' * sin (2 * π * t) := by
    simpa [circle] using congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) h
  have hz : z = z' := by
    simpa [circle] using congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) h
  have hrr : r = r' := by
    refine (sq_eq_sq₀ hr.le hr'.le).1 ?_
    linear_combination (r * cos (2 * π * s) + r' * cos (2 * π * t)) * hx +
      (r * sin (2 * π * s) + r' * sin (2 * π * t)) * hy -
      r ^ 2 * sin_sq_add_cos_sq (2 * π * s) + r' ^ 2 * sin_sq_add_cos_sq (2 * π * t)
  subst hrr
  exact ⟨rfl, hz, exists_int_of_cos_sin (mul_left_cancel₀ hr.ne' hx) (mul_left_cancel₀ hr.ne' hy)⟩

/-- The two components before the slide. -/
def beforeCurve : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 3) :=
  ![circle (exp (-1)) 0, circle (exp 1) (-3)]

/-- Two unlinked horizontal circles, framed vertically. -/
def before : SpatialFramedLink where
  numComponents := 2
  curve := beforeCurve
  smooth i := by fin_cases i <;> exact contDiff_circle _ _
  periodic i := by fin_cases i <;> exact circle_periodic _ _
  deriv_ne_zero i t := by fin_cases i <;> exact deriv_circle_ne_zero (exp_ne_zero _) _ _
  eq_imp i j s t h := by
    fin_cases i <;> fin_cases j <;>
      first
      | exact ⟨rfl, (circle_eq_imp (exp_pos _) (exp_pos _) h).2.2⟩
      | (have := (circle_eq_imp (exp_pos _) (exp_pos _) h).2.1; norm_num at this)
  framing _ _ := ez
  isFraming i := ⟨contDiff_const, fun _ => rfl, fun t c h => by
    have hh := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) h
    fin_cases i <;> simp [beforeCurve, deriv_circle, ez] at hh⟩

lemma crescent_two (t : ℝ) : crescent t 2 = 0 := by simp [crescent]

lemma deriv_crescent_two (t : ℝ) : deriv crescent t 2 = 0 := by
  have hd := ((contDiff_crescent.differentiable (by simp)) t).hasDerivAt
  have h := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt t hd
  simp [Function.comp_def, crescent_two] at h
  exact (h.unique (hasDerivAt_const t 0))

/-- The two components after the slide. -/
def afterCurve : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 3) := ![crescent, circle (exp 1) (-3)]

lemma crescent_ne_circle (s t : ℝ) : crescent s ≠ circle (exp 1) (-3) t := fun h => by
  have := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) h
  simp [crescent, circle] at this

lemma afterCurve_eq_imp : ∀ i j : Fin 2, ∀ s t, afterCurve i s = afterCurve j t →
    i = j ∧ ∃ k : ℤ, t = s + k :=
  Fin.forall_fin_two.2
    ⟨Fin.forall_fin_two.2 ⟨fun _ _ h => ⟨rfl, crescent_eq_imp h⟩,
      fun s t h => absurd h (crescent_ne_circle s t)⟩,
    Fin.forall_fin_two.2 ⟨fun s t h => absurd h.symm (crescent_ne_circle t s),
      fun _ _ h => ⟨rfl, (circle_eq_imp (exp_pos _) (exp_pos _) h).2.2⟩⟩⟩

/-- The crescent and the outer circle, framed vertically. -/
def after : SpatialFramedLink where
  numComponents := 2
  curve := afterCurve
  smooth i := by fin_cases i <;> [exact contDiff_crescent; exact contDiff_circle _ _]
  periodic i := by fin_cases i <;> [exact crescent_periodic; exact circle_periodic _ _]
  deriv_ne_zero i t := by
    fin_cases i <;> [exact deriv_crescent_ne_zero t; exact deriv_circle_ne_zero (exp_ne_zero _) _ _]
  eq_imp := afterCurve_eq_imp
  framing _ _ := ez
  isFraming i := ⟨contDiff_const, fun _ => rfl, fun t c h => by
    have hh := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) h
    fin_cases i <;> simp [afterCurve, deriv_circle, deriv_crescent_two, ez] at hh⟩

lemma circle_eq_of_angle (r z α : ℝ) :
    circle r z (α / (2 * π)) = !₂[r * cos α, r * sin α, z] := by
  rw [circle, mul_div_cancel₀ _ (by positivity : (2 * π : ℝ) ≠ 0)]

lemma fderiv_chart_ez (q : EuclideanSpace ℝ (Fin 3)) : fderiv ℝ chart q ez = ez := by
  have h : HasDerivAt (fun s : ℝ => chart (q + s • ez)) (fderiv ℝ chart q ez) 0 :=
    ((contDiff_chart.differentiable (by simp) q).hasFDerivAt).comp_hasDerivAt_of_eq (0 : ℝ)
      (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ez).const_add q) (by simp)
  have e : (fun s : ℝ => chart (q + s • ez)) = fun s => chart q + s • ez := by
    funext s; ext i; fin_cases i <;> simp [chart, ez]
  rw [e] at h
  exact h.unique (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ez).const_add (chart q))

lemma pushOff_before (s : ℝ) : before.pushOff (1 : Fin 2) s = circle (exp 1) (-3 + s) := by
  funext t
  ext i
  fin_cases i <;> simp [SpatialFramedLink.pushOff, before, beforeCurve, circle, ez]

/-- A third circle, high above the others. -/
def raisedFarCircle : ℝ → EuclideanSpace ℝ (Fin 3) := circle (exp 1) 5

/-- The framings of three components, vertical, the last of double length. -/
def threeFraming : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 3) :=
  ![fun _ => ez, fun _ => ez, fun _ => (2 : ℝ) • ez]

/-- The two circles and a third high above them. -/
def threeBefore : SpatialFramedLink where
  numComponents := 3
  curve := ![circle (exp (-1)) 0, circle (exp 1) (-3), raisedFarCircle]
  smooth i := by fin_cases i <;> exact contDiff_circle _ _
  periodic i := by fin_cases i <;> exact circle_periodic _ _
  deriv_ne_zero i t := by fin_cases i <;> exact deriv_circle_ne_zero (exp_ne_zero _) _ _
  eq_imp i j s t h := by
    fin_cases i <;> fin_cases j <;>
      first
      | exact ⟨rfl, (circle_eq_imp (exp_pos _) (exp_pos _) h).2.2⟩
      | (have := (circle_eq_imp (exp_pos _) (exp_pos _) h).2.1; norm_num at this)
  framing := threeFraming
  isFraming i := by
    fin_cases i <;> exact ⟨contDiff_const, fun _ => rfl, fun t c h => by
      have hh := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) h
      simp [threeFraming, raisedFarCircle, deriv_circle, ez] at hh⟩

lemma crescent_ne_raisedFarCircle (s t : ℝ) : crescent s ≠ raisedFarCircle t := fun h => by
  have := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) h
  simp [crescent, raisedFarCircle, circle] at this

/-- The crescent, the outer circle and the circle high above them. -/
def threeAfter : SpatialFramedLink where
  numComponents := 3
  curve := ![crescent, circle (exp 1) (-3), raisedFarCircle]
  smooth i := by
    fin_cases i <;> [exact contDiff_crescent; exact contDiff_circle _ _; exact contDiff_circle _ _]
  periodic i := by
    fin_cases i <;> [exact crescent_periodic; exact circle_periodic _ _; exact circle_periodic _ _]
  deriv_ne_zero i t := by
    fin_cases i <;> [exact deriv_crescent_ne_zero t; exact deriv_circle_ne_zero (exp_ne_zero _) _ _;
      exact deriv_circle_ne_zero (exp_ne_zero _) _ _]
  eq_imp i j s t h := by
    fin_cases i <;> fin_cases j <;>
      first
      | exact ⟨rfl, crescent_eq_imp h⟩
      | exact absurd h (crescent_ne_circle _ _)
      | exact absurd h.symm (crescent_ne_circle _ _)
      | exact absurd h (crescent_ne_raisedFarCircle _ _)
      | exact absurd h.symm (crescent_ne_raisedFarCircle _ _)
      | exact ⟨rfl, (circle_eq_imp (exp_pos _) (exp_pos _) h).2.2⟩
      | (have := (circle_eq_imp (exp_pos _) (exp_pos _) h).2.1; norm_num at this)
  framing := threeFraming
  isFraming i := by
    fin_cases i <;> exact ⟨contDiff_const, fun _ => rfl, fun t c h => by
      have hh := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) h
      simp [threeFraming, raisedFarCircle, deriv_circle, deriv_crescent_two, ez] at hh⟩

lemma pushOff_threeBefore (s : ℝ) :
    threeBefore.pushOff (1 : Fin 3) s = circle (exp 1) (-3 + s) := by
  funext t
  ext i
  fin_cases i <;> simp [SpatialFramedLink.pushOff, threeBefore, threeFraming, circle, ez]

/-- The link with no components. -/
def emptyLink : SpatialFramedLink where
  numComponents := 0
  curve i := i.elim0
  smooth i := i.elim0
  periodic i := i.elim0
  deriv_ne_zero i := i.elim0
  eq_imp i := i.elim0
  framing i := i.elim0
  isFraming i := i.elim0

lemma range_horizontalCircle : Set.range HopfPair.horizontalCircle =
    {q : EuclideanSpace ℝ (Fin 3) | q 0 ^ 2 + q 1 ^ 2 = 1 ∧ q 2 = 0} := by
  ext q
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨by simp [HopfPair.horizontalCircle], by simp [HopfPair.horizontalCircle]⟩
  · rintro ⟨h, h2⟩
    have hne : (⟨q 0, q 1⟩ : ℂ) ≠ 0 := by
      intro e
      simp [Complex.ext_iff] at e
      simp [e.1, e.2] at h
    have hn : ‖(⟨q 0, q 1⟩ : ℂ)‖ = 1 := by
      rw [Complex.norm_def, Complex.normSq_mk, ← sq, ← sq, h, sqrt_one]
    refine ⟨Complex.arg ⟨q 0, q 1⟩ / (2 * π), ?_⟩
    rw [HopfPair.horizontalCircle, mul_div_cancel₀ _ (by positivity : (2 * π : ℝ) ≠ 0)]
    ext j
    fin_cases j <;> simp [Complex.cos_arg hne, Complex.sin_arg, hn, h2]

/-- A circle of radius two in the plane `y = 0`, rising through the origin. -/
def strand (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[2 - 2 * cos (2 * π * t), 0, 2 * sin (2 * π * t)]

/-- The framing of the strand, normal to its plane. -/
def ey : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1

lemma contDiff_strand : ContDiff ℝ ∞ strand :=
  contDiff_euclidean.2 fun j => by fin_cases j <;> simp [strand] <;> fun_prop

lemma strand_periodic : Function.Periodic strand 1 := fun t => by simp [strand, mul_add]

lemma deriv_strand (t : ℝ) : deriv strand t =
    !₂[2 * (sin (2 * π * t) * (2 * π)), 0, 2 * (cos (2 * π * t) * (2 * π))] := by
  have hl : HasDerivAt (fun u : ℝ => 2 * π * u) (2 * π) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * π)
  have hd := (contDiff_strand.differentiable (by simp) t).hasDerivAt
  ext j
  refine ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt t hd).unique ?_
  fin_cases j
  · exact ((hl.cos.const_mul 2).const_sub 2).congr_deriv (by simp)
  · exact hasDerivAt_const t (0 : ℝ)
  · exact (hl.sin.const_mul 2).congr_deriv (by simp)

lemma deriv_strand_ne_zero (t : ℝ) : deriv strand t ≠ 0 := fun h => by
  rw [deriv_strand] at h
  have h0 : sin (2 * π * t) = 0 := by
    simpa [pi_ne_zero] using congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h
  have h1 : cos (2 * π * t) = 0 := by
    simpa [pi_ne_zero] using congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) h
  simpa [h0, h1] using sin_sq_add_cos_sq (2 * π * t)

lemma strand_eq_imp {s t : ℝ} (h : strand s = strand t) : ∃ k : ℤ, t = s + k := by
  have hc : cos (2 * π * s) = cos (2 * π * t) := by
    simpa [strand] using congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h
  have hs : sin (2 * π * s) = sin (2 * π * t) := by
    simpa [strand] using congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) h
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp (Real.Angle.cos_sin_inj hc hs)
  refine ⟨-k, ?_⟩
  push_cast
  apply mul_left_cancel₀ (by positivity : (2 * π : ℝ) ≠ 0)
  linear_combination -hk

lemma strand_notMem_twistWall (t : ℝ) : strand t ∉ twistWall := fun ⟨h, hz⟩ => by
  have hz' : (2 * sin (2 * π * t)) ^ 2 ≤ 1 :=
    (sq_le_one_iff_abs_le_one _).2 (by simpa [strand] using hz)
  simp [strand] at h
  have := sin_sq_add_cos_sq (2 * π * t)
  rcases h with h | h <;> nlinarith [cos_le_one (2 * π * t)]

lemma horizontalCircle_ne_strand (s t : ℝ) : HopfPair.horizontalCircle s ≠ strand t := fun h =>
  strand_notMem_twistWall t <| h ▸
    ⟨by simp [HopfPair.horizontalCircle], by simp [HopfPair.horizontalCircle]⟩

lemma horizontalCircle_eq_imp {s t : ℝ}
    (h : HopfPair.horizontalCircle s = HopfPair.horizontalCircle t) : ∃ k : ℤ, t = s + k :=
  ((Link.unlink 1).eq_imp (0 : Fin 1) (0 : Fin 1) s t <|
    (congrFun (CircleFraming.curve_unlink_one _) s).trans <|
      h.trans (congrFun (CircleFraming.curve_unlink_one _) t).symm).2

lemma contDiff_horizontalCircle : ContDiff ℝ ∞ HopfPair.horizontalCircle :=
  CircleFraming.curve_unlink_one (0 : Fin 1) ▸ (Link.unlink 1).smooth (0 : Fin 1)

lemma deriv_horizontalCircle_ne_zero (t : ℝ) : deriv HopfPair.horizontalCircle t ≠ 0 :=
  CircleFraming.curve_unlink_one (0 : Fin 1) ▸ (Link.unlink 1).deriv_ne_zero (0 : Fin 1) t

/-- The two curves of a Hopf link in standard position. -/
def hopfCurve : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 3) := ![HopfPair.horizontalCircle, strand]

lemma hopfCurve_eq_imp : ∀ i j : Fin 2, ∀ s t, hopfCurve i s = hopfCurve j t →
    i = j ∧ ∃ k : ℤ, t = s + k :=
  Fin.forall_fin_two.2
    ⟨Fin.forall_fin_two.2 ⟨fun _ _ h => ⟨rfl, horizontalCircle_eq_imp h⟩,
      fun s t h => absurd h (horizontalCircle_ne_strand s t)⟩,
    Fin.forall_fin_two.2 ⟨fun s t h => absurd h.symm (horizontalCircle_ne_strand t s),
      fun _ _ h => ⟨rfl, strand_eq_imp h⟩⟩⟩

/-- A Hopf link: the unit circle of framing number `-1` and a strand through its disc. -/
def hopf : SpatialFramedLink where
  numComponents := 2
  curve := hopfCurve
  smooth := Fin.forall_fin_two.2 ⟨contDiff_horizontalCircle, contDiff_strand⟩
  periodic := Fin.forall_fin_two.2 ⟨HopfPair.periodic_horizontalCircle, strand_periodic⟩
  deriv_ne_zero := Fin.forall_fin_two.2 ⟨deriv_horizontalCircle_ne_zero, deriv_strand_ne_zero⟩
  eq_imp := hopfCurve_eq_imp
  framing := ![CircleFraming.twistField, fun _ => ey]
  isFraming := Fin.forall_fin_two.2
    ⟨CircleFraming.isFraming_twistField, contDiff_const, fun _ => rfl, fun t c h => by
      have hh := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) h
      simp [hopfCurve, deriv_strand, ey] at hh⟩

lemma framingNumber_hopf : hopf.framingNumber (0 : Fin 2) = -1 :=
  hopf.framingNumber_eq_of_hasPushOffLinking (0 : Fin 2) CircleFraming.hasPushOffLinking_twistField

/-- The Hopf link `hopf` with the framing of the circle changed to `1`. -/
def plusHopf : SpatialFramedLink where
  toLink := hopf.toLink
  framing := ![CircleFraming.untwistedField, fun _ => ey]
  isFraming := Fin.forall_fin_two.2
    ⟨by
      have h := CircleFraming.plusUnknot.isFraming ⟨0, Nat.one_pos⟩
      rw [show CircleFraming.plusUnknot.curve ⟨0, Nat.one_pos⟩ = HopfPair.horizontalCircle from
        CircleFraming.curve_unlink_one _] at h
      exact h, hopf.isFraming (1 : Fin 2)⟩

lemma framingNumber_plusHopf : plusHopf.framingNumber (0 : Fin 2) = 1 :=
  plusHopf.framingNumber_eq_of_hasPushOffLinking (0 : Fin 2) <| by
    have h := CircleFraming.plusUnknot.hasPushOffLinking_framingNumber
      (⟨0, Nat.one_pos⟩ : Fin CircleFraming.plusUnknot.numComponents)
    rw [CircleFraming.framingNumber_plusUnknot,
      show CircleFraming.plusUnknot.curve ⟨0, Nat.one_pos⟩ = HopfPair.horizontalCircle from
        CircleFraming.curve_unlink_one _] at h
    exact h

/-- The parallel copy of the strand a quarter beside it, running in the opposite direction. -/
def returnStrand (t : ℝ) : EuclideanSpace ℝ (Fin 3) := strand (-t) + (1 / 4 : ℝ) • ey

lemma returnStrand_notMem_twistWall (t : ℝ) : returnStrand t ∉ twistWall := fun ⟨h, hz⟩ => by
  have hz' : (2 * sin (2 * π * t)) ^ 2 ≤ 1 :=
    (sq_le_one_iff_abs_le_one _).2 (by simpa [returnStrand, strand, ey] using hz)
  simp [returnStrand, strand, ey] at h
  nlinarith [cos_le_one (2 * π * t), sin_sq_add_cos_sq (2 * π * t)]

lemma contDiff_returnStrand : ContDiff ℝ ∞ returnStrand :=
  (contDiff_strand.comp contDiff_neg).add contDiff_const

lemma deriv_returnStrand (t : ℝ) : deriv returnStrand t = -deriv strand (-t) :=
  ((contDiff_strand.differentiable (by simp) (-t)).hasDerivAt.scomp t
    (hasDerivAt_neg t)).add_const ((1 / 4 : ℝ) • ey) |>.deriv.trans (by simp)

/-- The curves of the unit circle and two opposite strands through its disc. -/
def threeLinkCurve : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 3) :=
  ![HopfPair.horizontalCircle, strand, returnStrand]

lemma threeLinkCurve_eq_imp : ∀ i j : Fin 3, ∀ s t, threeLinkCurve i s = threeLinkCurve j t →
    i = j ∧ ∃ k : ℤ, t = s + k := by
  have hc : ∀ s t, HopfPair.horizontalCircle s ≠ returnStrand t := fun s t h =>
    returnStrand_notMem_twistWall t <| h ▸
      ⟨by simp [HopfPair.horizontalCircle], by simp [HopfPair.horizontalCircle]⟩
  have hs : ∀ s t, strand s ≠ returnStrand t := fun s t h => by
    simpa [returnStrand, strand, ey] using
      congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) h
  intro i j s t h
  fin_cases i <;> fin_cases j <;> simp [threeLinkCurve] at h ⊢
  · exact horizontalCircle_eq_imp h
  · exact horizontalCircle_ne_strand s t h
  · exact hc s t h
  · exact horizontalCircle_ne_strand t s h.symm
  · exact strand_eq_imp h
  · exact hs s t h
  · exact hc t s h.symm
  · exact hs t s h.symm
  · obtain ⟨k, hk⟩ := strand_eq_imp (add_right_cancel h)
    exact ⟨-k, by push_cast; linarith⟩

/-- The unit circle of framing `-1` and two opposite strands through its disc, framed along `ey`. -/
def threeLink : SpatialFramedLink where
  numComponents := 3
  curve := threeLinkCurve
  smooth i := by
    fin_cases i <;> [exact contDiff_horizontalCircle; exact contDiff_strand;
      exact contDiff_returnStrand]
  periodic i := by
    fin_cases i <;> [exact HopfPair.periodic_horizontalCircle; exact strand_periodic; skip]
    intro t
    show returnStrand (t + 1) = returnStrand t
    simp only [returnStrand, neg_add, ← sub_eq_add_neg, strand_periodic.sub_eq]
  deriv_ne_zero i t := by
    fin_cases i <;> [exact deriv_horizontalCircle_ne_zero t; exact deriv_strand_ne_zero t; skip]
    show deriv returnStrand t ≠ 0
    simp [deriv_returnStrand, deriv_strand_ne_zero]
  eq_imp := threeLinkCurve_eq_imp
  framing := ![CircleFraming.twistField, fun _ => ey, fun _ => ey]
  isFraming i := by
    fin_cases i <;> [exact CircleFraming.isFraming_twistField; skip; skip] <;>
      refine ⟨contDiff_const, fun _ => rfl, fun t c h => ?_⟩ <;>
      · have hh := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) h
        simp [threeLinkCurve, deriv_returnStrand, deriv_strand, ey] at hh

lemma framingNumber_threeLink : threeLink.framingNumber (0 : Fin 3) = -1 :=
  threeLink.framingNumber_eq_of_hasPushOffLinking (0 : Fin 3)
    CircleFraming.hasPushOffLinking_twistField

/-- A horizontal circle of radius one at height `5 / 2`, framed vertically. -/
def raisedCircle : SpatialFramedLink where
  numComponents := 1
  curve _ := circle 1 (5 / 2)
  smooth _ := contDiff_circle _ _
  periodic _ := circle_periodic _ _
  deriv_ne_zero _ t := deriv_circle_ne_zero one_ne_zero _ t
  eq_imp i j s t h := ⟨Subsingleton.elim _ _, (circle_eq_imp one_pos one_pos h).2.2⟩
  framing _ _ := ez
  isFraming _ := ⟨contDiff_const, fun _ => rfl, fun t c h => by
    have hh := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) h
    simp [deriv_circle, ez] at hh⟩

lemma two_lt_norm_raised (t : ℝ) : 2 < ‖circle 1 (5 / 2) t‖ := by
  refine lt_of_lt_of_le ?_ (PiLp.norm_apply_le (circle 1 (5 / 2) t) 2)
  simp [circle]
  norm_num

lemma horizontalCircle_ne_raised (s t : ℝ) : HopfPair.horizontalCircle s ≠ circle 1 (5 / 2) t :=
  fun h => by
    have := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) h
    simp [HopfPair.horizontalCircle, circle] at this
    norm_num at this

/-- The curves of the twisted unit circle and the raised circle. -/
def raisedPairCurve : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 3) :=
  ![HopfPair.horizontalCircle, circle 1 (5 / 2)]

lemma raisedPairCurve_eq_imp : ∀ i j : Fin 2, ∀ s t, raisedPairCurve i s = raisedPairCurve j t →
    i = j ∧ ∃ k : ℤ, t = s + k :=
  Fin.forall_fin_two.2
    ⟨Fin.forall_fin_two.2 ⟨fun _ _ h => ⟨rfl, horizontalCircle_eq_imp h⟩,
      fun s t h => absurd h (horizontalCircle_ne_raised s t)⟩,
    Fin.forall_fin_two.2 ⟨fun s t h => absurd h.symm (horizontalCircle_ne_raised t s),
      fun _ _ h => ⟨rfl, (circle_eq_imp one_pos one_pos h).2.2⟩⟩⟩

/-- The unit circle of framing number `-1` with the raised circle above it. -/
def raisedPair : SpatialFramedLink where
  numComponents := 2
  curve := raisedPairCurve
  smooth := Fin.forall_fin_two.2 ⟨contDiff_horizontalCircle, contDiff_circle _ _⟩
  periodic := Fin.forall_fin_two.2 ⟨HopfPair.periodic_horizontalCircle, circle_periodic _ _⟩
  deriv_ne_zero := Fin.forall_fin_two.2
    ⟨deriv_horizontalCircle_ne_zero, deriv_circle_ne_zero one_ne_zero _⟩
  eq_imp := raisedPairCurve_eq_imp
  framing := ![CircleFraming.twistField, fun _ => ez]
  isFraming := Fin.forall_fin_two.2
    ⟨CircleFraming.isFraming_twistField, contDiff_const, fun _ => rfl, fun t c h => by
      have hh := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) h
      simp [raisedPairCurve, deriv_circle, ez] at hh⟩

lemma framingNumber_raisedPair : raisedPair.framingNumber (0 : Fin 2) = -1 :=
  raisedPair.framingNumber_eq_of_hasPushOffLinking (0 : Fin 2)
    CircleFraming.hasPushOffLinking_twistField

/-- The normal `ey` frames the vertical unit circle. -/
lemma isFraming_ey_verticalCircle : IsFraming HopfPair.verticalCircle fun _ => ey := by
  refine ⟨contDiff_const, fun _ => rfl, fun t c e => ?_⟩
  have h1 : deriv HopfPair.verticalCircle t 1 = 0 :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt t
      ((HopfPair.contDiff_verticalCircle.differentiable one_ne_zero) t).hasDerivAt).unique
        (hasDerivAt_const t (0 : ℝ))
  have := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) e
  simp [ey, h1] at this

/-- The vertical unit circle alone, framed along its normal. -/
def threadCircle : SpatialFramedLink where
  numComponents := 1
  curve _ := HopfPair.verticalCircle
  smooth _ := HopfPair.hopfLink.smooth (1 : Fin 2)
  periodic _ := HopfPair.periodic_verticalCircle
  deriv_ne_zero _ := HopfPair.hopfLink.deriv_ne_zero (1 : Fin 2)
  eq_imp _ _ s t h :=
    ⟨Subsingleton.elim _ _, (HopfPair.hopfLink.eq_imp (1 : Fin 2) (1 : Fin 2) s t h).2⟩
  framing _ _ := ey
  isFraming _ := isFraming_ey_verticalCircle

/-- The vertical unit circle threaded through a unit circle of framing number `-1`. -/
def threadPair : SpatialFramedLink where
  toLink := HopfPair.hopfLink
  framing := ![CircleFraming.twistField, fun _ => ey]
  isFraming := Fin.forall_fin_two.2
    ⟨CircleFraming.isFraming_twistField, isFraming_ey_verticalCircle⟩

lemma framingNumber_threadPair : threadPair.framingNumber (0 : Fin 2) = -1 :=
  threadPair.framingNumber_eq_of_hasPushOffLinking (0 : Fin 2)
    CircleFraming.hasPushOffLinking_twistField

end Canon.SurgeryExamples

end
