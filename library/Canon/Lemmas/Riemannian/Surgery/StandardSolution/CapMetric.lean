/-
The metric of the standard cap.
-/
import Canon.Lemmas.Riemannian.Surgery.Metric.ConformalChange
import Canon.Lemmas.Riemannian.Surgery.StandardSolution.CapProfile
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The standard cap

The metric `g_x = 2 exp (Q (|x|²)) |dx|²` on `ℝⁿ`: invariant under the rotations, with non-negative
sectional curvature, positive inside the unit ball, and outside the unit ball the cylinder
`2 |x|⁻² |dx|²` over the round sphere of radius `√2`.

* `Riemannian.StandardCap.capCoord`, `isMetricOn_capCoord`, `capCoord_rotate`.
* `Riemannian.StandardCap.apply_curvature_capCoord`: the quadratic form of the curvature.
* `Riemannian.StandardCap.sectionalCurvature_capCoord_nonneg`, `sectionalCurvature_capCoord_pos`.
* `Riemannian.StandardCap.exists_sectionalCurvature_capCoord_le`: the curvature is bounded.
* `Riemannian.StandardCap.capCoord_of_one_le`: the cylinder.
-/

open scoped ContDiff Topology RealInnerProductSpace
open InnerProductSpace

set_option maxSynthPendingDepth 3

namespace Riemannian.StandardCap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Euclidean metric in coordinates. -/
noncomputable def flat (_x : E) : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ

/-- The logarithm `½ (log 2 + Q (|x|²))` of the conformal factor of the cap. -/
noncomputable def exponent (x : E) : ℝ := (Real.log 2 + logFactor (‖x‖ ^ 2)) / 2

/-- The standard cap in coordinates. -/
noncomputable def capCoord : E → E →L[ℝ] E →L[ℝ] ℝ := ConformalChange.metric flat exponent

/-- The Euclidean metric is a metric. -/
theorem isMetricOn_flat : IsMetricOn (flat (E := E)) Set.univ where
  isOpen := isOpen_univ
  contDiffOn := contDiffOn_const
  symm _ u v := real_inner_comm v u
  pos _ _ _ hu := real_inner_self_pos.2 hu

/-- The value of the Euclidean metric. -/
theorem flat_apply (x u v : E) : flat x u v = ⟪u, v⟫ := rfl

/-- The Euclidean metric has vanishing Christoffel symbols. -/
theorem christoffel_flat (x u v : E) : christoffel (flat (E := E)) x u v = 0 := by
  simp [christoffel, christoffelLower, show (flat (E := E)) = fun _ => innerSL ℝ from rfl]

/-- The value of the cap metric. -/
theorem capCoord_apply (x u v : E) :
    capCoord x u v = 2 * Real.exp (logFactor (‖x‖ ^ 2)) * ⟪u, v⟫ := by
  have : Real.exp (2 * exponent x) = 2 * Real.exp (logFactor (‖x‖ ^ 2)) := by
    rw [exponent, mul_div_cancel₀ _ two_ne_zero, Real.exp_add, Real.exp_log two_pos]
  simp [capCoord, ConformalChange.metric, this, flat_apply]

theorem contDiff_exponent : ContDiff ℝ ∞ (exponent (E := E)) :=
  ((contDiff_const (c := Real.log 2)).add
    (contDiff_logFactor.comp (contDiff_norm_sq ℝ))).div_const 2

/-- The cap is a metric. -/
theorem isMetricOn_capCoord : IsMetricOn (capCoord (E := E)) Set.univ :=
  ConformalChange.isMetricOn isMetricOn_flat contDiff_exponent.contDiffOn

/-- The cap is invariant under the rotations. -/
theorem capCoord_rotate (A : E ≃ₗᵢ[ℝ] E) (x u v : E) :
    capCoord (A x) (A u) (A v) = capCoord x u v := by
  rw [capCoord_apply, capCoord_apply, A.norm_map, A.inner_map_map]

/-- Outside the unit ball the cap is the cylinder `2 |x|⁻² |dx|²`. -/
theorem capCoord_of_one_le {x : E} (hx : 1 ≤ ‖x‖) (u v : E) :
    capCoord x u v = 2 / ‖x‖ ^ 2 * ⟪u, v⟫ := by
  rw [capCoord_apply, exp_logFactor_of_one_le (one_le_pow₀ hx), ← div_eq_mul_inv]

/-- The differential of the exponent is `-q (|x|²) ⟪x, ·⟫`. -/
theorem hasFDerivAt_exponent (x : E) :
    HasFDerivAt exponent (-rate (‖x‖ ^ 2) • innerSL ℝ x) x := by
  have h := (((hasDerivAt_logFactor (‖x‖ ^ 2)).comp_hasFDerivAt x
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_add (Real.log 2)).mul_const (2⁻¹ : ℝ)
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_)).congr_fderiv ?_
  · simp [exponent, div_eq_mul_inv]
  ext v
  simp
  ring

theorem fderiv_exponent (x u : E) :
    fderiv ℝ exponent x u = -rate (‖x‖ ^ 2) * ⟪x, u⟫ := by
  simp [(hasFDerivAt_exponent x).fderiv, innerSL_apply_apply]

/-- The second differential of the exponent. -/
theorem fderiv_fderiv_exponent (x u v : E) :
    fderiv ℝ (fderiv ℝ exponent) x u v =
      -2 * deriv rate (‖x‖ ^ 2) * ⟪x, u⟫ * ⟪x, v⟫ - rate (‖x‖ ^ 2) * ⟪u, v⟫ := by
  have hr : HasFDerivAt (fun z : E => -rate (‖z‖ ^ 2))
      (-(deriv rate (‖x‖ ^ 2) • (2 • innerSL ℝ x))) x :=
    ((contDiff_rate.differentiable (by simp) (‖x‖ ^ 2)).hasDerivAt.comp_hasFDerivAt
      (f := fun z : E => ‖z‖ ^ 2) x (hasStrictFDerivAt_norm_sq x).hasFDerivAt).neg
  have h : HasFDerivAt (fun z : E => -rate (‖z‖ ^ 2) • (innerSL ℝ z : E →L[ℝ] ℝ)) _ x :=
    hr.smul (innerSL ℝ).hasFDerivAt
  rw [show fderiv ℝ exponent = fun z : E => -rate (‖z‖ ^ 2) • (innerSL ℝ z : E →L[ℝ] ℝ) from
    funext fun z => (hasFDerivAt_exponent z).fderiv, h.fderiv]
  simp
  rw [show (innerSL ℝ u) v = ⟪u, v⟫ from rfl]
  ring

variable [FiniteDimensional ℝ E]

/-- The gradient of the exponent is `-q (|x|²) x`. -/
theorem grad_exponent (x : E) :
    ConformalChange.grad flat exponent x = -rate (‖x‖ ^ 2) • x := by
  refine (isMetricOn_flat.isInvertible (Set.mem_univ x)).inverse_apply_eq.2 ?_
  refine ContinuousLinearMap.ext fun v => ?_
  simp [fderiv_exponent, flat_apply]

/-- The tensor of the conformal change that gives the cap. -/
theorem tensor_exponent (x u v : E) :
    ConformalChange.tensor flat exponent x u v =
      -(2 * deriv rate (‖x‖ ^ 2) + rate (‖x‖ ^ 2) ^ 2) * (⟪x, u⟫ * ⟪x, v⟫) -
        rate (‖x‖ ^ 2) * (1 - ‖x‖ ^ 2 * rate (‖x‖ ^ 2) / 2) * ⟪u, v⟫ := by
  have h0 : christoffel (flat (E := E)) x u v = 0 := christoffel_flat x u v
  simp only [ConformalChange.tensor, ConformalChange.hessian, grad_exponent, h0, map_zero,
    sub_zero, fderiv_fderiv_exponent, fderiv_exponent, real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  simp [flat_apply]
  ring

/-- The quadratic form of the curvature of the cap, through `G = |u|²|v|² - ⟪u,v⟫²` and
`K = |⟪x,u⟫ v - ⟪x,v⟫ u|²`. -/
theorem apply_curvature_capCoord (x u v : E) :
    capCoord x (curvature capCoord x u v v) u = 2 * Real.exp (logFactor (‖x‖ ^ 2)) *
      ((2 * deriv rate (‖x‖ ^ 2) + rate (‖x‖ ^ 2) ^ 2) * ‖⟪x, u⟫ • v - ⟪x, v⟫ • u‖ ^ 2 +
        rate (‖x‖ ^ 2) * (2 - ‖x‖ ^ 2 * rate (‖x‖ ^ 2)) *
          (‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2)) := by
  have h := ConformalChange.apply_curvature_metric isMetricOn_flat
    contDiff_exponent.contDiffOn (Set.mem_univ x) u v
  have hK : ‖⟪x, u⟫ • v - ⟪x, v⟫ • u‖ ^ 2 = ⟪x, u⟫ ^ 2 * ‖v‖ ^ 2 + ⟪x, v⟫ ^ 2 * ‖u‖ ^ 2
      - 2 * ⟪x, u⟫ * ⟪x, v⟫ * ⟪u, v⟫ := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm u v]
    simp only [real_inner_self_eq_norm_sq]
    ring
  have h0 : flat x (curvature (flat (E := E)) x u v v) u = 0 := by
    rw [show curvature (flat (E := E)) x u v v = 0 by simp [curvature, christoffel_flat]]
    simp
  have hE : Real.exp (2 * exponent x) = 2 * Real.exp (logFactor (‖x‖ ^ 2)) := by
    rw [exponent, mul_div_cancel₀ _ two_ne_zero, Real.exp_add, Real.exp_log two_pos]
  rw [capCoord, h, h0, hK, hE, tensor_exponent, tensor_exponent, tensor_exponent]
  simp [flat_apply]
  ring

omit [FiniteDimensional ℝ E] in
/-- `|⟪x,u⟫ v - ⟪x,v⟫ u|² ≤ |x|² (|u|²|v|² - ⟪u,v⟫²)`. -/
theorem norm_sq_wedge_le (x u v : E) :
    ‖⟪x, u⟫ • v - ⟪x, v⟫ • u‖ ^ 2 ≤ ‖x‖ ^ 2 * (‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2) := by
  set G := ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2 with hG
  set K := ‖⟪x, u⟫ • v - ⟪x, v⟫ • u‖ ^ 2 with hKdef
  have hG0 : 0 ≤ G := by
    have := real_inner_mul_inner_self_le u v
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at this
    rw [hG]
    nlinarith
  set Y : E := ⟪x, u⟫ • (‖v‖ ^ 2 • u - ⟪u, v⟫ • v) + ⟪x, v⟫ • (‖u‖ ^ 2 • v - ⟪u, v⟫ • u)
    with hY
  have h1 : ⟪x, Y⟫ = K := by
    rw [hKdef, ← real_inner_self_eq_norm_sq]
    simp only [hY, inner_add_right, inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_comm u v]
    simp only [real_inner_self_eq_norm_sq]
    ring
  have h2 : ⟪Y, Y⟫ = G * K := by
    rw [hKdef, hG, ← real_inner_self_eq_norm_sq (⟪x, u⟫ • v - ⟪x, v⟫ • u)]
    simp only [hY, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_comm u v]
    simp only [real_inner_self_eq_norm_sq]
    ring
  have h3 := real_inner_mul_inner_self_le x Y
  rw [h1, h2, real_inner_self_eq_norm_sq] at h3
  rcases (sq_nonneg _ : 0 ≤ K).eq_or_lt with hK | hK
  · linarith [mul_nonneg (sq_nonneg ‖x‖) hG0]
  · exact le_of_mul_le_mul_right (by linarith) hK

/-- A quantity affine in `K` is bounded below by its values at the ends of `0 ≤ K ≤ s G`. -/
theorem le_affine_of_le {a b c s G K : ℝ} (hG : 0 ≤ G) (hK : 0 ≤ K) (hKG : K ≤ s * G)
    (hb : c ≤ b) (hab : c ≤ a * s + b) : c * G ≤ a * K + b * G := by
  rcases le_or_gt 0 a with ha | ha
  · nlinarith [mul_nonneg ha hK, mul_le_mul_of_nonneg_right hb hG]
  · nlinarith [mul_le_mul_of_nonpos_left hKG ha.le, mul_le_mul_of_nonneg_right hab hG]

/-- The quadratic form of the curvature is bounded below by a multiple of the area. -/
theorem le_apply_curvature_capCoord (x u v : E) :
    2 * Real.exp (logFactor (‖x‖ ^ 2)) *
      (min (rate (‖x‖ ^ 2) * (2 - ‖x‖ ^ 2 * rate (‖x‖ ^ 2)))
        (2 * (rate (‖x‖ ^ 2) + ‖x‖ ^ 2 * deriv rate (‖x‖ ^ 2))) *
          (‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2)) ≤
      capCoord x (curvature capCoord x u v v) u := by
  have hG : 0 ≤ ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2 := by
    have := real_inner_mul_inner_self_le u v
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at this
    nlinarith
  rw [apply_curvature_capCoord]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine le_affine_of_le hG (sq_nonneg _) (norm_sq_wedge_le x u v) (min_le_left _ _)
    ((min_le_right _ _).trans (le_of_eq ?_))
  ring

/-- Both numbers that govern the curvature of the cap are non-negative. -/
theorem rate_numbers_nonneg {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ min (rate s * (2 - s * rate s)) (2 * (rate s + s * deriv rate s)) :=
  le_min (mul_nonneg (rate_pos s).le (by linarith [mul_rate_le_one s]))
    (mul_nonneg two_pos.le (rate_add_mul_deriv_nonneg hs))

/-- The sectional curvature as a quotient with the area. -/
theorem sectionalCurvature_capCoord_eq (x u v : E) :
    sectionalCurvature capCoord x u v = capCoord x (curvature capCoord x u v v) u /
      ((2 * Real.exp (logFactor (‖x‖ ^ 2))) ^ 2 * (‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2)) := by
  rw [sectionalCurvature, isMetricOn_capCoord.apply_curvature_swap (Set.mem_univ x) u v u v,
    neg_neg]
  congr 1
  simp only [capCoord_apply, real_inner_self_eq_norm_sq]
  ring

omit [FiniteDimensional ℝ E] in
/-- The area of two independent vectors is positive. -/
theorem area_pos {u v : E} (h : LinearIndependent ℝ ![u, v]) :
    0 < ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2 := by
  have hu : u ≠ 0 := by simpa using h.ne_zero 0
  have hw : ‖u‖ ^ 2 • v - ⟪u, v⟫ • u ≠ 0 := fun h0 => by
    have h' := LinearIndependent.pair_iff.1 h (-⟪u, v⟫) (‖u‖ ^ 2) (by rw [← h0]; module)
    exact hu (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h'.2))
  have hp := real_inner_self_pos.2 hw
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm u v] at hp
  simp only [real_inner_self_eq_norm_sq] at hp
  have hu2 : 0 < ‖u‖ ^ 2 := by positivity
  by_contra hle
  nlinarith [mul_le_mul_of_nonneg_left (not_lt.1 hle) hu2.le]

/-- The cap has non-negative sectional curvature. -/
theorem sectionalCurvature_capCoord_nonneg (x u v : E) :
    0 ≤ sectionalCurvature capCoord x u v := by
  have hG : 0 ≤ ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2 := by
    have := real_inner_mul_inner_self_le u v
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at this
    nlinarith
  rw [sectionalCurvature_capCoord_eq]
  refine div_nonneg (le_trans ?_ (le_apply_curvature_capCoord x u v)) (mul_nonneg (sq_nonneg _) hG)
  have := rate_numbers_nonneg (sq_nonneg ‖x‖)
  positivity

/-- Inside the unit ball the cap has positive sectional curvature. -/
theorem sectionalCurvature_capCoord_pos {x u v : E} (hx : ‖x‖ < 1)
    (h : LinearIndependent ℝ ![u, v]) : 0 < sectionalCurvature capCoord x u v := by
  have hG := area_pos h
  have hs : ‖x‖ ^ 2 < 1 := pow_lt_one₀ (norm_nonneg _) hx two_ne_zero
  have hm : 0 < min (rate (‖x‖ ^ 2) * (2 - ‖x‖ ^ 2 * rate (‖x‖ ^ 2)))
      (2 * (rate (‖x‖ ^ 2) + ‖x‖ ^ 2 * deriv rate (‖x‖ ^ 2))) :=
    lt_min (mul_pos (rate_pos _) (by linarith [mul_rate_le_one (‖x‖ ^ 2)]))
      (mul_pos two_pos (rate_add_mul_deriv_pos (sq_nonneg _) hs))
  rw [sectionalCurvature_capCoord_eq]
  exact div_pos (lt_of_lt_of_le (by positivity) (le_apply_curvature_capCoord x u v)) (by positivity)

/-- The sectional curvature of the cap is bounded. -/
theorem exists_sectionalCurvature_capCoord_le :
    ∃ C : ℝ, ∀ x u v : E, sectionalCurvature capCoord x u v ≤ C := by
  set φ : ℝ → ℝ := fun s => (|2 * deriv rate s + rate s ^ 2| * s + rate s * (2 - s * rate s)) /
    (2 * Real.exp (logFactor s)) with hφdef
  have hdr : Continuous (deriv rate) := contDiff_rate.continuous_deriv (by simp)
  have hcont : Continuous φ :=
    ((((continuous_const.mul hdr).add (contDiff_rate.continuous.pow 2)).abs.mul continuous_id).add
      (contDiff_rate.continuous.mul
        (continuous_const.sub (continuous_id.mul contDiff_rate.continuous)))).div
      (continuous_const.mul contDiff_logFactor.continuous.rexp) fun s => by positivity
  obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image (hcont.continuousOn (s := Set.Icc (0 : ℝ) 2))
  refine ⟨max B 1, fun x u v => ?_⟩
  have hG : 0 ≤ ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2 := by
    have := real_inner_mul_inner_self_le u v
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at this
    nlinarith
  set s := ‖x‖ ^ 2 with hs
  have hs0 : 0 ≤ s := sq_nonneg _
  have hφ : φ s ≤ max B 1 := by
    rcases le_or_gt s 2 with h2 | h2
    · exact (hB ⟨s, ⟨hs0, h2⟩, rfl⟩).trans (le_max_left _ _)
    · refine le_trans (le_of_eq ?_) (le_max_right _ _)
      have e : |2 * deriv rate s + rate s ^ 2| = (s ^ 2)⁻¹ := by
        rw [rate_of_one_le (by linarith), deriv_rate_of_one_lt (by linarith), inv_pow,
          show 2 * -(s ^ 2)⁻¹ + (s ^ 2)⁻¹ = -(s ^ 2)⁻¹ by ring, abs_neg,
          abs_of_nonneg (by positivity)]
      simp only [hφdef]
      rw [e, rate_of_one_le (show 1 ≤ s by linarith),
        exp_logFactor_of_one_le (show 1 ≤ s by linarith)]
      field_simp
      ring
  rw [sectionalCurvature_capCoord_eq]
  refine div_le_of_le_mul₀ (by positivity) (by positivity) (le_trans ?_
    (mul_le_mul_of_nonneg_right hφ (by positivity)))
  rw [apply_curvature_capCoord, ← hs]
  have hK := norm_sq_wedge_le x u v
  rw [← hs] at hK
  have : φ s * ((2 * Real.exp (logFactor s)) ^ 2 * (‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2)) =
      2 * Real.exp (logFactor s) * ((|2 * deriv rate s + rate s ^ 2| * s +
        rate s * (2 - s * rate s)) * (‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2)) := by
    simp only [hφdef]
    field_simp
  rw [this]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  nlinarith [mul_le_mul_of_nonneg_right (le_abs_self (2 * deriv rate s + rate s ^ 2))
    (sq_nonneg ‖⟪x, u⟫ • v - ⟪x, v⟫ • u‖),
    mul_le_mul_of_nonneg_left hK (abs_nonneg (2 * deriv rate s + rate s ^ 2))]

end Riemannian.StandardCap
