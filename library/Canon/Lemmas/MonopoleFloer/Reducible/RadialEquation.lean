/-
Linear equations of first order on the line whose coefficient converges at an end.
-/
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The radial equation

The distance `r` of a trajectory from the reducible locus satisfies `r' = -Λ r`.  If `Λ` converges
to a number other than zero at an end of the line, the solutions tend to zero there or only the zero
solution does, according to the sign of the limit.

## Main definition

* `MonopoleFloer.radialSolution Λ`: the solution with value one at time zero.

## Main results

* `MonopoleFloer.eq_mul_radialSolution`: all solutions are multiples of this one.
* `MonopoleFloer.tendsto_radialSolution_atTop`, `MonopoleFloer.tendsto_radialSolution_atBot`: the
  cases where the solution decays.
* `MonopoleFloer.radial_eq_zero_of_tendsto_atTop`,
  `MonopoleFloer.radial_eq_zero_of_tendsto_atBot`: the cases where only zero decays.
-/

open scoped ContDiff Topology
open MeasureTheory Filter

noncomputable section

namespace MonopoleFloer

/-- The solution of `r' = -Λ r` with `r 0 = 1`. -/
def radialSolution (Λ : ℝ → ℝ) (t : ℝ) : ℝ := Real.exp (-∫ s in (0 : ℝ)..t, Λ s)

variable {Λ r : ℝ → ℝ} {L : ℝ} (hΛ : Continuous Λ)

/-- The value at time zero. -/
@[simp]
theorem radialSolution_zero : radialSolution Λ 0 = 1 := by simp [radialSolution]

include hΛ

/-- It solves the equation. -/
theorem hasDerivAt_radialSolution (t : ℝ) :
    HasDerivAt (radialSolution Λ) (-Λ t * radialSolution Λ t) t := by
  have h := ((intervalIntegral.integral_hasDerivAt_right (hΛ.intervalIntegrable 0 t)
    (hΛ.stronglyMeasurableAtFilter _ _) hΛ.continuousAt).neg).exp
  exact h.congr_deriv (mul_comm _ _)

omit hΛ in
/-- It is smooth for a smooth coefficient. -/
theorem contDiff_radialSolution (hΛ : ContDiff ℝ ∞ Λ) : ContDiff ℝ ∞ (radialSolution Λ) := by
  have hc := hΛ.continuous
  have h (t : ℝ) := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  refine (contDiff_infty_iff_deriv.2 ⟨fun t => (h t).differentiableAt, ?_⟩).neg.exp
  rwa [funext fun t => (h t).deriv]

/-- Solutions on an interval around time zero are multiples of the one with value one there. -/
theorem eq_mul_radialSolution_of_mem {I : Set ℝ} (hI : Convex ℝ I) (h0 : 0 ∈ I)
    (hr : ∀ t ∈ I, HasDerivAt r (-Λ t * r t) t) {t : ℝ} (ht : t ∈ I) :
    r t = r 0 * radialSolution Λ t := by
  have h1 (t : ℝ) : radialSolution Λ t ≠ 0 := (Real.exp_pos _).ne'
  have hd (t : ℝ) (ht : t ∈ I) : HasDerivWithinAt (fun t => r t / radialSolution Λ t) 0 I t := by
    refine ((hr t ht).div (hasDerivAt_radialSolution hΛ t) (h1 t)).hasDerivWithinAt.congr_deriv ?_
    rw [div_eq_zero_iff]
    exact .inl (by ring)
  have h := hI.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hd
    (fun _ _ => norm_zero.le) h0 ht
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero, radialSolution_zero, div_one] at h
  rw [← h, div_mul_cancel₀ _ (h1 t)]

/-- **All solutions are multiples** of the one with value one at time zero. -/
theorem eq_mul_radialSolution (hr : ∀ t, HasDerivAt r (-Λ t * r t) t) (t : ℝ) :
    r t = r 0 * radialSolution Λ t :=
  eq_mul_radialSolution_of_mem hΛ convex_univ (Set.mem_univ 0) (fun t _ => hr t) (Set.mem_univ t)

/-- **The solution decays at `+∞`** if the coefficient is positive there. -/
theorem tendsto_radialSolution_atTop (hl : Tendsto Λ atTop (𝓝 L)) (hL : 0 < L) :
    Tendsto (radialSolution Λ) atTop (𝓝 0) := by
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hl.eventually_const_le (half_lt_self hL))
  have h1 := (tendsto_atTop_add_const_right atTop (-T) tendsto_id).const_mul_atTop (half_pos hL)
  refine Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_atTop_mono' atTop
    ((eventually_ge_atTop T).mono fun t ht => ?_) (tendsto_atTop_add_const_left atTop
      (∫ s in (0 : ℝ)..T, Λ s) h1))
  beta_reduce
  rw [← intervalIntegral.integral_add_adjacent_intervals (hΛ.intervalIntegrable 0 T)
    (hΛ.intervalIntegrable T t)]
  have h := intervalIntegral.integral_mono_on (μ := volume) ht
    (intervalIntegrable_const (c := L / 2))
    (hΛ.intervalIntegrable T t) fun s hs => hT s hs.1
  rw [intervalIntegral.integral_const, smul_eq_mul] at h
  simp only [id]
  linarith

/-- **Only the zero solution decays at `+∞`** if the coefficient is negative there. -/
theorem radial_eq_zero_of_tendsto_atTop (hl : Tendsto Λ atTop (𝓝 L)) (hL : L < 0)
    (hr : ∀ t, HasDerivAt r (-Λ t * r t) t) (h : Tendsto r atTop (𝓝 0)) (t : ℝ) : r t = 0 := by
  have h1 (t : ℝ) : r t * radialSolution (-Λ) t = r 0 := by
    rw [eq_mul_radialSolution hΛ hr t, mul_assoc, radialSolution, radialSolution, ← Real.exp_add]
    simp [intervalIntegral.integral_neg]
  have h2 := h.mul (tendsto_radialSolution_atTop hΛ.neg hl.neg (neg_pos.2 hL))
  simp only [h1, mul_zero, tendsto_const_nhds_iff] at h2
  rw [eq_mul_radialSolution hΛ hr, h2, zero_mul]

omit hΛ in
/-- The solution for the reflected coefficient. -/
private theorem radialSolution_neg (t : ℝ) :
    radialSolution Λ t = radialSolution (fun s => -Λ (-s)) (-t) := by
  rw [radialSolution, radialSolution, intervalIntegral.integral_neg,
    intervalIntegral.integral_comp_neg, neg_neg, neg_neg, neg_zero,
    intervalIntegral.integral_symm, neg_neg]

/-- **The solution decays at `-∞`** if the coefficient is negative there. -/
theorem tendsto_radialSolution_atBot (hl : Tendsto Λ atBot (𝓝 L)) (hL : L < 0) :
    Tendsto (radialSolution Λ) atBot (𝓝 0) := by
  rw [funext (radialSolution_neg (Λ := Λ))]
  exact (tendsto_radialSolution_atTop (hΛ.comp continuous_neg).neg
    (hl.comp tendsto_neg_atTop_atBot).neg (neg_pos.2 hL)).comp tendsto_neg_atBot_atTop

/-- **Only the zero solution decays at `-∞`** if the coefficient is positive there. -/
theorem radial_eq_zero_of_tendsto_atBot (hl : Tendsto Λ atBot (𝓝 L)) (hL : 0 < L)
    (hr : ∀ t, HasDerivAt r (-Λ t * r t) t) (h : Tendsto r atBot (𝓝 0)) (t : ℝ) : r t = 0 := by
  have h1 := radial_eq_zero_of_tendsto_atTop (r := fun t => r (-t)) (hΛ.comp continuous_neg).neg
    (hl.comp tendsto_neg_atTop_atBot).neg (neg_lt_zero.2 hL) (fun t => ?_)
    (h.comp tendsto_neg_atTop_atBot) (-t)
  · simpa using h1
  · exact ((hr (-t)).comp t (hasDerivAt_neg t)).congr_deriv (by simp)

end MonopoleFloer
