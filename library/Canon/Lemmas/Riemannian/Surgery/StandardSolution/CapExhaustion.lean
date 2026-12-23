/-
The logarithmic exhaustion of Euclidean space along a standard solution.
-/
import Canon.Lemmas.Riemannian.Surgery.StandardSolution.Basic
import Canon.Lemmas.Riemannian.Surgery.StandardSolution.FlowExhaustion
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The exhaustion `log (1 + |y|²) / 2`

Its gradient and Laplacian are bounded in every standard solution on compact intervals of time, so
`e^{-ρ} = (1 + |y|²)^{-1/2}` has `|Δ e^{-ρ}| ≤ C e^{-ρ}`: it measures the decay at infinity.

* `Riemannian.StandardCap.radius`, `isCompact_radius_le`: the function and its properness.
* `Riemannian.StandardCap.sq_fderiv_radius_le`, `abs_sum_hess_radius_le`: its bounds on the cap.
* `Riemannian.IsStandardSolution.exhaustion_bounds`: the bounds from bounds of `|Ric|`, `|∇Ric|`.
* `Riemannian.IsStandardSolution.abs_lap_exp_neg_radius_le`: the bound for `e^{-ρ}`.
-/

open scoped ContDiff Topology RealInnerProductSpace
open Set InnerProductSpace

set_option maxSynthPendingDepth 3

namespace Riemannian

namespace StandardCap

variable {n : ℕ}

/-- The exhaustion `ρ = log (1 + |y|²) / 2`. -/
noncomputable def radius (y : Coord.Space n) : ℝ := Real.log (1 + ‖y‖ ^ 2) / 2

theorem contDiff_radius : ContDiff ℝ ∞ (radius (n := n)) :=
  ((contDiff_const.add (contDiff_norm_sq ℝ)).log fun y => by positivity).div_const 2

theorem radius_nonneg (y : Coord.Space n) : 0 ≤ radius y :=
  div_nonneg (Real.log_nonneg (le_add_of_nonneg_right (sq_nonneg _))) two_pos.le

/-- `exp (2 ρ) = 1 + |y|²`. -/
theorem exp_two_mul_radius (y : Coord.Space n) : Real.exp (2 * radius y) = 1 + ‖y‖ ^ 2 := by
  rw [radius, mul_div_cancel₀ _ two_ne_zero, Real.exp_log (by positivity)]

/-- The sublevel sets of `ρ` are compact. -/
theorem isCompact_radius_le (c : ℝ) : IsCompact {y : Coord.Space n | radius y ≤ c} := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_le contDiff_radius.continuous
    continuous_const) ((Metric.isBounded_closedBall (x := (0 : Coord.Space n))
      (r := √(Real.exp (2 * c)))).subset fun y hy => ?_)
  simp only [Metric.mem_closedBall, dist_zero_right]
  refine Real.le_sqrt_of_sq_le ?_
  have h := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (show radius y ≤ c from hy) two_pos.le)
  rw [exp_two_mul_radius] at h
  linarith

theorem hasFDerivAt_radius (y : Coord.Space n) :
    HasFDerivAt radius ((1 + ‖y‖ ^ 2)⁻¹ • innerSL ℝ y) y := by
  have h := ((Real.hasDerivAt_log (show 1 + ‖y‖ ^ 2 ≠ 0 by positivity)).comp_hasFDerivAt y
    ((hasStrictFDerivAt_norm_sq y).hasFDerivAt.const_add 1)).mul_const (2⁻¹ : ℝ)
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_)).congr_fderiv ?_
  · simp [radius, div_eq_mul_inv]
  · ext v
    simp
    ring

theorem fderiv_radius (y v : Coord.Space n) :
    fderiv ℝ radius y v = (1 + ‖y‖ ^ 2)⁻¹ * ⟪y, v⟫ := by
  simp [(hasFDerivAt_radius y).fderiv, innerSL_apply_apply]

/-- The second differential of `ρ` on a vector. -/
theorem fderiv_fderiv_radius (y v : Coord.Space n) :
    fderiv ℝ (fderiv ℝ radius) y v v =
      (1 + ‖y‖ ^ 2)⁻¹ * ‖v‖ ^ 2 - 2 * ((1 + ‖y‖ ^ 2)⁻¹) ^ 2 * ⟪y, v⟫ ^ 2 := by
  have hr : HasFDerivAt (fun z : Coord.Space n => (1 + ‖z‖ ^ 2)⁻¹) _ y :=
    (hasDerivAt_inv (show 1 + ‖y‖ ^ 2 ≠ 0 by positivity)).comp_hasFDerivAt y
      ((hasStrictFDerivAt_norm_sq y).hasFDerivAt.const_add 1)
  have h : HasFDerivAt
      (fun z : Coord.Space n => (1 + ‖z‖ ^ 2)⁻¹ • (innerSL ℝ z : Coord.Space n →L[ℝ] ℝ)) _ y :=
    hr.smul (innerSL ℝ).hasFDerivAt
  rw [show fderiv ℝ radius = fun z : Coord.Space n =>
    (1 + ‖z‖ ^ 2)⁻¹ • (innerSL ℝ z : Coord.Space n →L[ℝ] ℝ) from
      funext fun z => (hasFDerivAt_radius z).fderiv, h.fderiv]
  simp
  rw [show (innerSL ℝ v) v = ⟪v, v⟫ from rfl, real_inner_self_eq_norm_sq]
  ring

/-- The cap is at least `2 (1 + |y|²)⁻¹ |v|²`. -/
theorem two_div_mul_le_capCoord (y v : Coord.Space n) :
    2 / (1 + ‖y‖ ^ 2) * ‖v‖ ^ 2 ≤ capCoord y v v := by
  rw [capCoord_apply, real_inner_self_eq_norm_sq]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rcases le_or_gt 1 (‖y‖ ^ 2) with h | h
  · rw [exp_logFactor_of_one_le h, ← div_eq_mul_inv]
    gcongr
    linarith
  · have h0 : 0 ≤ logFactor (‖y‖ ^ 2) :=
      intervalIntegral.integral_nonneg h.le fun t _ => (rate_pos t).le
    calc 2 / (1 + ‖y‖ ^ 2) ≤ 2 := by
          rw [div_le_iff₀ (by positivity)]
          nlinarith [sq_nonneg ‖y‖]
      _ ≤ 2 * Real.exp (logFactor (‖y‖ ^ 2)) := by linarith [Real.one_le_exp h0]

/-- `|dρ(v)|² ≤ g(v, v)` on the cap. -/
theorem sq_fderiv_radius_le (y v : Coord.Space n) :
    fderiv ℝ radius y v ^ 2 ≤ 1 * capCoord y v v := by
  refine le_trans ?_ ((two_div_mul_le_capCoord y v).trans_eq (one_mul _).symm)
  have hcs : ⟪y, v⟫ ^ 2 ≤ ‖y‖ ^ 2 * ‖v‖ ^ 2 := by
    rw [← mul_pow, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm y v) 2
  rw [fderiv_radius, mul_pow, inv_pow, inv_mul_eq_div, div_mul_eq_mul_div,
    div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right hcs (show (0 : ℝ) ≤ 1 + ‖y‖ ^ 2 by positivity),
    mul_nonneg (sq_nonneg ‖v‖) (sq_nonneg ‖y‖), sq_nonneg ‖v‖]

/-- `|∇²ρ(v, v)| ≤ 3 g(v, v)` on the cap. -/
theorem abs_sum_hess_radius_le (y v : Coord.Space n) :
    |∑ i, ∑ j, v i * v j * Coord.hess capCoord radius i j y| ≤ 3 * capCoord y v v := by
  rw [Coord.sum_hess_eq isMetricOn_capCoord contDiff_radius.contDiffOn (mem_univ y) v,
    fderiv_fderiv_radius, capCoord, ConformalChange.christoffel_metric isMetricOn_flat
      contDiff_exponent.contDiffOn (mem_univ y), christoffel_flat, grad_exponent]
  simp only [zero_add, map_sub, map_add, map_smul, smul_eq_mul, flat_apply, fderiv_exponent,
    fderiv_radius, real_inner_self_eq_norm_sq]
  have hg := two_div_mul_le_capCoord y v
  rw [capCoord] at hg
  set s := ‖y‖ ^ 2 with hs
  set q := rate s with hq
  set p := ⟪y, v⟫ with hp
  have hs0 : 0 ≤ s := sq_nonneg _
  have hu : 0 < (1 + s)⁻¹ := by positivity
  have hq0 : 0 ≤ q := (rate_pos s).le
  have hq1 : s * q ≤ 1 := mul_rate_le_one s
  have hcs : p ^ 2 ≤ s * ‖v‖ ^ 2 := by
    rw [hs, ← mul_pow, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm y v) 2
  have hA : (1 + s)⁻¹ * p ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [inv_mul_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg ‖v‖]
  have hB : q * p ^ 2 ≤ ‖v‖ ^ 2 :=
    (mul_le_mul_of_nonneg_left hcs hq0).trans
      (by nlinarith [mul_le_mul_of_nonneg_right hq1 (sq_nonneg ‖v‖)])
  have hC : q * s * ‖v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hq1 (sq_nonneg ‖v‖)]
  have key : |‖v‖ ^ 2 - 2 * ((1 + s)⁻¹ * p ^ 2) + 2 * (q * p ^ 2) - q * s * ‖v‖ ^ 2| ≤
      3 * (2 * ‖v‖ ^ 2) := by
    have h1 : 0 ≤ (1 + s)⁻¹ * p ^ 2 := mul_nonneg hu.le (sq_nonneg _)
    have h2 : 0 ≤ q * p ^ 2 := mul_nonneg hq0 (sq_nonneg _)
    have h3 : 0 ≤ q * s * ‖v‖ ^ 2 := mul_nonneg (mul_nonneg hq0 hs0) (sq_nonneg _)
    exact abs_le.2 ⟨by nlinarith [sq_nonneg ‖v‖], by nlinarith [sq_nonneg ‖v‖]⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hg (by norm_num))
  calc _ = (1 + s)⁻¹ *
        |‖v‖ ^ 2 - 2 * ((1 + s)⁻¹ * p ^ 2) + 2 * (q * p ^ 2) - q * s * ‖v‖ ^ 2| := by
        rw [← abs_of_pos hu, ← abs_mul, abs_of_pos hu]
        congr 1
        ring
    _ ≤ (1 + s)⁻¹ * (3 * (2 * ‖v‖ ^ 2)) := mul_le_mul_of_nonneg_left key hu.le
    _ = _ := by ring

end StandardCap

namespace IsStandardSolution

open StandardCap

variable {n : ℕ} {G : ℝ → Coord.Space n → Coord.Space n →L[ℝ] Coord.Space n →L[ℝ] ℝ} {T τ : ℝ}
  {K₀ K₁ : ℝ} {t : ℝ}

/-- **The exhaustion along a standard solution.** Bounds of `|Ric|²`, `|∇Ric|²` on `[0, τ]` give
bounds of `|∇ρ|²` and `|Δρ|` by constants of `τ`, `K₀`, `K₁` alone. -/
theorem exhaustion_bounds (h : IsStandardSolution G T) (hτ0 : 0 < τ) (hτ : τ < T)
    (y : Coord.Space n) (h0 : ∀ t ∈ Icc 0 τ, Coord.compSq (G t) (Coord.ricComp (G t)) y ≤ K₀)
    (h1 : ∀ t ∈ Icc 0 τ,
      Coord.compSq (G t) (Coord.covIter (G t) 1 (Coord.ricComp (G t))) y ≤ K₁)
    (ht : t ∈ Icc 0 τ) :
    Coord.gradInner (G t) radius radius y ≤ Real.exp (2 * √K₀ * τ) ∧
      |Coord.lap (G t) radius y| ≤ n * ((3 + 3 * √(K₁ * Real.exp (2 * √K₀ * τ)) *
        Real.exp (2 * √K₀ * τ) * τ) * Real.exp (2 * √K₀ * τ)) := by
  have := (h.isFlowOn_Icc hτ).gradInner_le_and_abs_lap_le hτ0 (f := radius) (S := 1) (B := 3)
    zero_le_one (by norm_num) (mem_univ y)
    (fun v => by rw [h.initial]; exact sq_fderiv_radius_le y v)
    (fun v => by rw [h.initial]; exact abs_sum_hess_radius_le y v) h0 h1 ht
  simpa only [one_mul] using this

/-- With `|∇ρ|² ≤ S` and `|Δρ| ≤ L` the function `e^{-ρ}` has `|Δ e^{-ρ}| ≤ (S + L) e^{-ρ}`. -/
theorem abs_lap_exp_neg_radius_le (h : IsStandardSolution G T) {S L : ℝ} (y : Coord.Space n)
    (hS : Coord.gradInner (G t) radius radius y ≤ S)
    (hL : |Coord.lap (G t) radius y| ≤ L) :
    |Coord.lap (G t) (fun z => Real.exp (-radius z)) y| ≤ (S + L) * Real.exp (-radius y) := by
  have hφ : ∀ s : ℝ, HasDerivAt (fun r => Real.exp (-r)) (-Real.exp (-s)) s := fun s => by
    simpa using (hasDerivAt_id s).neg.exp
  have hφ' : HasDerivAt (fun r => -Real.exp (-r)) (Real.exp (-radius y)) (radius y) := by
    simpa using (hφ (radius y)).fun_neg
  rw [show (fun z => Real.exp (-radius z)) = (fun r => Real.exp (-r)) ∘ radius from rfl,
    Coord.lap_comp isOpen_univ contDiff_radius.contDiffOn (mem_univ y)
      (Filter.Eventually.of_forall hφ) hφ', neg_mul, ← mul_neg, ← mul_add, abs_mul,
    abs_of_pos (Real.exp_pos _), mul_comm (S + L)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  have hg := Coord.gradInner_self_nonneg (h.isFlowOn.isMetricOn t) (mem_univ y) radius
  calc |-Coord.lap (G t) radius y + Coord.gradInner (G t) radius radius y|
      ≤ |-Coord.lap (G t) radius y| + |Coord.gradInner (G t) radius radius y| := abs_add_le _ _
    _ ≤ S + L := by rw [abs_neg, abs_of_nonneg hg]; linarith

end IsStandardSolution

end Riemannian
