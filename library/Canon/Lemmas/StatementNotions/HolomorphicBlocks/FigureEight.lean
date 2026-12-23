/-
The one-variable state integral of the figure-eight knot in terms of the series `G⁰` and `G¹`.
-/
import Canon.Lemmas.StatementNotions.HolomorphicBlocks.Theta

/-!
# The one-variable state integral of the figure-eight knot

For a parameter `a` in the open first quadrant the integrals of
`Φ_a(x)² exp (-πix² + 2π(la + m/a)x)` are bilinear in the values of the series `G⁰` and `G¹` of
Garoufalidis, Gu and Mariño at `q = exp (2πia²)` and at `exp (-2πi/a²)`.  On the two rays on which
the integral stands the integrand is folded to a cell of the lattice of the poles; there it is the
difference of a double sum over the lattice and its translates, and the double sum has one double
pole in the cell.

## Main results

* `HolomorphicBlocks.integral_faddeevPhiC_sq`: the factorisation.
-/

noncomputable section

open Complex FigureEightDescendant MeasureTheory Set StatementNotions.StateIntegral

open scoped ComplexConjugate Real

namespace HolomorphicBlocks

/-- The sum of the integrand over the translates of a point by the lattice of the poles. -/
def latticeSum (a : ℂ) (l m : ℤ) (t : ℂ) : ℂ :=
  weight a l m t * (deformedSeries (exp (2 * π * I * a ^ 2)) l (π * a * t) *
    deformedSeries (exp (-2 * π * I * a⁻¹ ^ 2)) (-m) (-(π * a⁻¹ * t)))

variable {a : ℂ}

/-- The lattice sum at a point and at its translate by `ia` differ by the sum over a row. -/
theorem latticeSum_sub_left (ha : 0 < a.re) (him : 0 < a.im) (l m : ℤ) {t : ℂ}
    (ht : planeTheta a t ≠ 0) (ht' : planeTheta a (t + a * I) ≠ 0) :
    latticeSum a l m t - latticeSum a l m (t + a * I) =
      ∑' n : ℕ, integrand a (l * a + m * a⁻¹) (I / 2 * (a + a⁻¹) + t + n * (a⁻¹ * I)) := by
  obtain ⟨hq, hq'⟩ := norm_nome_lt ha him
  have e0 (n : ℕ) := integrand_lattice ha him l m ht 0 n
  have e1 (i n : ℕ) := integrand_lattice ha him l m ht (i + 1) n
  have e2 (i n : ℕ) := integrand_lattice ha him l m ht' i n
  have e3 (i n : ℕ) := (e2 i n).symm.trans ((congrArg _ (by push_cast; ring)).trans (e1 i n))
  have h1 := (summable_deformedTerm (exp_ne_zero (2 * π * I * a ^ 2)) hq l
    (π * a * t)).tsum_eq_zero_add
  have h2 : latticeSum a l m (t + a * I) = weight a l m t *
      ((∑' i, deformedTerm (exp (2 * π * I * a ^ 2)) l (i + 1) (π * a * t)) *
        deformedSeries (exp (-2 * π * I * a⁻¹ ^ 2)) (-m) (-(π * a⁻¹ * t))) := by
    simp only [latticeSum, deformedSeries, ← tsum_mul_right, ← tsum_mul_left, e3]
  simp only [Nat.cast_zero, zero_mul, add_zero] at e0
  simp only [e0, tsum_mul_left]
  rw [h2, latticeSum, deformedSeries, h1]
  simp only [deformedSeries]
  ring

/-- The lattice sum at a point and at its translate by `i / a` differ by the sum over a column. -/
theorem latticeSum_sub_right (ha : 0 < a.re) (him : 0 < a.im) (l m : ℤ) {t : ℂ}
    (ht : planeTheta a t ≠ 0) (ht' : planeTheta a (t + a⁻¹ * I) ≠ 0) :
    latticeSum a l m t - latticeSum a l m (t + a⁻¹ * I) =
      ∑' n : ℕ, integrand a (l * a + m * a⁻¹) (I / 2 * (a + a⁻¹) + t + n * (a * I)) := by
  obtain ⟨hq, hq'⟩ := norm_nome_lt ha him
  have e0 (n : ℕ) := integrand_lattice ha him l m ht n 0
  have e1 (i n : ℕ) := integrand_lattice ha him l m ht i (n + 1)
  have e2 (i n : ℕ) := integrand_lattice ha him l m ht' i n
  have e3 (i n : ℕ) := (e2 i n).symm.trans ((congrArg _ (by push_cast; ring)).trans (e1 i n))
  have h1 := (summable_deformedTerm (exp_ne_zero (-2 * π * I * a⁻¹ ^ 2)) hq' (-m)
    (-(π * a⁻¹ * t))).tsum_eq_zero_add
  have h2 : latticeSum a l m (t + a⁻¹ * I) = weight a l m t *
      (deformedSeries (exp (2 * π * I * a ^ 2)) l (π * a * t) *
        ∑' i, deformedTerm (exp (-2 * π * I * a⁻¹ ^ 2)) (-m) (i + 1) (-(π * a⁻¹ * t))) := by
    simp only [latticeSum, deformedSeries, ← tsum_mul_right, ← tsum_mul_left, e3]
  simp only [Nat.cast_zero, zero_mul, add_zero] at e0
  simp only [e0, tsum_mul_left, tsum_mul_right]
  rw [h2, latticeSum, deformedSeries, deformedSeries, h1]
  ring

/-- The lattice sum times `t²`, where `t = 0` is a pole of the integrand. -/
def regularPart (a : ℂ) (l m : ℤ) (t : ℂ) : ℂ :=
  exp (π * I * (a + a⁻¹) ^ 2 / 4 + π * I * (l * a + m * a⁻¹) * (a + a⁻¹)) *
    (deformedTail (exp (2 * π * I * a ^ 2)) 0 0 *
      deformedTail (exp (-2 * π * I * a⁻¹ ^ 2)) 0 0) ^ 2 *
    exp (-π * I * t ^ 2 + π * (a + a⁻¹) * t) / slope a t ^ 2 *
      (deformedSeries (exp (2 * π * I * a ^ 2)) l (π * a * t) *
        deformedSeries (exp (-2 * π * I * a⁻¹ ^ 2)) (-m) (-(π * a⁻¹ * t)))

theorem latticeSum_eq (ha : 0 < a.re) (him : 0 < a.im) (l m : ℤ) (t : ℂ) :
    latticeSum a l m t = regularPart a l m t / t ^ 2 := by
  have h : theta (exp (-2 * π * I * a⁻¹ ^ 2)) (exp (2 * π * a⁻¹ * t)) = t * slope a t :=
    (mul_slope ha him t).symm
  rw [latticeSum, weight, regularPart, h]
  ring

theorem differentiableOn_regularPart (ha : 0 < a.re) (him : 0 < a.im) (l m : ℤ) :
    DifferentiableOn ℂ (regularPart a l m) (openCell (a * I) (a⁻¹ * I)) := by
  obtain ⟨hq, hq'⟩ := norm_nome_lt ha him
  have d1 := differentiable_deformedSeries (exp_ne_zero (2 * π * I * a ^ 2)) hq l
  have d2 := differentiable_deformedSeries (exp_ne_zero (-2 * π * I * a⁻¹ ^ 2)) hq' (-m)
  have d3 := differentiable_slope ha him
  refine DifferentiableOn.fun_mul (DifferentiableOn.fun_div (by fun_prop) (by fun_prop)
    fun t ht => pow_ne_zero 2 (slope_ne_zero ha him ht)) ?_
  exact (by fun_prop : Differentiable ℂ _).differentiableOn

/-- **The residue of the lattice sum.** -/
theorem deriv_regularPart (ha : 0 < a.re) (him : 0 < a.im) (l m : ℤ) :
    2 * π * I * deriv (regularPart a l m) 0 =
      -(I / 2) * exp (π * I * (a ^ 2 + a⁻¹ ^ 2) / 12) *
        exp (π * I * (l * a + m * a⁻¹) * (a + a⁻¹)) *
          (a * gOne (exp (2 * π * I * a ^ 2)) l * gZero (exp (-2 * π * I * a⁻¹ ^ 2)) (-m) -
            a⁻¹ * gZero (exp (2 * π * I * a ^ 2)) l * gOne (exp (-2 * π * I * a⁻¹ ^ 2)) (-m)) := by
  have h0 : a ≠ 0 := fun h => by simp [h] at ha
  have hp : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  obtain ⟨hq, hq'⟩ := norm_nome_lt ha him
  have hlaw := sq_mul_deformedTail ha him
  have hs := hasDerivAt_slope ha him
  have hs0 := slope_zero ha him
  have hD' := deformedTail_zero_ne_zero hq' 0
  have q0 := exp_ne_zero (2 * π * I * a ^ 2)
  have q0' := exp_ne_zero (-2 * π * I * a⁻¹ ^ 2)
  have hsne : slope a 0 ≠ 0 := by
    rw [hs0]
    exact mul_ne_zero (neg_ne_zero.2 (mul_ne_zero (mul_ne_zero two_ne_zero hp) (inv_ne_zero h0)))
      (pow_ne_zero 2 hD')
  have z1 := deformedSeries_zero hq l
  have z2 := deformedSeries_zero hq' (-m)
  have r1 := deriv_deformedSeries q0 hq l
  have r2 := deriv_deformedSeries q0' hq' (-m)
  have d1 := (differentiable_deformedSeries q0 hq l 0).hasDerivAt
  have d2 := (differentiable_deformedSeries q0' hq' (-m) 0).hasDerivAt
  rw [r1] at d1
  rw [r2] at d2
  set q := exp (2 * π * I * a ^ 2)
  set q' := exp (-2 * π * I * a⁻¹ ^ 2)
  set C := exp (π * I * (a + a⁻¹) ^ 2 / 4 + π * I * (l * a + m * a⁻¹) * (a + a⁻¹)) *
    (deformedTail q 0 0 * deformedTail q' 0 0) ^ 2 with hC
  have e1 : HasDerivAt (fun t : ℂ => exp (-π * I * t ^ 2 + π * (a + a⁻¹) * t))
      (π * (a + a⁻¹)) 0 := by
    have := (((hasDerivAt_id (0 : ℂ)).fun_pow 2).const_mul (-π * I)).fun_add
      ((hasDerivAt_id (0 : ℂ)).const_mul (π * (a + a⁻¹)))
    simpa using this.cexp
  have e2 : HasDerivAt (fun t : ℂ => deformedSeries q l (π * a * t))
      ((gOne q l - gZero q l) * (π * a)) 0 := by
    have h := (hasDerivAt_id (0 : ℂ)).const_mul (π * a)
    rw [← mul_zero (π * a)] at d1
    simpa [Function.comp_def] using HasDerivAt.comp (0 : ℂ) d1 h
  have e3 : HasDerivAt (fun t : ℂ => deformedSeries q' (-m) (-(π * a⁻¹ * t)))
      ((gOne q' (-m) - gZero q' (-m)) * -(π * a⁻¹)) 0 := by
    have h := ((hasDerivAt_id (0 : ℂ)).const_mul (π * a⁻¹)).fun_neg
    rw [← neg_zero, ← mul_zero (π * a⁻¹)] at d2
    simpa [Function.comp_def] using HasDerivAt.comp (0 : ℂ) d2 h
  have h := ((e1.const_mul C).fun_div (hs.fun_pow 2) (pow_ne_zero 2 hsne)).fun_mul (e2.fun_mul e3)
  rw [show deriv (regularPart a l m) 0 = _ from h.deriv]
  simp only [mul_zero, neg_zero, z1, z2, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    add_zero, exp_zero]
  have hG : exp (π * I * (a + a⁻¹) ^ 2 / 4) * exp (π * I * (I / 2 * (a + a⁻¹)) ^ 2) = 1 := by
    rw [← exp_add, show π * I * (a + a⁻¹) ^ 2 / 4 + π * I * (I / 2 * (a + a⁻¹)) ^ 2 = 0 by
      linear_combination π * I * (a + a⁻¹) ^ 2 / 4 * I_sq, exp_zero]
  have hCs : C / slope a 0 ^ 2 = -(exp (π * I * (a ^ 2 + a⁻¹ ^ 2) / 12) *
      exp (π * I * (l * a + m * a⁻¹) * (a + a⁻¹))) / (4 * π ^ 2) := by
    have hab := mul_inv_cancel₀ h0
    rw [div_eq_div_iff (pow_ne_zero 2 hsne) (by simp [hp]), hC, hs0, exp_add, inv_pow]
    linear_combination 4 * π ^ 2 * exp (π * I * (a + a⁻¹) ^ 2 / 4) *
        exp (π * I * (l * a + m * a⁻¹) * (a + a⁻¹)) * deformedTail q' 0 0 ^ 2 *
        (a⁻¹ ^ 2 * hlaw - deformedTail q 0 0 ^ 2 * (a * a⁻¹ + 1) * hab) -
      4 * π ^ 2 * exp (π * I * (l * a + m * a⁻¹) * (a + a⁻¹)) * a⁻¹ ^ 2 *
        exp (π * I * (a ^ 2 + (a ^ 2)⁻¹) / 12) * deformedTail q' 0 0 ^ 4 * hG
  have e4 : (C * (π * (a + a⁻¹)) * slope a 0 ^ 2 - C * 1 *
      ((2 : ℕ) * slope a 0 ^ (2 - 1) * (π * a⁻¹ * slope a 0))) / (slope a 0 ^ 2) ^ 2 =
        C / slope a 0 ^ 2 * (π * (a - a⁻¹)) := by
    rw [div_eq_iff (pow_ne_zero 2 (pow_ne_zero 2 hsne))]
    push_cast
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero 2 hsne)]
    ring
  rw [e4, mul_one C, hCs]
  field_simp
  ring

/-- The lattice sum over the boundary of the cell. -/
theorem cellIntegral_latticeSum (ha : 0 < a.re) (him : 0 < a.im) (l m : ℤ) {β : ℝ} (h0 : 0 < β)
    (h1 : β < 1) {x : ℂ} (hx : x = I / 2 * (a + a⁻¹) - β * (a * I + a⁻¹ * I))
    (hr : IntegrableOn (fun t : ℝ => integrand a (l * a + m * a⁻¹) (x + t * (a⁻¹ * I))) (Ioi 0))
    (hp : IntegrableOn (fun t : ℝ => integrand a (l * a + m * a⁻¹) (x + t * (a * I))) (Ioi 0)) :
    a⁻¹ * I * (∫ t in Ioi (0 : ℝ), integrand a (l * a + m * a⁻¹) (x + t * (a⁻¹ * I))) -
        a * I * (∫ t in Ioi (0 : ℝ), integrand a (l * a + m * a⁻¹) (x + t * (a * I))) =
      cellIntegral (a * I) (a⁻¹ * I) (-(β * (a * I + a⁻¹ * I))) (latticeSum a l m) := by
  have hpos := im_direction_pos ha him
  have hm := fun (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) => side_mem_openCell hpos h0 h1 ht
  have hn := side_ne_zero hpos h0 h1
  set y := -(β * (a * I + a⁻¹ * I)) with hy
  have hθ {t : ℂ} (ht : t ∈ openCell (a * I) (a⁻¹ * I)) (h : t ≠ 0) :=
    planeTheta_ne_zero_of_mem ha him ht h
  -- folding the two rays
  have er : ∫ t in Ioi (0 : ℝ), integrand a (l * a + m * a⁻¹) (x + t * (a⁻¹ * I)) =
      ∫ t in (0 : ℝ)..1, (latticeSum a l m (y + t * (a⁻¹ * I)) -
        latticeSum a l m (y + a * I + t * (a⁻¹ * I))) := by
    rw [integral_Ioi_eq_integral_tsum hr]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    have e : y + a * I + t * (a⁻¹ * I) = y + t * (a⁻¹ * I) + a * I := by ring
    have h := latticeSum_sub_left ha him l m (hθ (hm t ht).1 (hn t).1)
      (e ▸ hθ (hm t ht).2.1 (hn t).2.1)
    rw [e, h]
    refine tsum_congr fun n => ?_
    congr 1
    rw [hx, hy]
    push_cast
    ring
  have ep : ∫ t in Ioi (0 : ℝ), integrand a (l * a + m * a⁻¹) (x + t * (a * I)) =
      ∫ t in (0 : ℝ)..1, (latticeSum a l m (y + t * (a * I)) -
        latticeSum a l m (y + a⁻¹ * I + t * (a * I))) := by
    rw [integral_Ioi_eq_integral_tsum hp]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    have e : y + a⁻¹ * I + t * (a * I) = y + t * (a * I) + a⁻¹ * I := by ring
    have h := latticeSum_sub_right ha him l m (hθ (hm t ht).2.2.2 (hn t).2.2.2)
      (e ▸ hθ (hm t ht).2.2.1 (hn t).2.2.1)
    rw [e, h]
    refine tsum_congr fun n => ?_
    congr 1
    rw [hx, hy]
    push_cast
    ring
  have hi {u w : ℂ} (h : ∀ t ∈ Icc (0 : ℝ) 1, u + t * w ∈ openCell (a * I) (a⁻¹ * I))
      (h' : ∀ t : ℝ, u + t * w ≠ 0) :
      IntervalIntegrable (fun t : ℝ => latticeSum a l m (u + t * w)) volume 0 1 := by
    simp only [latticeSum_eq ha him]
    refine ContinuousOn.intervalIntegrable_of_Icc zero_le_one (ContinuousOn.div
      ((differentiableOn_regularPart ha him l m).continuousOn.comp (by fun_prop) h) (by fun_prop)
      fun t _ => pow_ne_zero 2 (h' t))
  rw [er, ep, intervalIntegral.integral_sub, intervalIntegral.integral_sub, cellIntegral]
  · ring
  · exact hi (fun t ht => (hm t ht).2.2.2) fun t => (hn t).2.2.2
  · exact hi (fun t ht => (hm t ht).2.2.1) fun t => (hn t).2.2.1
  · exact hi (fun t ht => (hm t ht).1) fun t => (hn t).1
  · exact hi (fun t ht => (hm t ht).2.1) fun t => (hn t).2.1

/-- **The one-variable state integral of the figure-eight knot** is bilinear in the series `G⁰` and
`G¹` at the two nomes. -/
theorem integral_faddeevPhiC_sq {a : ℂ} (ha : 0 < a.re) (him : 0 < a.im) (l m : ℤ) {h : ℝ}
    (hl : |(l * a + m * a⁻¹).re| < h) (hh : h < (a + a⁻¹).re / 2) :
    ∫ t : ℝ, faddeevPhiC a (t + h * I) ^ 2 *
        exp (-π * I * (t + h * I) ^ 2 + 2 * π * (l * a + m * a⁻¹) * (t + h * I)) =
      -(I / 2) * exp (π * I * (a ^ 2 + a⁻¹ ^ 2) / 12) *
        exp (π * I * (l * a + m * a⁻¹) * (a + a⁻¹)) *
          (a * gOne (exp (2 * π * I * a ^ 2)) l * gZero (exp (-2 * π * I * a⁻¹ ^ 2)) (-m) -
            a⁻¹ * gZero (exp (2 * π * I * a ^ 2)) l * gOne (exp (-2 * π * I * a⁻¹ ^ 2)) (-m)) := by
  have h0 : 0 < h := (abs_nonneg _).trans_lt hl
  have hH : 0 < (a + a⁻¹).re / 2 := h0.trans hh
  set s := h / ((a + a⁻¹).re / 2) with hs
  have hs0 : 0 < s := div_pos h0 hH
  have hs1 : s < 1 := (div_lt_one hH).2 hh
  set x := s * (I / 2 * (a + a⁻¹)) with hx
  have hxim : x.im = h := by
    have e : (I / 2 * (a + a⁻¹)).im = (a + a⁻¹).re / 2 := by
      rw [div_mul_eq_mul_div, div_ofNat_im, I_mul_im]
    rw [hx, im_ofReal_mul, e, hs, div_mul_cancel₀ _ hH.ne']
  obtain ⟨e, hr, hp⟩ := integral_line_eq ha him hs0.le hs1 (v := l * a + m * a⁻¹)
    (by rw [← hx, hxim]; exact hl)
  rw [cellIntegral_latticeSum ha him l m (β := (1 - s) / 2) (by linarith) (by linarith)
    (by push_cast; ring) hr hp] at e
  have hshift := integral_add_right_eq_self (μ := volume) (fun t : ℝ =>
    faddeevPhiC a (t + h * I) ^ 2 *
      exp (-π * I * (t + h * I) ^ 2 + 2 * π * (l * a + m * a⁻¹) * (t + h * I))) x.re
  have hxt (t : ℝ) : ((t + x.re : ℝ) : ℂ) + h * I = x + t := by
    rw [← hxim]
    push_cast
    linear_combination re_add_im x
  simp only [hxt] at hshift
  rw [← hshift, e, ← deriv_regularPart ha him, ← cellIntegral_div_sq (im_direction_pos ha him)
    (β := (1 - s) / 2) (by linarith) (by linarith) (differentiableOn_regularPart ha him l m)]
  simp only [← latticeSum_eq ha him]

end HolomorphicBlocks

end
