/-
The one-variable state integral of the figure-eight knot on two rays.
-/
import Canon.Lemmas.StatementNotions.HolomorphicBlocks.Cell
import Canon.Lemmas.StatementNotions.HolomorphicBlocks.Dilogarithm

/-!
# The one-variable state integral of the figure-eight knot on two rays

For a parameter `a` in the open first quadrant the integral of `Φ_a(x)² exp (-πix² + 2πvx)` over a
horizontal line is brought to two rays with the directions `ia` and `i / a`.  The poles of the
integrand are between the rays.

## Main results

* `HolomorphicBlocks.integral_line_eq`: the integral over the line in terms of the two rays.
-/

noncomputable section

open Complex MeasureTheory Set

open scoped ComplexConjugate Real

namespace HolomorphicBlocks

/-- The integrand, with the quantum dilogarithm as a quotient of products. -/
def integrand (a v x : ℂ) : ℂ :=
  (numer a x / denom a x) ^ 2 * exp (-π * I * x ^ 2 + 2 * π * v * x)

variable {a : ℂ}

/-- On the left of the poles, and at the negatives of the points on their right, the products are
small perturbations of `1`. -/
theorem exists_gap (ha : 0 < a.re) (him : 0 < a.im) {s : ℝ} (h0 : 0 ≤ s) (h1 : s < 1) :
    ∃ δ > 0, ∀ α β : ℝ, 0 ≤ α → 0 ≤ β →
      ((a * (s * (I / 2 * (a + a⁻¹)) - α + β * (a * I) + I / 2 * (a + a⁻¹))).re ≤ -δ ∧
        (a⁻¹ * (s * (I / 2 * (a + a⁻¹)) - α + β * (a * I) - I / 2 * (a + a⁻¹))).re ≤ -δ) ∧
      ((a * (-(s * (I / 2 * (a + a⁻¹)) + α + β * (a⁻¹ * I)) + I / 2 * (a + a⁻¹))).re ≤ -δ ∧
        (a⁻¹ * (-(s * (I / 2 * (a + a⁻¹)) + α + β * (a⁻¹ * I)) - I / 2 * (a + a⁻¹))).re ≤ -δ) := by
  obtain ⟨hi1, hi2⟩ := inv_quadrant ha him
  have hne : a ≠ 0 := fun h => by simp [h] at ha
  have hA : 0 < (a ^ 2).im := by
    rw [sq, mul_im]; linarith [mul_pos ha him, mul_pos him ha]
  have hB : (a⁻¹ ^ 2).im < 0 := by
    rw [sq, mul_im]; linarith [mul_neg_of_pos_of_neg hi1 hi2, mul_neg_of_neg_of_pos hi2 hi1]
  refine ⟨(1 - s) / 2 * min (a ^ 2).im (-(a⁻¹ ^ 2).im),
    mul_pos (by linarith) (lt_min hA (neg_pos.2 hB)), fun α β hα hβ => ?_⟩
  have m1 := min_le_left (a ^ 2).im (-(a⁻¹ ^ 2).im)
  have m2 := min_le_right (a ^ 2).im (-(a⁻¹ ^ 2).im)
  have k1 := mul_le_mul_of_nonneg_left m1 (by linarith : 0 ≤ (1 - s) / 2)
  have k2 := mul_le_mul_of_nonneg_left m2 (by linarith : 0 ≤ (1 - s) / 2)
  have e1 : a * (s * (I / 2 * (a + a⁻¹)) - α + β * (a * I) + I / 2 * (a + a⁻¹)) =
      ((1 + s) / 2 : ℝ) * ((a ^ 2 + 1) * I) - α * a + β * (a ^ 2 * I) := by
    push_cast; field_simp; ring
  have e2 : a⁻¹ * (s * (I / 2 * (a + a⁻¹)) - α + β * (a * I) - I / 2 * (a + a⁻¹)) =
      (-(1 - s) / 2 : ℝ) * ((a⁻¹ ^ 2 + 1) * I) - α * a⁻¹ + β * I := by
    push_cast; field_simp; ring
  have e3 : a * (-(s * (I / 2 * (a + a⁻¹)) + α + β * (a⁻¹ * I)) + I / 2 * (a + a⁻¹)) =
      ((1 - s) / 2 : ℝ) * ((a ^ 2 + 1) * I) - α * a - β * I := by
    push_cast; field_simp; ring
  have e4 : a⁻¹ * (-(s * (I / 2 * (a + a⁻¹)) + α + β * (a⁻¹ * I)) - I / 2 * (a + a⁻¹)) =
      (-(1 + s) / 2 : ℝ) * ((a⁻¹ ^ 2 + 1) * I) - α * a⁻¹ - β * (a⁻¹ ^ 2 * I) := by
    push_cast; field_simp; ring
  rw [e1, e2, e3, e4]
  simp only [add_re, sub_re, re_ofReal_mul, mul_I_re, add_im, one_im, add_zero, ofReal_im, neg_zero]
  have n1 := mul_nonneg hα ha.le
  have n2 := mul_nonneg hα hi1.le
  have n3 := mul_nonneg hβ hA.le
  have n4 := mul_nonneg hβ (neg_pos.2 hB).le
  have n5 := mul_nonneg h0 hA.le
  have n6 := mul_nonneg h0 (neg_pos.2 hB).le
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith

/-- The left half of a line through a point below the first pole. -/
theorem integral_left (ha : 0 < a.re) (him : 0 < a.im) {v : ℂ} {s : ℝ} (h0 : 0 ≤ s) (h1 : s < 1)
    (hv : |v.re| < (s * (I / 2 * (a + a⁻¹))).im) :
    let x := s * (I / 2 * (a + a⁻¹))
    (-∫ t in Ioi (0 : ℝ), integrand a v (x - t) =
      a * I * ∫ t in Ioi (0 : ℝ), integrand a v (x + t * (a * I))) ∧
      IntegrableOn (fun t : ℝ => integrand a v (x - t)) (Ioi 0) ∧
        IntegrableOn (fun t : ℝ => integrand a v (x + t * (a * I))) (Ioi 0) := by
  intro x
  obtain ⟨δ, hδ, hgap⟩ := exists_gap ha him h0 h1
  obtain ⟨M, hM⟩ := exists_norm_div_le ha him hδ
  have key : ∀ z ∈ sector x ((-1 : ℝ) : ℂ) (a * I), denom a z ≠ 0 ∧
      ‖numer a z / denom a z‖ ≤ M := by
    rintro z ⟨α, β, hα, hβ, rfl⟩
    obtain ⟨⟨g1, g2⟩, -⟩ := hgap α β hα hβ
    have e : x + α * ((-1 : ℝ) : ℂ) + β * (a * I) = x - α + β * (a * I) := by push_cast; ring
    rw [e]
    exact ⟨(hM _ g1 g2).2.1, (hM _ g1 g2).2.2.1⟩
  have h := integral_gaussian_ray (σ := -1) (by norm_num) (x := x) (w := a * I) (v := v)
    (by simpa using ha) (by simpa using him) hv (g := fun z => (numer a z / denom a z) ^ 2)
    (M := M ^ 2) (((differentiable_numer ha him).differentiableOn.fun_div
      (differentiable_denom ha him).differentiableOn fun z hz => (key z hz).1).fun_pow 2)
    fun z hz => by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (key z hz).2 2
  simpa [integrand, sub_eq_add_neg] using h

/-- The right half of a line through a point below the first pole. -/
theorem integral_right (ha : 0 < a.re) (him : 0 < a.im) {v : ℂ} {s : ℝ} (h0 : 0 ≤ s) (h1 : s < 1)
    (hv : |v.re| < (s * (I / 2 * (a + a⁻¹))).im) :
    let x := s * (I / 2 * (a + a⁻¹))
    let f := fun z => (exp (π * I * (a ^ 2 + (a ^ 2)⁻¹) / 12) * (denom a (-z) / numer a (-z))) ^ 2 *
      exp (π * I * z ^ 2 + 2 * π * v * z)
    (∫ t in Ioi (0 : ℝ), f (x + t) = a⁻¹ * I * ∫ t in Ioi (0 : ℝ), f (x + t * (a⁻¹ * I))) ∧
      IntegrableOn (fun t : ℝ => f (x + t)) (Ioi 0) ∧
        IntegrableOn (fun t : ℝ => f (x + t * (a⁻¹ * I))) (Ioi 0) := by
  intro x f
  obtain ⟨hi1, hi2⟩ := inv_quadrant ha him
  obtain ⟨δ, hδ, hgap⟩ := exists_gap ha him h0 h1
  obtain ⟨M, hM⟩ := exists_norm_div_le ha him hδ
  set κ := exp (π * I * (a ^ 2 + (a ^ 2)⁻¹) / 12)
  have key : ∀ z ∈ sector x ((1 : ℝ) : ℂ) (a⁻¹ * I), numer a (-z) ≠ 0 ∧
      ‖denom a (-z) / numer a (-z)‖ ≤ M := by
    rintro z ⟨α, β, hα, hβ, rfl⟩
    obtain ⟨-, g1, g2⟩ := hgap α β hα hβ
    have e : x + α * ((1 : ℝ) : ℂ) + β * (a⁻¹ * I) = x + α + β * (a⁻¹ * I) := by push_cast; ring
    rw [e]
    exact ⟨(hM _ g1 g2).1, (hM _ g1 g2).2.2.2⟩
  have hn := differentiable_numer ha him
  have hd := differentiable_denom ha him
  have h := integral_gaussian_ray (σ := 1) (by norm_num) (x := x) (w := a⁻¹ * I) (v := v)
    (by simpa using hi1) (by simpa using hi2) hv
    (g := fun z => (κ * (denom a (-z) / numer a (-z))) ^ 2) (M := (‖κ‖ * M) ^ 2)
    ((DifferentiableOn.const_mul (DifferentiableOn.fun_div (by fun_prop) (by fun_prop)
      fun z hz => (key z hz).1) κ).fun_pow 2)
    fun z hz => by
      rw [norm_pow, norm_mul]
      exact pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left (key z hz).2 (norm_nonneg κ)) 2
  simpa [f] using h

/-- The zeros of the denominator. -/
theorem denom_ne_zero (ha : 0 < a.re) (him : 0 < a.im) {t : ℂ}
    (ht : ∀ (k : ℤ) (n : ℕ), t ≠ k * (a * I) + n * (a⁻¹ * I)) :
    denom a (I / 2 * (a + a⁻¹) + t) ≠ 0 := by
  have hne : a ≠ 0 := fun h => by simp [h] at ha
  refine qProd_ne_zero (norm_nome_lt ha him).2 fun n h => ?_
  rw [add_sub_cancel_left, ← exp_nat_mul, ← exp_add, exp_eq_one_iff] at h
  obtain ⟨k, hk⟩ := h
  refine ht k n ?_
  have hp : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  field_simp at hk ⊢
  linear_combination hk

/-- The two directions are positively oriented. -/
theorem im_direction_pos (ha : 0 < a.re) (him : 0 < a.im) :
    0 < (a * I * conj (a⁻¹ * I)).im := by
  obtain ⟨hi1, hi2⟩ := inv_quadrant ha him
  have e : (a * I * conj (a⁻¹ * I)).im = a.im * a⁻¹.re - a.re * a⁻¹.im := by
    simp only [map_mul, conj_I, mul_im, mul_re, conj_re, conj_im, I_re, I_im, neg_re, neg_im]
    ring
  rw [e]
  linarith [mul_pos him hi1, mul_neg_of_pos_of_neg ha hi2]

/-- **The integral over a line on two rays.** -/
theorem integral_line_eq (ha : 0 < a.re) (him : 0 < a.im) {v : ℂ} {s : ℝ} (h0 : 0 ≤ s) (h1 : s < 1)
    (hv : |v.re| < (s * (I / 2 * (a + a⁻¹))).im) :
    let x := s * (I / 2 * (a + a⁻¹))
    (∫ t : ℝ, faddeevPhiC a (x + t) ^ 2 * exp (-π * I * (x + t) ^ 2 + 2 * π * v * (x + t)) =
      a⁻¹ * I * (∫ t in Ioi (0 : ℝ), integrand a v (x + t * (a⁻¹ * I))) -
        a * I * ∫ t in Ioi (0 : ℝ), integrand a v (x + t * (a * I))) ∧
      IntegrableOn (fun t : ℝ => integrand a v (x + t * (a⁻¹ * I))) (Ioi 0) ∧
        IntegrableOn (fun t : ℝ => integrand a v (x + t * (a * I))) (Ioi 0) := by
  intro x
  obtain ⟨hi1, hi2⟩ := inv_quadrant ha him
  obtain ⟨L, iL, iL'⟩ := integral_left ha him h0 h1 hv
  obtain ⟨R, iR, iR'⟩ := integral_right ha him h0 h1 hv
  obtain ⟨δ, hδ, hgap⟩ := exists_gap ha him h0 h1
  obtain ⟨M, hM⟩ := exists_norm_div_le ha him hδ
  set κ := exp (π * I * (a ^ 2 + (a ^ 2)⁻¹) / 12)
  have hsq (z u : ℂ) : (κ * u) ^ 2 * exp (π * I * z ^ 2 + 2 * π * v * z) =
      (κ * exp (π * I * z ^ 2) * u) ^ 2 * exp (-π * I * z ^ 2 + 2 * π * v * z) := by
    have : exp (π * I * z ^ 2 + 2 * π * v * z) =
        exp (π * I * z ^ 2) ^ 2 * exp (-π * I * z ^ 2 + 2 * π * v * z) := by
      rw [← exp_nat_mul, ← exp_add]
      congr 1
      push_cast
      ring
    rw [this]
    ring
  have hstrip (t : ℝ) : |(x + t).im| < (a + a⁻¹).re / 2 := by
    have e : (x + t).im = s * ((a + a⁻¹).re / 2) := by
      rw [add_im, ofReal_im, add_zero, im_ofReal_mul, div_mul_eq_mul_div, div_ofNat_im, I_mul_im]
    have hpos : 0 < (a + a⁻¹).re / 2 := by rw [add_re]; linarith
    rw [e, abs_of_nonneg (by positivity)]
    exact mul_lt_of_lt_one_left hpos h1
  -- the two formulas for the quantum dilogarithm on the two halves
  have eL (t : ℝ) (ht : 0 ≤ t) : integrand a v (x - t) =
      faddeevPhiC a (x + (-t : ℝ)) ^ 2 *
        exp (-π * I * (x + (-t : ℝ)) ^ 2 + 2 * π * v * (x + (-t : ℝ))) := by
    have g := (hgap t 0 ht le_rfl).1
    simp only [ofReal_zero, zero_mul, add_zero] at g
    have hn := (hM (x - t) g.1 g.2).2.1
    have h := faddeevPhiC_mul_denom ha him (hstrip (-t))
    rw [ofReal_neg, ← sub_eq_add_neg] at h ⊢
    rw [integrand, ← h, mul_div_cancel_right₀ _ hn]
  have eR (t : ℝ) (ht : 0 ≤ t) : (κ * (denom a (-(x + t)) / numer a (-(x + t)))) ^ 2 *
      exp (π * I * (x + t) ^ 2 + 2 * π * v * (x + t)) =
        faddeevPhiC a (x + t) ^ 2 * exp (-π * I * (x + t) ^ 2 + 2 * π * v * (x + t)) := by
    have g := (hgap t 0 ht le_rfl).2
    simp only [ofReal_zero, zero_mul, add_zero] at g
    have hn := (hM (-(x + t)) g.1 g.2).1
    have h := faddeevPhiC_mul_numer_neg ha him (hstrip t)
    rw [hsq, mul_div_assoc', ← h, mul_div_cancel_right₀ _ hn]
  -- the two formulas agree on the ray on the right
  have eR' (t : ℝ) (ht : 0 ≤ t) :
      (κ * (denom a (-(x + t * (a⁻¹ * I))) / numer a (-(x + t * (a⁻¹ * I))))) ^ 2 *
        exp (π * I * (x + t * (a⁻¹ * I)) ^ 2 + 2 * π * v * (x + t * (a⁻¹ * I))) =
          integrand a v (x + t * (a⁻¹ * I)) := by
    set z := x + t * (a⁻¹ * I) with hz
    have g := (hgap 0 t le_rfl ht).2
    simp only [ofReal_zero, add_zero] at g
    have hn := (hM (-z) g.1 g.2).1
    have hd : denom a z ≠ 0 := by
      have e : z = I / 2 * (a + a⁻¹) +
          ((-(1 - s) / 2 : ℝ) * (a * I) + (t - (1 - s) / 2 : ℝ) * (a⁻¹ * I)) := by
        simp only [hz, x]
        push_cast
        ring
      rw [e]
      refine denom_ne_zero ha him fun k n h => ?_
      have h1' := (im_mul_conj (p := a * I) (r := a⁻¹ * I) (-(1 - s) / 2) (t - (1 - s) / 2)).1
      have h2' := (im_mul_conj (p := a * I) (r := a⁻¹ * I) k n).1
      push_cast at h1' h2' h
      rw [h, h2'] at h1'
      have h3 := mul_right_cancel₀ (im_direction_pos ha him).ne' h1'
      have h4 : (-1 : ℝ) < k := by rw [h3]; linarith
      have h5 : (k : ℝ) < 0 := by rw [h3]; linarith
      have h4' : -1 < k := by exact_mod_cast h4
      have h5' : k < 0 := by exact_mod_cast h5
      omega
    have h := numer_mul_numer_neg ha him z
    rw [hsq, integrand]
    congr 2
    field_simp
    linear_combination -h
  have hI : IntegrableOn (fun t : ℝ => faddeevPhiC a (x + t) ^ 2 *
      exp (-π * I * (x + t) ^ 2 + 2 * π * v * (x + t))) (Ioi 0) :=
    iR.congr_fun (fun t ht => eR t (mem_Ioi.1 ht).le) measurableSet_Ioi
  have hI' : IntegrableOn (fun t : ℝ => faddeevPhiC a (x + (-t : ℝ)) ^ 2 *
      exp (-π * I * (x + (-t : ℝ)) ^ 2 + 2 * π * v * (x + (-t : ℝ)))) (Ioi 0) :=
    iL.congr_fun (fun t ht => eL t (mem_Ioi.1 ht).le) measurableSet_Ioi
  refine ⟨?_, iR'.congr_fun (fun t ht => eR' t (mem_Ioi.1 ht).le) measurableSet_Ioi, iL'⟩
  have hI'' := (neg_zero (G := ℝ) ▸ hI').comp_neg_Iio
  simp only [neg_neg] at hI''
  have hn := integral_comp_neg_Ioi 0 fun t : ℝ => faddeevPhiC a (x + t) ^ 2 *
    exp (-π * I * (x + t) ^ 2 + 2 * π * v * (x + t))
  rw [neg_zero, ← setIntegral_congr_fun measurableSet_Ioi
    fun t ht => eL t (mem_Ioi.1 ht).le] at hn
  rw [← intervalIntegral.integral_Iic_add_Ioi (Iff.mpr integrableOn_Iic_iff_integrableOn_Iio hI'')
    hI, ← hn, ← setIntegral_congr_fun measurableSet_Ioi fun t ht => eR t (mem_Ioi.1 ht).le,
    ← setIntegral_congr_fun measurableSet_Ioi fun t ht => eR' t (mem_Ioi.1 ht).le]
  linear_combination R - L

end HolomorphicBlocks

end
