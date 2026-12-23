import Canon.Lemmas.QuantumGroup.SixJ.TaylorWoodward.Graph
import Canon.Lemmas.QuantumGroup.SixJ.TaylorWoodward.SaddleAlgebra
import Canon.Lemmas.QuantumGroup.SixJ.TaylorWoodward.Shape

/-!
# The saddle of a shape

For the marks of a shape the products of sines do not cancel on the real axis; the saddle of the
phase is unique and `exp (2 π i w)` is an explicit algebraic function of the shape.
-/

noncomputable section

open Complex Tetrahedron Matrix

namespace QuantumGroup.SixJAsymptotic

variable {a : Fin 6 → ℝ}

/-- The six points `exp (2 π i a)`. -/
def shapeUnit (a : Fin 6 → ℝ) (i : Fin 6) : ℂ := exp (2 * Real.pi * a i * I)

/-- `exp (2 π i w)` at the saddle `w`. -/
def saddleUnit (a : Fin 6 → ℝ) : ℂ :=
  (∏ i, shapeUnit a i) * (2 * (starRingEnd ℂ) (markSum (shapeUnit a))) /
    (markPairs (shapeUnit a) - 4 * Real.sqrt (shapeGram a).det)

/-- The sum of the two products of sines. -/
def sineSum (a : Fin 6 → ℝ) (w : ℂ) : ℂ :=
  ∏ b, sin (Real.pi * (markKappa a b - w)) + ∏ b, sin (Real.pi * (w - markTau a b))

theorem shapeUnit_ne_zero (a : Fin 6 → ℝ) (i : Fin 6) : shapeUnit a i ≠ 0 := exp_ne_zero _

theorem inv_shapeUnit (a : Fin 6 → ℝ) : (shapeUnit a)⁻¹ = fun i => (starRingEnd ℂ) (shapeUnit a i) := by
  funext i
  simp [shapeUnit, ← exp_neg, ← exp_conj, conj_ofNat]

theorem markSum_inv_shapeUnit (a : Fin 6 → ℝ) :
    markSum (shapeUnit a)⁻¹ = (starRingEnd ℂ) (markSum (shapeUnit a)) := by
  rw [inv_shapeUnit]
  simp [markSum]

theorem shapeUnit_add_inv (a : Fin 6 → ℝ) (i : Fin 6) :
    (shapeUnit a i + (shapeUnit a i)⁻¹) / 2 = (Real.cos (2 * Real.pi * a i) : ℂ) := by
  rw [shapeUnit, ← exp_neg, ofReal_cos, cos]
  push_cast
  ring_nf

theorem shapeUnit_sub_inv (a : Fin 6 → ℝ) (i : Fin 6) :
    shapeUnit a i - (shapeUnit a i)⁻¹ = 2 * I * (Real.sin (2 * Real.pi * a i) : ℂ) := by
  rw [shapeUnit, ← exp_neg, ofReal_sin, sin]
  push_cast
  simp only [neg_mul]
  linear_combination (exp (2 * ↑Real.pi * ↑(a i) * I) - exp (-(2 * ↑Real.pi * ↑(a i) * I))) * I_sq

theorem det_shapeGram (a : Fin 6 → ℝ) :
    (shapeGram a).det = gramPoly fun i => Real.cos (2 * Real.pi * a i) := by
  rw [det_succ_row_zero]
  simp [Fin.sum_univ_succ, det_fin_three, shapeGram, edgeGram, gramPoly, Fin.succAbove]
  ring

/-- The middle coefficient is real and negative. -/
theorem markPairs_shapeUnit (a : Fin 6 → ℝ) : markPairs (shapeUnit a) =
    ((-4 * (Real.sin (2 * Real.pi * a 0) * Real.sin (2 * Real.pi * a 3) +
      Real.sin (2 * Real.pi * a 1) * Real.sin (2 * Real.pi * a 4) +
      Real.sin (2 * Real.pi * a 2) * Real.sin (2 * Real.pi * a 5)) : ℝ) : ℂ) := by
  simp only [markPairs, shapeUnit_sub_inv]
  push_cast
  linear_combination (4 * (sin (2 * (Real.pi : ℂ) * a 0) * sin (2 * (Real.pi : ℂ) * a 3) +
    sin (2 * (Real.pi : ℂ) * a 1) * sin (2 * (Real.pi : ℂ) * a 4) +
    sin (2 * (Real.pi : ℂ) * a 2) * sin (2 * (Real.pi : ℂ) * a 5))) * I_sq

/-- The discriminant is sixteen times the Gram determinant. -/
theorem markPairs_sq_sub_shape (a : Fin 6 → ℝ) :
    markPairs (shapeUnit a) ^ 2 -
        4 * markSum (shapeUnit a) * (starRingEnd ℂ) (markSum (shapeUnit a)) =
      16 * ((shapeGram a).det : ℂ) := by
  rw [← markSum_inv_shapeUnit, markPairs_sq_sub (shapeUnit_ne_zero a), det_shapeGram]
  simp only [shapeUnit_add_inv, gramPoly]
  push_cast
  rfl

theorem sin_pi_mul_sub (x : ℝ) (w : ℂ) : sin (Real.pi * (w - x)) =
    -exp (-(Real.pi * (w - x) * I)) *
      (1 - exp (2 * Real.pi * w * I) * (exp (2 * Real.pi * x * I))⁻¹) / (2 * I) := by
  have e : exp (2 * Real.pi * w * I) * (exp (2 * Real.pi * x * I))⁻¹ =
      exp (Real.pi * (w - x) * I) * exp (Real.pi * (w - x) * I) := by
    rw [← exp_neg, ← exp_add, ← exp_add]; ring_nf
  have e' : exp (-(Real.pi * (w - x) * I)) * exp (Real.pi * (w - x) * I) = 1 := by
    rw [← exp_add]; simp
  rw [sin, e, eq_div_iff (mul_ne_zero two_ne_zero I_ne_zero)]
  simp only [neg_mul]
  linear_combination (exp (-((Real.pi : ℂ) * (w - x) * I)) - exp ((Real.pi : ℂ) * (w - x) * I)) *
    I_sq - exp ((Real.pi : ℂ) * (w - x) * I) * e'

theorem sin_pi_mul_sub' (x : ℝ) (w : ℂ) : sin (Real.pi * ((x : ℂ) - w)) =
    exp (-(Real.pi * (w - x) * I)) *
      (1 - exp (2 * Real.pi * w * I) * (exp (2 * Real.pi * x * I))⁻¹) / (2 * I) := by
  rw [show (Real.pi : ℂ) * ((x : ℂ) - w) = -(Real.pi * (w - x)) by ring, sin_neg, sin_pi_mul_sub]
  ring

/-- The sum of the two products is a multiple of the quadratic. -/
theorem sineSum_eq (a : Fin 6 → ℝ) (w : ℂ) :
    sineSum a w = (∏ i, shapeUnit a i) * (exp (2 * Real.pi * w * I))⁻¹ / 16 *
      markQuad (shapeUnit a) (exp (2 * Real.pi * w * I) / ∏ i, shapeUnit a i) := by
  set u := exp (2 * Real.pi * w * I) with hu
  have hσ : ∏ i, shapeUnit a i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => shapeUnit_ne_zero a i
  have hu0 : u ≠ 0 := exp_ne_zero _
  have key := prod_sub_prod (shapeUnit_ne_zero a) (u / ∏ i, shapeUnit a i)
  simp only [← Fin.prod_univ_six, mul_div_cancel₀ _ hσ] at key
  have hτ : exp (-(Real.pi * (w - markTau a 0) * I)) * exp (-(Real.pi * (w - markTau a 1) * I)) *
      exp (-(Real.pi * (w - markTau a 2) * I)) * exp (-(Real.pi * (w - markTau a 3) * I)) =
      (∏ i, shapeUnit a i) * u⁻¹ * u⁻¹ := by
    simp only [hu, Fin.prod_univ_six, shapeUnit, ← exp_neg, ← exp_add, markTau]
    simp
    ring_nf
  have hκ : exp (-(Real.pi * (w - markKappa a 0) * I)) *
      exp (-(Real.pi * (w - markKappa a 1) * I)) *
      exp (-(Real.pi * (w - markKappa a 2) * I)) * exp (-(Real.pi * (w - markKappa a 3) * I)) =
      -((∏ i, shapeUnit a i) * u⁻¹ * u⁻¹) := by
    rw [← hτ, neg_eq_neg_one_mul (_ * exp _), ← exp_pi_mul_I]
    simp only [← exp_add]
    congr 1
    simp [markTau, markKappa]
    ring
  have h1 : exp (2 * Real.pi * (markKappa a 3 : ℝ) * I) = 1 := by
    simp [markKappa, exp_two_pi_mul_I]
  have hq : ∀ i, exp (2 * Real.pi * (markTau a i : ℝ) * I) = ![shapeUnit a 0 * shapeUnit a 1 *
      shapeUnit a 2, shapeUnit a 0 * shapeUnit a 4 * shapeUnit a 5,
      shapeUnit a 3 * shapeUnit a 1 * shapeUnit a 5,
      shapeUnit a 3 * shapeUnit a 4 * shapeUnit a 2] i := fun i => by
    fin_cases i <;> simp [markTau, shapeUnit, ← exp_add] <;> ring_nf
  have hr : ∀ i : Fin 3, exp (2 * Real.pi * (markKappa a i.castSucc : ℝ) * I) =
      ![shapeUnit a 0 * shapeUnit a 1 * shapeUnit a 3 * shapeUnit a 4,
      shapeUnit a 0 * shapeUnit a 2 * shapeUnit a 3 * shapeUnit a 5,
      shapeUnit a 1 * shapeUnit a 2 * shapeUnit a 4 * shapeUnit a 5] i := fun i => by
    fin_cases i <;> simp [markKappa, shapeUnit, ← exp_add] <;> ring_nf
  have r0 := hr 0; have r1 := hr 1; have r2 := hr 2
  simp only [Fin.castSucc_zero, Fin.castSucc_one, Matrix.cons_val,
    show (2 : Fin 3).castSucc = (2 : Fin 4) from rfl] at r0 r1 r2
  simp only [sineSum, Fin.prod_univ_four, sin_pi_mul_sub, sin_pi_mul_sub', ← hu, h1, r0, r1, r2,
    hq 0, hq 1, hq 2, hq 3, Matrix.cons_val, inv_one, mul_one]
  have hI : (2 * I : ℂ) * (2 * I) * (2 * I) * (2 * I) = 16 := by
    linear_combination (16 * (I * I - 1)) * I_mul_I
  set p := fun q : ℂ => 1 - u * q⁻¹
  rw [show ∀ A B C D A' B' C' D' : ℂ, A / (2 * I) * (B / (2 * I)) * (C / (2 * I)) * (D / (2 * I)) +
    A' / (2 * I) * (B' / (2 * I)) * (C' / (2 * I)) * (D' / (2 * I)) =
    (A * B * C * D + A' * B' * C' * D') / 16 from fun _ _ _ _ _ _ _ _ => by
      rw [div_mul_div_comm, div_mul_div_comm, div_mul_div_comm, div_mul_div_comm,
        div_mul_div_comm, div_mul_div_comm, hI]; ring]
  linear_combination (norm := (field_simp; ring))
    ((∏ i, shapeUnit a i) * u⁻¹ * u⁻¹ / 16) * key +
    ((1 - u * (shapeUnit a 0 * shapeUnit a 1 * shapeUnit a 2)⁻¹) *
      (1 - u * (shapeUnit a 0 * shapeUnit a 4 * shapeUnit a 5)⁻¹) *
      (1 - u * (shapeUnit a 3 * shapeUnit a 1 * shapeUnit a 5)⁻¹) *
      (1 - u * (shapeUnit a 3 * shapeUnit a 4 * shapeUnit a 2)⁻¹) / 16) * hτ +
    ((1 - u * (shapeUnit a 0 * shapeUnit a 1 * shapeUnit a 3 * shapeUnit a 4)⁻¹) *
      (1 - u * (shapeUnit a 0 * shapeUnit a 2 * shapeUnit a 3 * shapeUnit a 5)⁻¹) *
      (1 - u * (shapeUnit a 1 * shapeUnit a 2 * shapeUnit a 4 * shapeUnit a 5)⁻¹) *
      (1 - u) / 16) * hκ

namespace IsShape

theorem markPairs_re_neg (h : IsShape a) : (markPairs (shapeUnit a)).re < 0 := by
  have hs : ∀ i, 0 < Real.sin (2 * Real.pi * a i) := fun i =>
    Real.sin_pos_of_pos_of_lt_pi (by have := h.pos i; positivity)
      (by nlinarith [Real.pi_pos, h.lt_half i])
  rw [markPairs_shapeUnit, ofReal_re]
  nlinarith [mul_pos (hs 0) (hs 3), mul_pos (hs 1) (hs 4), mul_pos (hs 2) (hs 5)]

/-- The middle coefficient dominates. -/
theorem two_mul_norm_markSum_lt (h : IsShape a) :
    2 * ‖markSum (shapeUnit a)‖ < -(markPairs (shapeUnit a)).re := by
  have e := congrArg Complex.re (markPairs_sq_sub_shape a)
  rw [markPairs_shapeUnit, mul_assoc (4 : ℂ), mul_conj'] at e
  have hD := h.markPairs_re_neg
  rw [markPairs_shapeUnit, ofReal_re] at hD ⊢
  simp only [sq, sub_re, mul_re, re_ofNat, im_ofNat, ofReal_re, ofReal_im, mul_zero,
    zero_mul, sub_zero] at e
  nlinarith [h.det_pos, norm_nonneg (markSum (shapeUnit a))]

/-- On the real axis the products do not cancel. -/
theorem hasGap (h : IsShape a) : h.marks.HasGap := by
  intro x hx
  have h0 : sineSum a (x : ℂ) = 0 := by
    have := congrArg ((↑) : ℝ → ℂ) hx
    simpa [sineSum, IsShape.marks] using this
  rw [sineSum_eq] at h0
  set σ := ∏ i, shapeUnit a i
  set v := exp (2 * Real.pi * (x : ℂ) * I) / σ with hv
  have hσ : ‖σ‖ = 1 := by simp [σ, norm_prod, shapeUnit, norm_exp]
  have hv1 : ‖v‖ = 1 := by rw [hv, norm_div, hσ]; simp [norm_exp]
  have hq : markQuad (shapeUnit a) v = 0 := (mul_eq_zero.1 h0).resolve_left (by
    refine div_ne_zero (mul_ne_zero (fun hc => ?_) (inv_ne_zero (exp_ne_zero _))) (by norm_num)
    simp [hc] at hσ)
  rw [markQuad, markSum_inv_shapeUnit] at hq
  have e : markPairs (shapeUnit a) * v =
      markSum (shapeUnit a) * v ^ 2 + (starRingEnd ℂ) (markSum (shapeUnit a)) := by
    linear_combination -hq
  have hle := norm_add_le (markSum (shapeUnit a) * v ^ 2)
    ((starRingEnd ℂ) (markSum (shapeUnit a)))
  rw [← e, norm_mul, norm_mul, norm_pow, hv1, norm_conj] at hle
  have := abs_re_le_norm (markPairs (shapeUnit a))
  linarith [h.two_mul_norm_markSum_lt, neg_abs_le (markPairs (shapeUnit a)).re]

theorem denominator_ne_zero (h : IsShape a) :
    markPairs (shapeUnit a) - 4 * Real.sqrt (shapeGram a).det ≠ 0 := fun hc => by
  have := congrArg Complex.re hc
  simp at this
  linarith [h.markPairs_re_neg, Real.sqrt_nonneg (shapeGram a).det]

/-- Above the axis a zero of the sum has the stated algebraic position. -/
theorem root_eq (h : IsShape a) {w : ℂ} (hw : 0 < w.im) (h0 : sineSum a w = 0) :
    exp (2 * Real.pi * w * I) = saddleUnit a ∧
      (2 * markSum (shapeUnit a) * (exp (2 * Real.pi * w * I) / ∏ i, shapeUnit a i) -
        markPairs (shapeUnit a)) / 4 = (Real.sqrt (shapeGram a).det : ℂ) := by
  rw [sineSum_eq] at h0
  set σ := ∏ i, shapeUnit a i with hσdef
  have hσ : ‖σ‖ = 1 := by simp [σ, norm_prod, shapeUnit, norm_exp]
  have hσ0 : σ ≠ 0 := fun hc => by simp [hc] at hσ
  set v := exp (2 * Real.pi * w * I) / σ with hv
  have hv1 : ‖v‖ < 1 := by
    rw [hv, norm_div, hσ, div_one, norm_exp]
    refine Real.exp_lt_one_iff.2 ?_
    simp
    positivity
  have hq : markQuad (shapeUnit a) v = 0 := (mul_eq_zero.1 h0).resolve_left
    (div_ne_zero (mul_ne_zero hσ0 (inv_ne_zero (exp_ne_zero _))) (by norm_num))
  rw [markQuad, markSum_inv_shapeUnit] at hq
  set R := (Real.sqrt (shapeGram a).det : ℂ) with hR
  have hR2 : R ^ 2 = ((shapeGram a).det : ℂ) := by
    rw [hR, ← ofReal_pow, Real.sq_sqrt h.det_pos.le]
  have hsq : ((2 * markSum (shapeUnit a) * v - markPairs (shapeUnit a)) / 4) ^ 2 = R ^ 2 := by
    rw [hR2]
    linear_combination (markPairs_sq_sub_shape a) / 16 + markSum (shapeUnit a) / 4 * hq
  have hr : (2 * markSum (shapeUnit a) * v - markPairs (shapeUnit a)) / 4 = R := by
    refine (sq_eq_sq_iff_eq_or_eq_neg.1 hsq).resolve_right fun hc => ?_
    have e : 2 * markSum (shapeUnit a) * v = markPairs (shapeUnit a) - 4 * R := by
      linear_combination 4 * hc
    have h1 : ‖2 * markSum (shapeUnit a) * v‖ ≤ 2 * ‖markSum (shapeUnit a)‖ := by
      rw [norm_mul, norm_mul, RCLike.norm_ofNat]
      exact mul_le_of_le_one_right (by positivity) hv1.le
    have h2 := abs_re_le_norm (2 * markSum (shapeUnit a) * v)
    rw [congrArg Complex.re e] at h2
    simp only [hR, sub_re, mul_re, re_ofNat, im_ofNat, ofReal_re, ofReal_im, mul_zero,
      sub_zero] at h2
    linarith [h.two_mul_norm_markSum_lt, neg_abs_le ((markPairs (shapeUnit a)).re -
      4 * Real.sqrt (shapeGram a).det), Real.sqrt_nonneg (shapeGram a).det]
  refine ⟨?_, hr⟩
  have hd := h.denominator_ne_zero
  have e : v = 2 * (starRingEnd ℂ) (markSum (shapeUnit a)) /
      (markPairs (shapeUnit a) - 4 * R) := by
    rw [eq_div_iff hd]
    linear_combination 4 * v * hr - 2 * hq
  rw [saddleUnit, ← hσdef, ← hR, mul_div_assoc, ← e, hv, mul_div_cancel₀ _ hσ0]

end IsShape

end QuantumGroup.SixJAsymptotic
