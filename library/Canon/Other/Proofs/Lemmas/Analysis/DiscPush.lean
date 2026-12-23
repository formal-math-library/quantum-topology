import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The hyperbolic fields of the disc

The fields `-i (e^{-iσ} w² + e^{iσ}) + 2 i cos δ w` are tangent to the unit circle and vanish at its
points of angles `σ + δ` and `σ - δ`. In the coordinate of the right half plane with these points at
zero and infinity the flow multiplies by `exp (2 t sin δ)`.

## Main definitions

* `Canon.DiscPush.field`, `Canon.DiscPush.point`, `Canon.DiscPush.coord`, `Canon.DiscPush.endPoint`

## Main results

* `Canon.DiscPush.re_conj_mul_field`, `Canon.DiscPush.hasDerivAt_point_exp`
* `Canon.DiscPush.norm_point_lt_one_iff`
-/

noncomputable section

open Complex ComplexConjugate

namespace Canon.DiscPush

variable (σ δ : ℝ)

/-- The field that pushes the disc from the point of angle `σ + δ` to that of angle `σ - δ`. -/
def field (w : ℂ) : ℂ :=
  -I * (cexp (-(σ * I)) * w ^ 2 + cexp (σ * I)) + 2 * I * Real.cos δ * w

/-- The point of the disc with a given coordinate in the right half plane. -/
def point (u : ℂ) : ℂ :=
  cexp (σ * I) * ((u * cexp (-(δ * I)) + I) / (u + I * cexp (-(δ * I))))

/-- The coordinate in the right half plane of a point of the disc. -/
def coord (w : ℂ) : ℂ :=
  I * (1 - cexp (-(δ * I)) * (cexp (-(σ * I)) * w)) /
    (cexp (-(σ * I)) * w - cexp (-(δ * I)))

/-- The point with coordinate `i / z`: a chart of the disc about the end of the push. -/
def endPoint (z : ℂ) : ℂ :=
  cexp (σ * I) * ((cexp (-(δ * I)) + z) / (1 + cexp (-(δ * I)) * z))

/-- The field is tangent to the circle. -/
theorem re_conj_mul_field (w : ℂ) :
    (conj w * field σ δ w).re = (normSq w - 1) * (cexp (-(σ * I)) * w).im := by
  simp [field, sq, normSq_apply, exp_re, exp_im, mul_re, mul_im]
  ring

theorem exp_neg_mul_exp (r : ℝ) : cexp (-(r * I)) * cexp (r * I) = 1 := by
  rw [← Complex.exp_add]; simp

theorem cos_eq (r : ℝ) : (2 : ℂ) * Real.cos r = cexp (r * I) + cexp (-(r * I)) := by
  rw [Complex.ofReal_cos, Complex.two_cos]
  simp

/-- The field factors through its zeros. -/
theorem field_eq (w : ℂ) :
    field σ δ w = -I * cexp (-(σ * I)) * (w - cexp (σ * I) * cexp (δ * I)) *
      (w - cexp (σ * I) * cexp (-(δ * I))) := by
  rw [field, show 2 * I * (Real.cos δ : ℂ) * w = I * (2 * Real.cos δ) * w by ring, cos_eq]
  linear_combination (I * cexp (σ * I) * cexp (-(δ * I)) * cexp (δ * I) -
    I * (cexp (-(δ * I)) + cexp (δ * I)) * w) * exp_neg_mul_exp σ +
    I * cexp (σ * I) * exp_neg_mul_exp δ

variable {σ δ}

theorem den_re (u : ℂ) : (u + I * cexp (-(δ * I))).re = u.re + Real.sin δ := by
  simp [exp_re, exp_im, mul_re]

theorem den_ne_zero (hδ : 0 < Real.sin δ) {u : ℂ} (hu : 0 ≤ u.re) :
    u + I * cexp (-(δ * I)) ≠ 0 := fun h => by
  have := den_re (δ := δ) u
  rw [h, Complex.zero_re] at this
  linarith

theorem point_zero : point σ δ 0 = cexp ((σ + δ : ℝ) * I) := by
  rw [point, zero_mul, zero_add, zero_add, div_mul_eq_div_div, div_self I_ne_zero, one_div,
    ← Complex.exp_neg, ← Complex.exp_add]
  push_cast
  ring_nf

theorem endPoint_zero : endPoint σ δ 0 = cexp ((σ - δ : ℝ) * I) := by
  rw [endPoint, add_zero, mul_zero, add_zero, div_one, ← Complex.exp_add]
  push_cast
  ring_nf

theorem point_eq_endPoint {z : ℂ} (hz : z ≠ 0) : point σ δ (I / z) = endPoint σ δ z := by
  rw [point, endPoint]
  congr 1
  rw [show I / z * cexp (-(δ * I)) + I = I / z * (cexp (-(δ * I)) + z) by field_simp,
    show I / z + I * cexp (-(δ * I)) = I / z * (1 + cexp (-(δ * I)) * z) by field_simp,
    mul_div_mul_left _ _ (div_ne_zero I_ne_zero hz)]

/-- The coordinate is positive just inside the disc. -/
theorem norm_point_lt_one_iff (hδ : 0 < Real.sin δ) {u : ℂ}
    (hne : u + I * cexp (-(δ * I)) ≠ 0) :
    (‖point σ δ u‖ < 1 ↔ 0 < u.re) ∧ (‖point σ δ u‖ = 1 ↔ u.re = 0) := by
  set N := u * cexp (-(δ * I)) + I
  set W := u + I * cexp (-(δ * I))
  have hid : normSq W - normSq N = 4 * Real.sin δ * u.re := by
    simp only [N, W, normSq_apply, add_re, add_im, mul_re, mul_im, exp_re, exp_im, I_re, I_im,
      neg_re, neg_im, ofReal_re, ofReal_im]
    norm_num
    linear_combination (u.re ^ 2 + u.im ^ 2 - 1) *
      (-(Real.sin_sq_add_cos_sq δ))
  have hW : 0 < normSq W := normSq_pos.2 hne
  have hn : ‖point σ δ u‖ ^ 2 = normSq N / normSq W := by
    rw [point, norm_mul, norm_exp_ofReal_mul_I, one_mul, ← normSq_eq_norm_sq, normSq_div]
  constructor
  · rw [← pow_lt_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, hn, div_lt_one hW]
    constructor <;> intro h <;> nlinarith
  · rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, hn, div_eq_one_iff_eq hW.ne']
    constructor <;> intro h <;> nlinarith

/-- The push multiplies the coordinate. -/
theorem hasDerivAt_point_exp (hδ : 0 < Real.sin δ) {u : ℂ} (hu : 0 ≤ u.re) (t : ℝ) :
    HasDerivAt (fun s : ℝ => point σ δ (Real.exp (2 * Real.sin δ * s) * u))
      (field σ δ (point σ δ (Real.exp (2 * Real.sin δ * t) * u))) t := by
  set k := 2 * Real.sin δ
  set v : ℝ → ℂ := fun s => (Real.exp (k * s) : ℂ) * u
  have hv : HasDerivAt v ((k : ℂ) * v t) t := by
    refine ((((hasDerivAt_id t).const_mul k).exp.ofReal_comp).mul_const u).congr_deriv ?_
    simp [v]; ring
  have hvre : 0 ≤ (v t).re := by
    simp only [v, re_ofReal_mul]; exact mul_nonneg (Real.exp_pos _).le hu
  set D := cexp (-(δ * I))
  set E := cexp (σ * I)
  have hW : v t + I * D ≠ 0 := den_ne_zero hδ hvre
  have hd := (((hv.mul_const D).add_const I).div (hv.add_const (I * D)) hW).const_mul E
  refine hd.congr_deriv ?_
  rw [field_eq]
  simp only [point]
  have hD : D ≠ 0 := exp_ne_zero _
  have hE : E ≠ 0 := exp_ne_zero _
  have hD' : cexp (δ * I) = D⁻¹ := by rw [← Complex.exp_neg]; simp
  have hE' : cexp (-(σ * I)) = E⁻¹ := by rw [← Complex.exp_neg]
  have hk : (k : ℂ) = -I * (D⁻¹ - D) := by
    simp only [k, D, ← Complex.exp_neg, neg_neg]
    rw [exp_mul_I, show -((δ : ℂ) * I) = (-δ : ℂ) * I by ring, exp_mul_I]
    push_cast [Complex.cos_neg, Complex.sin_neg]
    linear_combination (2 * Complex.sin δ) * I_mul_I
  show _ = -I * cexp (-(σ * I)) * (E * ((v t * D + I) / (v t + I * D)) - E * cexp (δ * I)) *
    (E * ((v t * D + I) / (v t + I * D)) - E * D)
  rw [hk, hD', hE']
  field_simp
  ring_nf

/-- A point off the end of the push is the point of its coordinate. -/
theorem point_coord (hδ : Real.sin δ ≠ 0) {w : ℂ} (hw : w ≠ cexp ((σ - δ : ℝ) * I)) :
    coord σ δ w + I * cexp (-(δ * I)) ≠ 0 ∧ point σ δ (coord σ δ w) = w := by
  set D := cexp (-(δ * I))
  set v := cexp (-(σ * I)) * w with hv
  have hwv : cexp (σ * I) * v = w := by
    rw [hv, ← mul_assoc, mul_comm (cexp (σ * I)), exp_neg_mul_exp, one_mul]
  have hvD : v - D ≠ 0 := fun h => hw <| by
    rw [← hwv, sub_eq_zero.1 h, ← Complex.exp_add]
    push_cast
    ring_nf
  have hD1 : (1 : ℂ) - D ^ 2 ≠ 0 := fun h => hδ <| by
    have h2 : cexp (δ * I) = D := by
      linear_combination cexp (δ * I) * h + D * exp_neg_mul_exp δ
    have := congrArg Complex.im h2
    simp [D, exp_im] at this
    linarith
  have hden : I * (1 - D * v) / (v - D) + I * D = I * (1 - D ^ 2) / (v - D) := by
    field_simp
    ring
  have hnum : I * (1 - D * v) / (v - D) * D + I = I * v * (1 - D ^ 2) / (v - D) := by
    field_simp
    ring
  refine ⟨?_, ?_⟩
  · show I * (1 - D * v) / (v - D) + I * D ≠ 0
    rw [hden]
    exact div_ne_zero (mul_ne_zero I_ne_zero hD1) hvD
  · show cexp (σ * I) * ((I * (1 - D * v) / (v - D) * D + I) /
      (I * (1 - D * v) / (v - D) + I * D)) = w
    rw [hden, hnum, div_div_div_cancel_right₀ hvD,
      show I * v * (1 - D ^ 2) = v * (I * (1 - D ^ 2)) by ring,
      mul_div_assoc, div_self (mul_ne_zero I_ne_zero hD1), mul_one, hwv]

theorem one_sub_sq_ne_zero (hδ : Real.sin δ ≠ 0) : (1 : ℂ) - cexp (-(δ * I)) ^ 2 ≠ 0 :=
    fun h => hδ <| by
  have h2 : cexp (δ * I) = cexp (-(δ * I)) := by
    linear_combination cexp (δ * I) * h + cexp (-(δ * I)) * exp_neg_mul_exp δ
  have := congrArg Complex.im h2
  simp [exp_im] at this
  linarith

/-- A point does not have two coordinates. -/
theorem coord_point (hδ : Real.sin δ ≠ 0) {u : ℂ} (hu : u + I * cexp (-(δ * I)) ≠ 0) :
    coord σ δ (point σ δ u) = u ∧ point σ δ u ≠ cexp ((σ - δ : ℝ) * I) := by
  set D := cexp (-(δ * I))
  have hd := one_sub_sq_ne_zero hδ
  have hv : cexp (-(σ * I)) * point σ δ u = (u * D + I) / (u + I * D) := by
    rw [point, ← mul_assoc, exp_neg_mul_exp, one_mul]
  have hsub : (u * D + I) / (u + I * D) - D = I * (1 - D ^ 2) / (u + I * D) := by
    rw [eq_div_iff hu, sub_mul, div_mul_cancel₀ _ hu]
    ring
  have hsub0 : (u * D + I) / (u + I * D) - D ≠ 0 := by
    rw [hsub]; exact div_ne_zero (mul_ne_zero I_ne_zero hd) hu
  refine ⟨?_, fun h => hsub0 ?_⟩
  · rw [coord, hv, hsub]
    have hnum : 1 - D * ((u * D + I) / (u + I * D)) = u * (1 - D ^ 2) / (u + I * D) := by
      rw [eq_div_iff hu, sub_mul, mul_assoc, div_mul_cancel₀ _ hu]
      ring
    rw [hnum, mul_div_assoc', div_div_div_cancel_right₀ hu]
    field_simp [show (1 : ℂ) - D ^ 2 ≠ 0 from hd]
  · rw [← hv, h, sub_eq_zero, ← Complex.exp_add]
    push_cast
    congr 1
    ring

theorem hasDerivAt_endPoint_zero :
    HasDerivAt (fun x : ℝ => endPoint σ δ x)
      (cexp (σ * I) * (1 - cexp (-(δ * I)) ^ 2)) 0 := by
  set D := cexp (-(δ * I))
  have h1 : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 0 := Complex.ofRealCLM.hasDerivAt
  refine (((h1.const_add D).div ((h1.const_mul D).const_add 1) (by simp)).const_mul
    (cexp (σ * I))).congr_deriv ?_
  simp [sq]

end Canon.DiscPush

end
