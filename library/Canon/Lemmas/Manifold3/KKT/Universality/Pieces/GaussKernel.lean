/-
The linking integral of a straight line and a small circle around it.
-/
import Canon.Lemmas.Manifold.SolidAngle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The linking integral of a line and a circle

For a linear map `L` from `ℝ × ℂ` to three-space of positive determinant the pull-back of the
solid angle form by the direction from the point `L (u, 0)` of the line to the point
`L (0, exp (is))` of the circle has total integral one.

## Main results

* `Manifold.GaussKernel.integral_inv_quadratic`: the integral over the circle of the inverse of a
  positive quadratic form.
* `Manifold.GaussKernel.integral_eq_one`: the linking integral.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace

noncomputable section

namespace Manifold.GaussKernel

/-- The model space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

/-- **The integral over the circle of the inverse of a positive quadratic form.** -/
theorem integral_inv_quadratic {p q w : ℝ} (hp : 0 < p) (hD : 0 < p * w - q ^ 2) :
    ∫ s in (0 : ℝ)..2 * Real.pi,
        (p * Real.cos s ^ 2 + 2 * q * Real.cos s * Real.sin s + w * Real.sin s ^ 2)⁻¹ =
      2 * Real.pi / Real.sqrt (p * w - q ^ 2) := by
  set k := Real.sqrt (p * w - q ^ 2) with hk
  have hk0 : 0 < k := Real.sqrt_pos.2 hD
  have hk2 : k ^ 2 = p * w - q ^ 2 := Real.sq_sqrt hD.le
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ → ℝ, Q = fun s =>
    p * Real.cos s ^ 2 + 2 * q * Real.cos s * Real.sin s + w * Real.sin s ^ 2 := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : ℝ → ℝ, N = fun s =>
    q * (Real.cos s ^ 2 - Real.sin s ^ 2) + (w - p) * Real.cos s * Real.sin s := ⟨_, rfl⟩
  rw [intervalIntegral.integral_congr (g := fun s => (Q s)⁻¹) fun s _ => by rw [hQ]]
  have hQ0 : ∀ s, 0 < Q s := by
    intro s
    have h : p * Q s = (p * Real.cos s + q * Real.sin s) ^ 2 + (p * w - q ^ 2) * Real.sin s ^ 2 := by
      simp only [hQ]; ring
    by_contra hle
    have h1 : p * Q s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hp.le (not_lt.1 hle)
    have h2 : Real.sin s = 0 := by
      have h4 : (p * w - q ^ 2) * Real.sin s ^ 2 ≤ 0 := by
        nlinarith [sq_nonneg (p * Real.cos s + q * Real.sin s)]
      have h5 : Real.sin s ^ 2 = 0 :=
        le_antisymm (by nlinarith [sq_nonneg (Real.sin s)]) (sq_nonneg _)
      exact pow_eq_zero_iff two_ne_zero |>.1 h5
    have h3 : Real.cos s ^ 2 = 1 := by
      have := Real.sin_sq_add_cos_sq s
      rw [h2] at this
      linarith
    have h6 : Q s = p := by simp [hQ, h2, h3]
    linarith [not_lt.1 hle]
  have hQd : ∀ s, HasDerivAt Q (2 * N s) s := fun s => by
    rw [hQ]
    exact
    ((((Real.hasDerivAt_cos s).pow 2).const_mul p).add
      (((Real.hasDerivAt_cos s).const_mul (2 * q)).mul (Real.hasDerivAt_sin s))).add
      (((Real.hasDerivAt_sin s).pow 2).const_mul w) |>.congr_deriv (by simp [hN]; ring)
  have hNd : ∀ s, HasDerivAt N (p + w - 2 * Q s) s := fun s => by
    rw [hN]
    exact
    ((((Real.hasDerivAt_cos s).pow 2).sub ((Real.hasDerivAt_sin s).pow 2)).const_mul q).add
      (((Real.hasDerivAt_cos s).const_mul (w - p)).mul (Real.hasDerivAt_sin s)) |>.congr_deriv (by
        have := Real.sin_sq_add_cos_sq s
        simp [hQ]
        linear_combination (p + w) * this)
  set θ : ℝ → ℝ := fun s => (s + Real.arctan (N s / (Q s + k))) / k with hθ
  have halg : ∀ x y : ℝ, x + k ≠ 0 → x ≠ 0 → y ^ 2 = -x ^ 2 + (p + w) * x - k ^ 2 →
      (1 + 1 / (1 + (y / (x + k)) ^ 2) * (((p + w - 2 * x) * (x + k) - y * (2 * y)) / (x + k) ^ 2)) /
        k = x⁻¹ := fun x y hxk hx hy => by
    have h3 := hk0.ne'
    have h4 : (x + k) ^ 2 + y ^ 2 ≠ 0 := by positivity
    field_simp
    linear_combination -(x + k) * hy
  have hθd : ∀ s, HasDerivAt θ (Q s)⁻¹ s := by
    intro s
    have hQk : Q s + k ≠ 0 := (add_pos (hQ0 s) hk0).ne'
    have hkey : N s ^ 2 = -Q s ^ 2 + (p + w) * Q s - k ^ 2 := by
      have := Real.sin_sq_add_cos_sq s
      rw [hk2]
      simp only [hN, hQ]
      linear_combination (q ^ 2 * (Real.sin s ^ 2 + Real.cos s ^ 2 + 1) + p ^ 2 * Real.cos s ^ 2 +
        w ^ 2 * Real.sin s ^ 2 + 2 * q * (p + w) * Real.cos s * Real.sin s - p * w) * this
    exact (((hasDerivAt_id s).add (((hNd s).div ((hQd s).add_const k) hQk).arctan)).div_const k
      ).congr_deriv (halg _ _ hQk (hQ0 s).ne' hkey)
  have hc : Continuous Q := by rw [hQ]; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hθd s)
    ((hc.inv₀ fun s => (hQ0 s).ne').intervalIntegrable _ _)]
  have h0 : N (2 * Real.pi) = N 0 := by simp [hN]
  have h1 : Q (2 * Real.pi) = Q 0 := by simp [hQ]
  simp only [hθ, h0, h1]
  ring

variable (L : ℝ × ℂ →L[ℝ] E₃)

/-- The columns of the matrix of the map. -/
def columns : Matrix (Fin 3) (Fin 3) ℝ :=
  !![L (1, 0) 0, L (0, 1) 0, L (0, Complex.I) 0; L (1, 0) 1, L (0, 1) 1, L (0, Complex.I) 1;
    L (1, 0) 2, L (0, 1) 2, L (0, Complex.I) 2]

/-- The map on a point in coordinates. -/
theorem apply_eq (t : ℝ) (w : ℂ) :
    L (t, w) = t • L (1, 0) + (w.re • L (0, 1) + w.im • L (0, Complex.I)) := by
  rw [← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add]
  congr 1
  refine Prod.ext (by simp) ?_
  apply Complex.ext <;> simp

/-- The difference of the point of the line and the point of the circle, and its derivatives. -/
theorem apply_eq_det (u s : ℝ) :
    solidAngleForm (L (-u, Complex.exp (s * Complex.I)))
        ![L (-1, 0), L (0, Complex.I * Complex.exp (s * Complex.I))] =
      (columns L).det / (4 * Real.pi) *
        (‖u • L (1, 0) - (Real.cos s • L (0, 1) + Real.sin s • L (0, Complex.I))‖ ^ 3)⁻¹ := by
  have hn : ‖L (-u, Complex.exp (s * Complex.I))‖ =
      ‖u • L (1, 0) - (Real.cos s • L (0, 1) + Real.sin s • L (0, Complex.I))‖ := by
    rw [apply_eq L, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, ← norm_neg]
    congr 1
    module
  rw [SolidAngle.apply_eq_det, hn]
  rw [mul_inv, div_eq_mul_inv, mul_comm (columns L).det, mul_right_comm _ (columns L).det]
  congr 1
  rw [apply_eq L (-u), apply_eq L (-1) 0, apply_eq L 0 (Complex.I * _)]
  simp only [Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    columns, Matrix.det_fin_three]
  simp
  have := Real.sin_sq_add_cos_sq s
  linear_combination ((L (1, 0)) 0 * (L (0, 1)) 1 * (L (0, Complex.I)) 2
    - (L (1, 0)) 0 * (L (0, Complex.I)) 1 * (L (0, 1)) 2
    - (L (0, 1)) 0 * (L (1, 0)) 1 * (L (0, Complex.I)) 2
    + (L (0, 1)) 0 * (L (0, Complex.I)) 1 * (L (1, 0)) 2
    + (L (0, Complex.I)) 0 * (L (1, 0)) 1 * (L (0, 1)) 2
    - (L (0, Complex.I)) 0 * (L (0, 1)) 1 * (L (1, 0)) 2) * this

variable {L}

/-- The Gram determinant is the square of the determinant. -/
theorem gram_eq (a b c : E₃) :
    (⟪a, a⟫ * ⟪b, b⟫ - ⟪a, b⟫ ^ 2) * (⟪a, a⟫ * ⟪c, c⟫ - ⟪a, c⟫ ^ 2) -
        (⟪a, a⟫ * ⟪b, c⟫ - ⟪a, b⟫ * ⟪a, c⟫) ^ 2 =
      ⟪a, a⟫ * (Matrix.det (!![a 0, b 0, c 0; a 1, b 1, c 1; a 2, b 2, c 2] :
        Matrix (Fin 3) (Fin 3) ℝ)) ^ 2 := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three,
    Matrix.det_fin_three]
  simp
  ring

/-- The integral of the inverse cube of the distance from a point to a moving point of a line. -/
theorem integral_inv_norm_cube {a b : E₃} (h : 0 < ‖a‖ ^ 2 * ‖b‖ ^ 2 - ⟪a, b⟫ ^ 2)
    (hint : Integrable fun u : ℝ => (‖u • a - b‖ ^ 3)⁻¹) :
    ∫ u : ℝ, (‖u • a - b‖ ^ 3)⁻¹ = 2 * ‖a‖ / (‖a‖ ^ 2 * ‖b‖ ^ 2 - ⟪a, b⟫ ^ 2) := by
  set δ := ‖a‖ ^ 2 * ‖b‖ ^ 2 - ⟪a, b⟫ ^ 2 with hδ
  have ha : a ≠ 0 := by rintro rfl; simp [hδ] at h
  have hn : ∀ u : ℝ, ‖u • a - b‖ ^ 2 = u ^ 2 * ‖a‖ ^ 2 - 2 * u * ⟪a, b⟫ + ‖b‖ ^ 2 := fun u => by
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_left]
    ring
  have hne : ∀ u : ℝ, u • a - b ≠ 0 := fun u h0 => by
    have h1 := hn u
    rw [h0, norm_zero] at h1
    have : ‖a‖ ^ 2 * ‖b‖ ^ 2 - ⟪a, b⟫ ^ 2 = -(u * ‖a‖ ^ 2 - ⟪a, b⟫) ^ 2 := by
      linear_combination -‖a‖ ^ 2 * h1
    nlinarith [sq_nonneg (u * ‖a‖ ^ 2 - ⟪a, b⟫)]
  set Φ : ℝ → ℝ := fun u => (u * ‖a‖ ^ 2 - ⟪a, b⟫) / ‖u • a - b‖ / δ with hΦ
  have hd : ∀ u, HasDerivAt Φ (‖u • a - b‖ ^ 3)⁻¹ u := by
    intro u
    have h1 : HasDerivAt (fun u : ℝ => u • a - b) a u := by
      simpa using ((hasDerivAt_id u).smul_const a).sub_const b
    have h0 : (0 : ℝ) < ‖u • a - b‖ := norm_pos_iff.2 (hne u)
    have h2 : HasDerivAt (fun u : ℝ => ‖u • a - b‖) (⟪u • a - b, a⟫ / ‖u • a - b‖) u := by
      have := h1.norm_sq.sqrt (pow_ne_zero 2 h0.ne')
      simp only [Real.sqrt_sq (norm_nonneg _)] at this
      refine this.congr_deriv ?_
      field_simp
    refine ((((hasDerivAt_id u).mul_const (‖a‖ ^ 2)).sub_const ⟪a, b⟫).div h2 h0.ne').div_const δ
      |>.congr_deriv ?_
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, real_inner_comm a b]
    simp only [id, one_mul]
    field_simp
    have h3 := hn u
    rw [hδ]
    linear_combination ‖a‖ ^ 2 * h3
  have hlim : ∀ {l : Filter ℝ}, Tendsto (fun u : ℝ => u⁻¹) l (𝓝 0) →
      Tendsto (fun u : ℝ => (‖a‖ ^ 2 - u⁻¹ * ⟪a, b⟫) / ‖a - u⁻¹ • b‖ / δ) l (𝓝 (‖a‖ / δ)) := by
    intro l hl
    have h1 : Tendsto (fun u : ℝ => ‖a‖ ^ 2 - u⁻¹ * ⟪a, b⟫) l (𝓝 (‖a‖ ^ 2)) := by
      simpa using (hl.mul_const ⟪a, b⟫).const_sub (‖a‖ ^ 2)
    have h2 : Tendsto (fun u : ℝ => ‖a - u⁻¹ • b‖) l (𝓝 ‖a‖) := by
      simpa using ((hl.smul_const b).const_sub a).norm
    have h3 := (h1.div h2 (norm_ne_zero_iff.2 ha)).div_const δ
    have h4 : ‖a‖ ^ 2 / ‖a‖ = ‖a‖ := by field_simp
    rwa [h4] at h3
  have htop : Tendsto Φ atTop (𝓝 (‖a‖ / δ)) := by
    refine (hlim tendsto_inv_atTop_zero).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with u hu
    have h1 : ‖u • a - b‖ = u * ‖a - u⁻¹ • b‖ := by
      rw [← abs_of_pos hu, ← Real.norm_eq_abs, ← norm_smul, smul_sub, smul_smul,
        Real.norm_eq_abs, abs_of_pos hu, mul_inv_cancel₀ hu.ne', one_smul]
    simp only [hΦ, h1]
    field_simp
  have hbot : Tendsto Φ atBot (𝓝 (-(‖a‖ / δ))) := by
    refine (hlim tendsto_inv_atBot_zero).neg.congr' ?_
    filter_upwards [eventually_lt_atBot 0] with u hu
    have h1 : ‖u • a - b‖ = -u * ‖a - u⁻¹ • b‖ := by
      rw [← abs_of_neg hu, ← Real.norm_eq_abs, ← norm_smul, smul_sub, smul_smul,
        mul_inv_cancel₀ hu.ne, one_smul]
    have hu0 := hu.ne
    simp only [hΦ, h1]
    field_simp
  rw [integral_of_hasDerivAt_of_tendsto hd hint hbot htop]
  ring

/-- A map of nonzero determinant stretches by at least a positive factor. -/
theorem exists_le_norm (hL : (columns L).det ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ v : ℝ × ℂ, c * ‖v‖ ≤ ‖L v‖ := by
  have hinj : Function.Injective L.toLinearMap := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have h1 : (columns L).mulVec ![v.1, v.2.re, v.2.im] = 0 := by
      have h2 : L v = 0 := hv
      rw [← Prod.mk.eta (p := v), apply_eq L] at h2
      funext i
      have h3 := congrArg (fun x : E₃ => x i) h2
      fin_cases i <;>
      · simp [columns, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h3 ⊢
        linarith
    have h4 := Matrix.eq_zero_of_mulVec_eq_zero hL h1
    refine Prod.ext ?_ (Complex.ext ?_ ?_)
    · simpa using congrFun h4 0
    · simpa using congrFun h4 1
    · simpa using congrFun h4 2
  obtain ⟨K, hK0, hK⟩ := L.toLinearMap.exists_antilipschitzWith (LinearMap.ker_eq_bot.2 hinj)
  refine ⟨(K : ℝ)⁻¹, by positivity, fun v => ?_⟩
  rw [inv_mul_le_iff₀ (by positivity)]
  simpa using hK.le_mul_dist v 0

/-- The integrand is dominated by a multiple of `(1 + u²)⁻¹`. -/
theorem integrable_inv_norm_cube (hL : (columns L).det ≠ 0) (s : ℝ) :
    Integrable fun u : ℝ =>
      (‖u • L (1, 0) - (Real.cos s • L (0, 1) + Real.sin s • L (0, Complex.I))‖ ^ 3)⁻¹ := by
  obtain ⟨c, hc, hcL⟩ := exists_le_norm hL
  set b := Real.cos s • L (0, 1) + Real.sin s • L (0, Complex.I)
  have hb : ∀ u : ℝ, c * max |u| 1 ≤ ‖u • L (1, 0) - b‖ := fun u => by
    have h1 := hcL (u, -Complex.exp (s * Complex.I))
    rw [Prod.norm_def, norm_neg, Complex.norm_exp_ofReal_mul_I, Real.norm_eq_abs] at h1
    refine h1.trans_eq ?_
    rw [apply_eq L, Complex.neg_re, Complex.neg_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
    congr 1
    module
  refine Integrable.mono' (integrable_inv_one_add_sq.const_mul (2 / c ^ 3))
    (by fun_prop) (Eventually.of_forall fun u => ?_)
  have hm : 0 < max |u| 1 := lt_max_of_lt_right one_pos
  have h2 : c ^ 3 * max |u| 1 ^ 3 ≤ ‖u • L (1, 0) - b‖ ^ 3 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (hb u) 3
  have h3 : (1 + u ^ 2) ≤ 2 * max |u| 1 ^ 3 := by
    have ha : |u| ≤ max |u| 1 := le_max_left _ _
    have h1' : 1 ≤ max |u| 1 := le_max_right _ _
    nlinarith [sq_abs u, pow_le_pow_left₀ (abs_nonneg u) ha 2,
      pow_le_pow_right₀ h1' (show 2 ≤ 3 by norm_num)]
  have h4 : 0 < c ^ 3 * max |u| 1 ^ 3 := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  refine (inv_anti₀ h4 h2).trans ?_
  have h5 : (max |u| 1 ^ 3)⁻¹ ≤ 2 * (1 + u ^ 2)⁻¹ := by
    rw [← div_eq_mul_inv, inv_le_iff_one_le_mul₀ (by positivity), div_mul_eq_mul_div,
      one_le_div (by positivity)]
    exact h3
  calc (c ^ 3 * max |u| 1 ^ 3)⁻¹ = (c ^ 3)⁻¹ * (max |u| 1 ^ 3)⁻¹ := by rw [mul_inv]
    _ ≤ (c ^ 3)⁻¹ * (2 * (1 + u ^ 2)⁻¹) := mul_le_mul_of_nonneg_left h5 (by positivity)
    _ = 2 / c ^ 3 * (1 + u ^ 2)⁻¹ := by ring

/-- **The linking integral of a line and a circle around it is one.** -/
theorem integral_eq_one (hL : 0 < (columns L).det) :
    ∫ s in (0 : ℝ)..2 * Real.pi, ∫ u : ℝ,
      solidAngleForm (L (-u, Complex.exp (s * Complex.I)))
        ![L (-1, 0), L (0, Complex.I * Complex.exp (s * Complex.I))] = 1 := by
  set a := L (1, 0)
  set b₁ := L (0, 1)
  set b₂ := L (0, Complex.I)
  set D := (columns L).det with hD
  set p := ⟪a, a⟫ * ⟪b₁, b₁⟫ - ⟪a, b₁⟫ ^ 2 with hp
  set q := ⟪a, a⟫ * ⟪b₁, b₂⟫ - ⟪a, b₁⟫ * ⟪a, b₂⟫ with hq
  set w := ⟪a, a⟫ * ⟪b₂, b₂⟫ - ⟪a, b₂⟫ ^ 2 with hw
  have ha : a ≠ 0 := fun h => by
    have h' : L (1, 0) = 0 := h
    simp [hD, columns, h', Matrix.det_fin_three] at hL
  have ha2 : 0 < ⟪a, a⟫ := real_inner_self_pos.2 ha
  have hgram : p * w - q ^ 2 = ⟪a, a⟫ * D ^ 2 := gram_eq a b₁ b₂
  have hpw : 0 < p * w - q ^ 2 := by rw [hgram]; positivity
  have hp0 : 0 < p := by
    rcases lt_or_eq_of_le (show 0 ≤ p by
      rw [hp]; nlinarith [real_inner_mul_inner_self_le a b₁]) with h | h
    · exact h
    · rw [← h] at hpw
      nlinarith [sq_nonneg q]
  have hQ : ∀ s, ‖a‖ ^ 2 * ‖Real.cos s • b₁ + Real.sin s • b₂‖ ^ 2 -
      ⟪a, Real.cos s • b₁ + Real.sin s • b₂⟫ ^ 2 =
      p * Real.cos s ^ 2 + 2 * q * Real.cos s * Real.sin s + w * Real.sin s ^ 2 := fun s => by
    simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_comm b₁ b₂, hp, hq, hw]
    ring
  have hQ0 : ∀ s, 0 < p * Real.cos s ^ 2 + 2 * q * Real.cos s * Real.sin s + w * Real.sin s ^ 2 :=
    fun s => by
      have h : p * (p * Real.cos s ^ 2 + 2 * q * Real.cos s * Real.sin s + w * Real.sin s ^ 2) =
          (p * Real.cos s + q * Real.sin s) ^ 2 + (p * w - q ^ 2) * Real.sin s ^ 2 := by ring
      refine pos_of_mul_pos_right (lt_of_lt_of_eq ?_ h.symm) hp0.le
      rcases eq_or_ne (Real.sin s) 0 with h0 | h0
      · have h1 : Real.cos s ≠ 0 := fun h1 => by
          have := Real.sin_sq_add_cos_sq s
          rw [h0, h1] at this
          norm_num at this
        have h2 : p * Real.cos s + q * Real.sin s ≠ 0 := by simp [h0, hp0.ne', h1]
        positivity
      · positivity
  simp only [apply_eq_det L, integral_const_mul]
  rw [intervalIntegral.integral_congr (g := fun s => D / (4 * Real.pi) * (2 * ‖a‖) *
    (p * Real.cos s ^ 2 + 2 * q * Real.cos s * Real.sin s + w * Real.sin s ^ 2)⁻¹) fun s _ => ?_]
  · rw [intervalIntegral.integral_const_mul, integral_inv_quadratic hp0 hpw, hgram,
      real_inner_self_eq_norm_sq, ← mul_pow, Real.sqrt_sq (by positivity)]
    have := norm_ne_zero_iff.2 ha
    field_simp
    ring
  · show _ * ∫ u : ℝ, _ = _
    rw [integral_inv_norm_cube (by rw [hQ]; exact hQ0 s) (integrable_inv_norm_cube hL.ne' s), hQ]
    ring

end Manifold.GaussKernel

end
