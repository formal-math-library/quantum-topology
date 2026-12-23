/-
Bounds for the fields of guides in the neck.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.JetLE
import Canon.Lemmas.SeibergWitten.HeegaardPlug.NeckField

/-!
# Bounds for the field of a guide in the neck

If the angle by which the lines turn and its derivatives are small, then the field of a guide is
near the lines, and its derivatives are small.

## Main results

* `SeibergWitten.HeegaardPlug.stripNorm_neckField_sub_le`: the field is near the lines.
* `SeibergWitten.HeegaardPlug.stripNorm_fderiv_neckField_le`: its derivatives are small.
-/

open Complex Filter MeasureTheory Set Topology
open scoped ComplexConjugate ContDiff Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {w μ D b K : ℝ} {S : ℝ → ℝ} {β X Y : ℝ × ℝ → ℝ} {s t : ℝ} {z : ℂ}

/-- The cosine of a small angle. -/
theorem abs_one_sub_cos_le {x : ℝ} (h : |x| ≤ b) : |1 - Real.cos x| ≤ b ^ 2 := by
  rw [abs_of_nonneg (sub_nonneg.2 (Real.cos_le_one x))]
  have h1 := Real.one_sub_sq_div_two_le_cos (x := x)
  have h2 : x ^ 2 ≤ b ^ 2 := sq_le_sq' (abs_le.1 h).1 (abs_le.1 h).2
  nlinarith [sq_nonneg x]

/-- Where the angle is small, the field is near the lines. -/
theorem stripNorm_neckField_sub_le (hμ : 0 < μ) (hS0 : 0 < S ((D - t) / μ))
    (hβ : JetLE b β (s, (D - t) / μ)) (hb : b ≤ 1)
    (hY : |Y (s, (D - t) / μ)| ≤ (μ * S ((D - t) / μ)) ^ 2)
    (hz : |z.im| ≤ (μ * S ((D - t) / μ)) ^ 2) :
    stripNorm ((μ * S ((D - t) / μ)) ^ 2) (neckField w μ D S β X Y (s, z, t) - (0, 1)) ≤
      2 * b + 2 * b ^ 2 * S ((D - t) / μ) := by
  set r := (D - t) / μ with hr
  set y : ℝ × ℝ := (s, r) with hy
  have hm : 0 < μ * S r := mul_pos hμ hS0
  have h1 : |Real.sin (β y)| ≤ b := Real.abs_sin_le_abs.trans hβ.abs_le
  have h2 : |fderiv ℝ β y (0, 1)| ≤ b * 1 := hβ.abs_fderiv_le (by simp [Prod.norm_def])
  have h3 : |Y y * Real.cos (2 * π * (z.re - X y) / w) - z.im| ≤ 2 * (μ * S r) ^ 2 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, two_mul (_ ^ 2)]
    exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans hY) hz
  simp only [stripNorm, neckField, Real.sqrt_sq hm.le, Prod.fst_sub, Prod.snd_sub,
    sub_zero]
  have h4 : μ * S r * |-Real.sin (β y) / (μ * S r)| ≤ b := by
    rw [abs_div, abs_neg, abs_of_pos hm, mul_div_cancel₀ _ hm.ne']
    exact h1
  have h5 : |Real.sin (β y) * fderiv ℝ β y (0, 1) / μ *
      (Y y * Real.cos (2 * π * (z.re - X y) / w) - z.im)| / (μ * S r) ≤ 2 * b ^ 2 * S r := by
    rw [div_le_iff₀ hm, abs_mul, abs_div, abs_mul, abs_of_pos hμ]
    calc |Real.sin (β y)| * |fderiv ℝ β y (0, 1)| / μ *
          |Y y * Real.cos (2 * π * (z.re - X y) / w) - z.im| ≤
          b * (b * 1) / μ * (2 * (μ * S r) ^ 2) := by
          have := hβ.nonneg
          gcongr
      _ = 2 * b ^ 2 * S r * (μ * S r) := by
          field_simp
  have h6 : |Real.cos (β y) - 1| ≤ b := by
    rw [abs_sub_comm]
    refine (abs_one_sub_cos_le hβ.abs_le).trans ?_
    nlinarith [hβ.nonneg]
  linarith

/-- The field is differentiable. -/
theorem differentiableAt_neckField (hμ : μ ≠ 0) (hS : ContDiff ℝ ∞ S)
    (hS0 : S ((D - t) / μ) ≠ 0) (hβ : ContDiffAt ℝ ∞ β (s, (D - t) / μ))
    (hX : ContDiffAt ℝ ∞ X (s, (D - t) / μ)) (hY : ContDiffAt ℝ ∞ Y (s, (D - t) / μ)) :
    DifferentiableAt ℝ (neckField w μ D S β X Y) (s, z, t) := by
  have h1 : DifferentiableAt ℝ (fun x : ℝ × ℂ × ℝ => (x.1, (D - x.2.2) / μ)) (s, z, t) := by
    fun_prop
  have h {F : ℝ × ℝ → ℝ} (hF : DifferentiableAt ℝ F (s, (D - t) / μ)) :
      DifferentiableAt ℝ (fun x : ℝ × ℂ × ℝ => F (x.1, (D - x.2.2) / μ)) (s, z, t) :=
    hF.comp (s, z, t) h1
  have h2 := h (hβ.differentiableAt (by simp))
  have h3 := h (hX.differentiableAt (by simp))
  have h4 := h (hY.differentiableAt (by simp))
  have h5 := h (((hβ.fderiv_right (m := 1) (by norm_cast)).differentiableAt one_ne_zero).clm_apply
    (differentiableAt_const ((0 : ℝ), (1 : ℝ))))
  have h6 := h ((hS.differentiable (by simp)).differentiableAt.comp (s, (D - t) / μ)
    differentiableAt_snd)
  have h7 : DifferentiableAt ℝ (fun x : ℝ × ℂ × ℝ => x.2.1.re) (s, z, t) :=
    reCLM.differentiableAt.comp (s, z, t) (by fun_prop)
  have h8 : DifferentiableAt ℝ (fun x : ℝ × ℂ × ℝ => x.2.1.im) (s, z, t) :=
    imCLM.differentiableAt.comp (s, z, t) (by fun_prop)
  have h9 : DifferentiableAt ℝ (fun x : ℝ × ℂ × ℝ => -Real.sin (β (x.1, (D - x.2.2) / μ)) *
      (μ * S ((D - x.2.2) / μ))⁻¹) (s, z, t) :=
    h2.sin.fun_neg.fun_mul ((h6.const_mul μ).fun_inv (mul_ne_zero hμ hS0))
  have h10 := (((h7.fun_sub h3).const_mul (2 * π)).mul_const w⁻¹).cos
  have h11 := ((h2.sin.fun_mul h5).mul_const μ⁻¹).fun_mul ((h4.fun_mul h10).fun_sub h8)
  exact (equivRealProdCLM.symm.differentiableAt.comp (s, z, t) (h9.prodMk h11)).prodMk h2.cos

/-- The derivative of the field. -/
theorem fderiv_neckField (hμ : μ ≠ 0) (hS : ContDiff ℝ ∞ S)
    (hS0 : S ((D - t) / μ) ≠ 0) (hβ : ContDiffAt ℝ ∞ β (s, (D - t) / μ))
    (hX : ContDiffAt ℝ ∞ X (s, (D - t) / μ)) (hY : ContDiffAt ℝ ∞ Y (s, (D - t) / μ))
    (x : ℝ) (u : ℂ × ℝ) :
    let y : ℝ × ℝ := (s, (D - t) / μ)
    let v : ℝ × ℝ := (x, -u.2 / μ)
    let φ := 2 * π * (z.re - X y) / w
    fderiv ℝ (neckField w μ D S β X Y) (s, z, t) (x, u) =
      (⟨(-(Real.cos (β y) * fderiv ℝ β y v) * (μ * S y.2) +
          Real.sin (β y) * (μ * (deriv S y.2 * v.2))) / (μ * S y.2) ^ 2,
        (Real.cos (β y) * fderiv ℝ β y v * fderiv ℝ β y (0, 1) +
          Real.sin (β y) * fderiv ℝ (fderiv ℝ β) y v (0, 1)) / μ * (Y y * Real.cos φ - z.im) +
        Real.sin (β y) * fderiv ℝ β y (0, 1) / μ * (fderiv ℝ Y y v * Real.cos φ -
          Y y * (Real.sin φ * (2 * π * (u.1.re - fderiv ℝ X y v) / w)) - u.1.im)⟩,
        -(Real.sin (β y) * fderiv ℝ β y v)) := by
  intro y v φ
  have h0 := (differentiableAt_neckField (w := w) (z := z) hμ hS hS0 hβ hX hY).hasFDerivAt
  have h1 : HasDerivAt (fun ε : ℝ => (s, z, t) + ε • (x, u)) (x, u) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (x, u)).const_add (s, z, t)
  have h2 := h0.comp_hasDerivAt_of_eq 0 h1 (by simp)
  have h3 : HasDerivAt (fun ε : ℝ => (s + ε * x, (D - (t + ε * u.2)) / μ)) v 0 := by
    simpa [v] using (((hasDerivAt_id (0 : ℝ)).mul_const x).const_add s).prodMk
      (((((hasDerivAt_id (0 : ℝ)).mul_const u.2).const_add t).const_sub D).div_const μ)
  have h {F : ℝ × ℝ → ℝ} (hF : DifferentiableAt ℝ F y) :
      HasDerivAt (fun ε : ℝ => F (s + ε * x, (D - (t + ε * u.2)) / μ)) (fderiv ℝ F y v) 0 :=
    hF.hasFDerivAt.comp_hasDerivAt_of_eq 0 h3 (by simp [y])
  have h4 := h (hβ.differentiableAt (by simp))
  have h5 := h (hX.differentiableAt (by simp))
  have h6 := h (hY.differentiableAt (by simp))
  have h7 := (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp_hasDerivAt 0
    (((hβ.fderiv_right (m := 1) (by norm_cast)).differentiableAt
      one_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq 0 h3 (by simp))
  have h8 := (hS.differentiable (by simp) y.2).hasDerivAt.comp_of_eq 0
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 h3) (by simp [y])
  have h9 (a b : ℝ) : HasDerivAt (fun ε : ℝ => a + ε * b) b 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const b).const_add a
  have h11 := h4.sin.neg.div (h8.const_mul μ) (by simpa using ⟨hμ, hS0⟩)
  have h12 := ((h4.sin.mul h7).div_const μ).mul ((h6.mul
    ((((h9 z.re u.1.re).sub h5).const_mul (2 * π)).div_const w).cos).sub (h9 z.im u.1.im))
  have h13 := (equivRealProdCLM.symm.hasFDerivAt.comp_hasDerivAt 0 (h11.prodMk h12)).prodMk h4.cos
  refine h2.unique ((h13.congr_of_eventuallyEq (Eventually.of_forall fun ε => ?_)).congr_deriv ?_)
  · have h14 : (s, z, t) + ε • (x, u) = (s + ε * x, ⟨z.re + ε * u.1.re, z.im + ε * u.1.im⟩,
        t + ε * u.2) := by
      refine Prod.ext rfl (Prod.ext (Complex.ext ?_ ?_) rfl)
      · simp
      · simp
    rw [Function.comp_apply, h14]
    rfl
  · have h14 (a b : ℝ) : (equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ) (a, b) = ⟨a, b⟩ := rfl
    rw [h14]
    refine Prod.ext (Complex.ext ?_ ?_) ?_
    · simp [y]
    · simp [φ, y]
      exact Or.inl (by ring)
    · simp [y]

/-- Where the angle is small, the field changes slowly. -/
theorem stripNorm_fderiv_neckField_le (hw : w ≠ 0) (hμ : 0 < μ) (hS : ContDiff ℝ ∞ S)
    (hS0 : 0 < S ((D - t) / μ)) (hK : 0 ≤ K)
    (hS' : |deriv S ((D - t) / μ)| ≤ K * S ((D - t) / μ)) (hβ : JetLE b β (s, (D - t) / μ))
    (hb : b ≤ 1) (hX : JetLE K X (s, (D - t) / μ))
    (hY : JetLE ((μ * S ((D - t) / μ)) ^ 2) Y (s, (D - t) / μ))
    (hz : |z.im| ≤ (μ * S ((D - t) / μ)) ^ 2) (x : ℝ) (u : ℂ × ℝ) :
    stripNorm ((μ * S ((D - t) / μ)) ^ 2) (fderiv ℝ (neckField w μ D S β X Y) (s, z, t) (x, u)) ≤
      (5 + K) * (1 + 2 * π / |w|) * (b + b ^ 2 * S ((D - t) / μ)) *
        (|x| + stripNorm ((μ * S ((D - t) / μ)) ^ 2) u / μ) := by
  rw [fderiv_neckField hμ.ne' hS hS0.ne' hβ.contDiffAt hX.contDiffAt hY.contDiffAt]
  set r := (D - t) / μ with hr
  set y : ℝ × ℝ := (s, r) with hy
  set v : ℝ × ℝ := (x, -u.2 / μ) with hv
  set φ := 2 * π * (z.re - X y) / w
  set m := μ * S r with hm'
  have hm : 0 < m := mul_pos hμ hS0
  have hb0 := hβ.nonneg
  set N := |x| + |u.2| / μ with hN
  have hN0 : 0 ≤ N := by positivity
  have hvN : ‖v‖ ≤ N := by
    rw [hv, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos hμ]
    exact max_le (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left (by positivity))
  have h1 : |Real.sin (β y)| ≤ b := Real.abs_sin_le_abs.trans hβ.abs_le
  have h2 : |fderiv ℝ β y (0, 1)| ≤ b := by
    simpa using hβ.abs_fderiv_le (v := (0, 1)) (n := 1) (by simp [Prod.norm_def])
  have h3 := hβ.abs_fderiv_le hvN
  have h4 : |fderiv ℝ (fderiv ℝ β) y v (0, 1)| ≤ b * N :=
    hβ.abs_fderiv_fderiv_le hvN (by simp [Prod.norm_def])
  have h5 := hX.abs_fderiv_le hvN
  have h6 := hY.abs_fderiv_le hvN
  have h7 : |v.2| ≤ N := (norm_snd_le v).trans hvN
  have h8 : 0 < |w| := abs_pos.2 hw
  clear_value m N φ
  have h9 : |Real.cos (β y)| ≤ 1 := Real.abs_cos_le_one _
  simp only [stripNorm, Real.sqrt_sq hm.le]
  have e1 : m * |(-(Real.cos (β y) * fderiv ℝ β y v) * m + Real.sin (β y) *
      (μ * (deriv S r * v.2))) / m ^ 2| ≤ b * (1 + K) * N := by
    have e2 : |-(Real.cos (β y) * fderiv ℝ β y v) * m + Real.sin (β y) * (μ * (deriv S r * v.2))| ≤
        1 * (b * N) * m + b * (μ * (K * S r * N)) := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_neg, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos hm, abs_of_pos hμ]
      gcongr
    rw [abs_div, abs_of_pos (pow_pos hm 2)]
    calc _ ≤ m * ((1 * (b * N) * m + b * (μ * (K * S r * N))) / m ^ 2) := by gcongr
      _ = b * (1 + K) * N := by
        rw [hm']
        field_simp
  have e2 : |(Real.cos (β y) * fderiv ℝ β y v * fderiv ℝ β y (0, 1) +
      Real.sin (β y) * fderiv ℝ (fderiv ℝ β) y v (0, 1)) / μ * (Y y * Real.cos φ - z.im)| / m ≤
        4 * b ^ 2 * S r * N := by
    have e3 : |Y y * Real.cos φ - z.im| ≤ 2 * m ^ 2 := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, two_mul (_ ^ 2)]
      exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans hY.2)
        hz
    have e4 : |Real.cos (β y) * fderiv ℝ β y v * fderiv ℝ β y (0, 1) +
        Real.sin (β y) * fderiv ℝ (fderiv ℝ β) y v (0, 1)| ≤ 1 * (b * N) * b + b * (b * N) := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_mul]
      gcongr
    rw [abs_mul, abs_div, abs_of_pos hμ]
    calc _ ≤ (1 * (b * N) * b + b * (b * N)) / μ * (2 * m ^ 2) / m := by gcongr
      _ = 4 * b ^ 2 * S r * N := by
        rw [hm']
        field_simp
        ring
  have e3 : |Real.sin (β y) * fderiv ℝ β y (0, 1) / μ * (fderiv ℝ Y y v * Real.cos φ -
      Y y * (Real.sin φ * (2 * π * (u.1.re - fderiv ℝ X y v) / w)) - u.1.im)| / m ≤
        b ^ 2 * S r * N + b ^ 2 * S r * (2 * π / |w|) * K * N +
          b ^ 2 * (2 * π / |w|) * (m * |u.1.re| / μ) + b ^ 2 * (|u.1.im| / m / μ) := by
    have e4 : |fderiv ℝ Y y v * Real.cos φ -
        Y y * (Real.sin φ * (2 * π * (u.1.re - fderiv ℝ X y v) / w)) - u.1.im| ≤
        m ^ 2 * N * 1 + m ^ 2 * (1 * (2 * π * (|u.1.re| + K * N) / |w|)) + |u.1.im| := by
      have e5 : |u.1.re - fderiv ℝ X y v| ≤ |u.1.re| + K * N :=
        (abs_sub _ _).trans (add_le_add_right h5 _)
      refine (abs_sub _ _).trans (add_le_add_left ((abs_sub _ _).trans ?_) _)
      rw [abs_mul, abs_mul, abs_mul, abs_div, abs_mul, abs_of_pos Real.two_pi_pos]
      gcongr
      · exact Real.abs_cos_le_one _
      · exact hY.2
      · exact Real.abs_sin_le_one _
    rw [abs_mul, abs_div, abs_mul, abs_of_pos hμ]
    calc _ ≤ b * b / μ * (m ^ 2 * N * 1 + m ^ 2 * (1 * (2 * π * (|u.1.re| + K * N) / |w|)) +
          |u.1.im|) / m := by gcongr
      _ = _ := by
        rw [hm']
        field_simp
        ring
  have e4 : |-(Real.sin (β y) * fderiv ℝ β y v)| ≤ b * N := by
    rw [abs_neg, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)).trans h3
  have e5 (a b : ℝ) : |a + b| / m ≤ |a| / m + |b| / m := by
    rw [← add_div]
    gcongr
    exact abs_add_le _ _
  have e6 : |x| + (m * |u.1.re| + |u.1.im| / m + |u.2|) / μ =
      N + m * |u.1.re| / μ + |u.1.im| / m / μ := by
    rw [hN]
    ring
  refine (add_le_add (add_le_add e1 ((e5 _ _).trans (add_le_add e2 e3))) e4).trans ?_
  rw [e6]
  have hP : 0 ≤ m * |u.1.re| / μ := by positivity
  have hQ : 0 ≤ |u.1.im| / m / μ := by positivity
  have hc : 0 ≤ 2 * π / |w| := by positivity
  have hb2 : b ^ 2 ≤ b := by nlinarith
  generalize m * |u.1.re| / μ = P at *
  generalize |u.1.im| / m / μ = Q at *
  generalize 2 * π / |w| = c at *
  have e7 : b ^ 2 * c * P ≤ b * c * P := by gcongr
  have e8 : b ^ 2 * Q ≤ b * Q := by gcongr
  have e9 : 0 ≤ b * N * (3 + 5 * c + K * c) + b ^ 2 * S r * N * (K + 5 * c) +
      b * P * (5 + K + 4 * c + K * c) + b ^ 2 * S r * P * (5 + K + 5 * c + K * c) +
      b * Q * (4 + K + 5 * c + K * c) + b ^ 2 * S r * Q * (5 + K + 5 * c + K * c) := by positivity
  linarith

end SeibergWitten.HeegaardPlug
