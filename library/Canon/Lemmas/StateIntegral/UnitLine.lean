import Canon.Lemmas.StateIntegral.PhiMeromorphic

/-!
# The quantum dilogarithm at `b = 1` on the lines `Im z = ± 1/2`

The functional equation and the symmetry under conjugation determine the modulus of `Φ_1` on the
two lines at height `± 1/2`.
-/

open Complex MeasureTheory ComplexConjugate

noncomputable section

namespace StateIntegral

/-- Complex conjugation inverts the quantum dilogarithm in its strip. -/
theorem faddeevPhi_conj_strip {b : ℝ} (hb : 0 < b) {z : ℂ} (hz : |z.im| < (b + b⁻¹) / 2) :
    faddeevPhi b (conj z) = (conj (faddeevPhi b z))⁻¹ := by
  rw [faddeevPhi_eq hb (show |(conj z).im| < _ by simpa using hz), faddeevPhi_eq hb hz, ← exp_conj,
    ← exp_neg]
  congr 1
  simp only [phiKernel]
  rw [← integral_conj, ← integral_neg]
  refine Eq.trans ?_ (integral_neg_eq_self _ volume)
  refine integral_congr_ae (.of_forall fun t => ?_)
  simp only [map_div₀, map_mul, ← exp_conj, ← sinh_conj, map_add, conj_I, conj_ofReal,
    map_neg, map_ofNat, ofReal_neg, ← neg_div]
  set c : ℝ := Real.pi * min b b⁻¹ / 2
  rw [show (-(t : ℂ)) + c * -I = -((t : ℂ) + c * I) by ring]
  simp only [mul_neg, neg_mul, neg_div, sinh_neg, div_neg, neg_neg]

/-- `|Φ_1(t + i/2)| ^ 2 (1 + exp (2πt)) = 1`. -/
theorem sq_norm_faddeevPhi_one_half (t : ℝ) :
    ‖faddeevPhi 1 ((t : ℂ) + ((1 / 2 : ℝ) : ℂ) * I)‖ ^ 2 *
      (1 + Real.exp (2 * Real.pi * t)) = 1 := by
  have h1 : 1 + exp (2 * Real.pi * (t : ℂ)) = ((1 + Real.exp (2 * Real.pi * t) : ℝ) : ℂ) := by
    push_cast; rfl
  have hpos : (0 : ℝ) < 1 + Real.exp (2 * Real.pi * t) := by positivity
  have hβ : ((phiStep 1 : ℝ) : ℂ) = 1 := by norm_num [phiStep]
  have hf := faddeevPhi_sub_half one_pos (z := (t : ℂ))
    (by rw [hβ, mul_one, h1]; exact ofReal_ne_zero.2 hpos.ne')
  rw [hβ, mul_one, h1, show (t : ℂ) - 1 / 2 * I = (starRingEnd ℂ) ((t : ℂ) + 1 / 2 * I) by
    simp [map_ofNat, sub_eq_add_neg], faddeevPhi_conj_strip one_pos (by norm_num)] at hf
  have e := congrArg (fun z : ℂ => ‖z‖) hf
  simp only [norm_inv, norm_conj, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hpos] at e
  have hn : faddeevPhi 1 ((t : ℂ) + 1 / 2 * I) ≠ 0 :=
    faddeevPhi_ne_zero one_pos (by norm_num)
  have hn' := norm_ne_zero_iff.2 hn
  push_cast
  generalize ‖faddeevPhi 1 ((t : ℂ) + 1 / 2 * I)‖ = p at e hn' ⊢
  field_simp at e
  linear_combination -e

/-- `|Φ_1(t - i/2)| ^ 2 = 1 + exp (2πt)`. -/
theorem sq_norm_faddeevPhi_one_neg_half (t : ℝ) :
    ‖faddeevPhi 1 ((t : ℂ) + ((-(1 / 2) : ℝ) : ℂ) * I)‖ ^ 2 = 1 + Real.exp (2 * Real.pi * t) := by
  have h := sq_norm_faddeevPhi_one_half t
  have hc : (t : ℂ) + ((-(1 / 2) : ℝ) : ℂ) * I =
      (starRingEnd ℂ) ((t : ℂ) + ((1 / 2 : ℝ) : ℂ) * I) := by
    apply Complex.ext <;> simp
  rw [hc, faddeevPhi_conj_strip one_pos (by norm_num), norm_inv, norm_conj, inv_pow,
    eq_inv_of_mul_eq_one_left h, inv_inv]

/-- The ratio `|Φ_1(x) / Φ_1(-x)|` at `x = t + i/2` is at most `1`, and at `x = t - i/2` at least
`1`. -/
theorem norm_ratio_faddeevPhi_one (t : ℝ) :
    ‖faddeevPhi 1 ((t : ℂ) + ((1 / 2 : ℝ) : ℂ) * I) /
        faddeevPhi 1 (-((t : ℂ) + ((1 / 2 : ℝ) : ℂ) * I))‖ ≤ 1 ∧
      1 ≤ ‖faddeevPhi 1 ((t : ℂ) + ((-(1 / 2) : ℝ) : ℂ) * I) /
        faddeevPhi 1 (-((t : ℂ) + ((-(1 / 2) : ℝ) : ℂ) * I))‖ := by
  have a := sq_norm_faddeevPhi_one_half t
  have b := sq_norm_faddeevPhi_one_neg_half t
  have c := sq_norm_faddeevPhi_one_half (-t)
  have d := sq_norm_faddeevPhi_one_neg_half (-t)
  have e₁ : -((t : ℂ) + ((1 / 2 : ℝ) : ℂ) * I) = ((-t : ℝ) : ℂ) + ((-(1 / 2) : ℝ) : ℂ) * I := by
    push_cast; ring
  have e₂ : -((t : ℂ) + ((-(1 / 2) : ℝ) : ℂ) * I) = ((-t : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * I := by
    push_cast; ring
  have h1 := Real.exp_pos (2 * Real.pi * t)
  have h2 := Real.exp_pos (2 * Real.pi * -t)
  rw [e₁, e₂, norm_div, norm_div]
  set p := ‖faddeevPhi 1 ((t : ℂ) + ((1 / 2 : ℝ) : ℂ) * I)‖
  set q := ‖faddeevPhi 1 ((t : ℂ) + ((-(1 / 2) : ℝ) : ℂ) * I)‖
  set r := ‖faddeevPhi 1 (((-t : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * I)‖
  set u := ‖faddeevPhi 1 (((-t : ℝ) : ℂ) + ((-(1 / 2) : ℝ) : ℂ) * I)‖
  have hp : 0 ≤ p := norm_nonneg _
  have hq : 0 ≤ q := norm_nonneg _
  have hr : 0 ≤ r := norm_nonneg _
  have hu : 0 ≤ u := norm_nonneg _
  have p1 : p ≤ 1 := by nlinarith
  have u1 : 1 ≤ u := by nlinarith
  have q1 : 1 ≤ q := by nlinarith
  have r1 : r ≤ 1 := by nlinarith
  have r0 : 0 < r := hr.lt_of_ne fun h => by rw [← h] at c; norm_num at c
  exact ⟨(div_le_one (by linarith)).2 (p1.trans u1), (one_le_div r0).2 (r1.trans q1)⟩

/-- A function whose norm is at least `1` on a half line is not integrable. -/
theorem not_integrable_of_one_le_norm {f : ℝ → ℂ} (h : ∀ t : ℝ, 0 ≤ t → 1 / 2 ≤ ‖f t‖) :
    ¬ MeasureTheory.Integrable f := fun hi => by
  have hc : MeasureTheory.IntegrableOn (fun _ : ℝ => (1 / 2 : ℝ)) (Set.Ici 0) :=
    hi.norm.integrableOn.mono' MeasureTheory.aestronglyMeasurable_const
      ((MeasureTheory.ae_restrict_iff' measurableSet_Ici).2 (.of_forall fun t ht => by
        rw [Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; exact h t ht))
  simp [MeasureTheory.integrableOn_const_iff] at hc

end StateIntegral
