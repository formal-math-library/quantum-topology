/-
The coupling of the zero modes of a vortex by its core.
-/
import Canon.Lemmas.SeibergWitten.PlaneVortex.ZeroModes
import Canon.Lemmas.SeibergWitten.SpinorFlow.LineMode
import Canon.Lemmas.SeibergWitten.SpinorFlow.PairLine
import Canon.Lemmas.SeibergWitten.SpinorFlow.ProfileCore
import Canon.Lemmas.SeibergWitten.VortexLine.ZeroModeDecay

/-!
# The coupling of zero modes by the core

The core of a vortex couples its zero modes by a symmetric complex bilinear form. This form is not
degenerate.

## Main result

* `SeibergWitten.PlaneVortex.IsVortex.eq_zero_of_integral_bracket`
-/

open Complex MeasureTheory StableMappingClass.Moduli SeibergWitten.VortexLine
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.PlaneVortex

private theorem norm_sq_eq (z : ℂ) : (‖z‖ : ℂ) ^ 2 = z * conj z := (mul_conj' z).symm

private theorem mul_le_add_div {δ : ℝ} (hδ : 0 < δ) (p q : ℝ) :
    p * q ≤ p ^ 2 / (2 * δ) + δ * q ^ 2 / 2 := by
  have h : 0 ≤ (p - δ * q) ^ 2 / (2 * δ) := by positivity
  have e : (p - δ * q) ^ 2 / (2 * δ) = p ^ 2 / (2 * δ) - p * q + δ * q ^ 2 / 2 := by
    field_simp
    ring
  linarith

/-- The equations at a point and the squares in them. -/
private theorem le_of_equations {s δ b : ℝ} {a c x₀ x₁ y₀ y₁ X Y Y' r₀ r₁ : ℂ} (hs : 0 < s)
    (hδ : 0 < δ) (hb : 0 < b) (ha : ‖a‖ ≤ 1) (hc : a = c * b) (hX : X = -(I * s * conj a * x₁))
    (hY : Y = I * s * (conj a * y₁ + b * conj x₁) - r₀)
    (hY' : Y' = -(I * s * (a * y₀ - b * conj x₀)) - r₁) :
    s * (‖x₀‖ ^ 2 + ‖x₁‖ ^ 2) ≤
      (I * (conj Y * (conj x₁ / b) + conj y₀ * conj (I * s * c * x₀))).re +
      (I * ((conj a * conj Y - b * X) * y₁ + (conj a * conj y₀ - b * x₀) * Y')).re / (2 * δ) +
      (1 / (4 * δ ^ 3) + 1 / (2 * δ)) * (‖r₀‖ ^ 2 + ‖r₁‖ ^ 2) +
      δ * (‖y₁‖ ^ 2 + ‖conj a * conj y₀ - b * x₀‖ ^ 2) +
      (s + 1) * δ * (‖x₀‖ ^ 2 + ‖x₁‖ ^ 2) / b ^ 2 := by
  subst hc
  set φ := conj (c * b) * conj y₀ - b * x₀ with hφ
  have hb' : (b : ℂ) ≠ 0 := ofReal_ne_zero.2 hb.ne'
  have h1 : I * (conj Y * (conj x₁ / b) + conj y₀ * conj (I * s * c * x₀)) =
      ((s * (‖x₀‖ ^ 2 + ‖x₁‖ ^ 2) : ℝ) : ℂ) +
        (s * (c * b * conj y₁ * conj x₁ + φ * conj x₀) - I * conj r₀ * conj x₁) / b := by
    rw [hY, hφ]
    push_cast
    simp only [norm_sq_eq, map_sub, map_add, map_mul, conj_I, conj_ofReal, conj_conj]
    field_simp
    linear_combination (-(s * (c * b * conj y₁ + b * x₁) * conj x₁) -
      s * b * conj c * conj x₀ * conj y₀ : ℂ) * I_sq
  have h2 : I * ((conj (c * b) * conj Y - b * X) * y₁ + φ * Y') =
      ((s * (‖c * b * y₁‖ ^ 2 + ‖φ‖ ^ 2) : ℝ) : ℂ) -
        I * (conj (c * b) * conj r₀ * y₁ + φ * r₁) := by
    rw [hY, hY', hX, hφ]
    push_cast
    simp only [norm_sq_eq, map_sub, map_add, map_mul, conj_I, conj_ofReal, conj_conj]
    linear_combination (-(s * c * b * conj c * b * y₁ * conj y₁) -
      s * (conj c * b * conj y₀ - b * x₀) * (c * b * y₀ - b * conj x₀) : ℂ) * I_sq
  have h3 := congrArg re h1
  have h4 := congrArg re h2
  rw [add_re, ofReal_re, div_ofReal_re] at h3
  rw [sub_re, ofReal_re] at h4
  rw [h3, h4]
  have h5 : -(s * (‖c * b * y₁‖ * ‖x₁‖ + ‖φ‖ * ‖x₀‖) + ‖r₀‖ * ‖x₁‖) ≤
      (s * (c * b * conj y₁ * conj x₁ + φ * conj x₀) - I * conj r₀ * conj x₁).re := by
    refine neg_le_of_neg_le ((neg_le_abs _).trans ((abs_re_le_norm _).trans
      ((norm_sub_le _ _).trans (add_le_add ?_ ?_))))
    · rw [norm_mul, norm_real, Real.norm_of_nonneg hs.le]
      refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans_eq ?_) hs.le
      simp only [norm_mul, norm_conj]
    · rw [norm_mul, norm_mul, norm_I, one_mul, norm_conj, norm_conj]
  have h6 : (I * (conj (c * b) * conj r₀ * y₁ + φ * r₁)).re ≤ ‖r₀‖ * ‖y₁‖ + ‖φ‖ * ‖r₁‖ := by
    refine (re_le_norm _).trans ?_
    rw [norm_mul, norm_I, one_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ (norm_mul _ _).le)
    rw [norm_mul, norm_mul, norm_conj, norm_conj]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) ha) (norm_nonneg _)
  generalize (s * (c * b * conj y₁ * conj x₁ + φ * conj x₀) - I * conj r₀ * conj x₁).re = Z at *
  generalize (I * (conj (c * b) * conj r₀ * y₁ + φ * r₁)).re = V at *
  generalize ‖c * b * y₁‖ = P at *
  generalize ‖φ‖ = Q at *
  have h7 : -(s * (P * (‖x₁‖ / b) + Q * (‖x₀‖ / b)) + ‖r₀‖ * (‖x₁‖ / b)) ≤ Z / b := by
    rw [le_div_iff₀ hb]
    refine (Eq.le ?_).trans h5
    field_simp
  have h8 := div_le_div_of_nonneg_right h6 (by positivity : 0 ≤ 2 * δ)
  have h9 : (‖x₀‖ ^ 2 + ‖x₁‖ ^ 2) / b ^ 2 = (‖x₀‖ / b) ^ 2 + (‖x₁‖ / b) ^ 2 := by
    rw [add_div, div_pow, div_pow]
  rw [mul_div_assoc, h9]
  generalize ‖x₀‖ / b = W at *
  generalize ‖x₁‖ / b = W' at *
  have e1 := mul_le_mul_of_nonneg_left (mul_le_add_div hδ P W') hs.le
  have e2 := mul_le_mul_of_nonneg_left (mul_le_add_div hδ Q W) hs.le
  have e3 := mul_le_add_div hδ ‖r₀‖ W'
  have e4 := div_le_div_of_nonneg_right (mul_le_add_div (pow_pos hδ 2) ‖r₀‖ ‖y₁‖)
    (by positivity : 0 ≤ 2 * δ)
  have e5 := div_le_div_of_nonneg_right (mul_le_add_div (pow_pos hδ 2) ‖r₁‖ Q)
    (by positivity : 0 ≤ 2 * δ)
  have e6 (t : ℝ) : (t ^ 2 / (2 * δ ^ 2)) / (2 * δ) = 1 / (4 * δ ^ 3) * t ^ 2 := by
    field_simp
    ring
  have e7 (t : ℝ) : δ ^ 2 * t ^ 2 / 2 / (2 * δ) = δ * t ^ 2 / 4 := by
    field_simp
    ring
  rw [add_div, e6, e7] at e4 e5
  have e8 : 0 ≤ 1 / (2 * δ) * ‖r₁‖ ^ 2 := by positivity
  have e9 : 0 ≤ s * δ * W ^ 2 := by positivity
  have e10 : 0 ≤ δ * W ^ 2 := by positivity
  have e11 : 0 ≤ δ * Q ^ 2 := by positivity
  have e12 : 0 ≤ δ * ‖y₁‖ ^ 2 := by positivity
  have e13 : 0 ≤ s * δ * W' ^ 2 := by positivity
  have e14 : 0 ≤ δ * W' ^ 2 := by positivity
  have e15 : (s * (P ^ 2 + Q ^ 2) - V) / (2 * δ) =
      s * (P ^ 2 / (2 * δ)) + s * (Q ^ 2 / (2 * δ)) - V / (2 * δ) := by ring
  have e16 : ‖r₀‖ ^ 2 / (2 * δ) = 1 / (2 * δ) * ‖r₀‖ ^ 2 := by ring
  have e17 : (‖r₀‖ * ‖y₁‖ + Q * ‖r₁‖) / (2 * δ) =
    ‖r₀‖ * ‖y₁‖ / (2 * δ) + ‖r₁‖ * Q / (2 * δ) := by ring
  rw [e15]
  rw [e16] at e3
  rw [e17] at h8
  linarith

variable {κ : ℝ} {g : ℂ → ℝ} {d : ℕ} {x : ℂ → EuclideanSpace ℂ (Fin 2)}

/-- The inverse of the core grows slowly. -/
private theorem exists_inv_exp_le (hκ : 0 < κ) (hg : ContDiff ℝ ∞ g)
    (h : IsVortex κ (realConnection g) fun z => z ^ d * Real.exp (g z)) {c : ℝ} (hc : 0 < c) :
    ∃ B, ∀ z, (Real.exp (g z))⁻¹ ≤ B * Real.exp (c * ‖z‖) := by
  have hc' : Continuous fun z : ℂ => (Real.exp (g z))⁻¹ * Real.exp (-(c * ‖z‖)) :=
    (hg.continuous.rexp.inv₀ fun z => (Real.exp_pos _).ne').mul (by fun_prop)
  obtain ⟨w, hw⟩ := Continuous.exists_forall_ge' (x₀ := 0)
    (f := fun z => max ((Real.exp (g z))⁻¹ * Real.exp (-(c * ‖z‖))) (2 * (d.factorial / c ^ d)))
    (hc'.max continuous_const) (by
      filter_upwards [(h.tendsto_norm hκ).eventually (lt_mem_nhds one_half_lt_one)] with z hz
      refine (max_le ?_ le_rfl).trans (le_max_right _ _)
      rw [norm_mul, norm_pow, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le] at hz
      have h1 := Real.pow_div_factorial_le_exp (c * ‖z‖) (by positivity) d
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), inv_le_iff_one_le_mul₀
        (Real.exp_pos _)]
      rw [div_le_iff₀ (by positivity), mul_pow, ← le_div_iff₀' (by positivity)] at h1
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (g z)).le
      calc 1 ≤ 2 * (‖z‖ ^ d * Real.exp (g z)) := by linarith
        _ ≤ 2 * (Real.exp (c * ‖z‖) * d.factorial / c ^ d * Real.exp (g z)) := by gcongr
        _ = _ := by ring)
  obtain ⟨B, hB⟩ : ∃ B, ∀ z, (Real.exp (g z))⁻¹ * Real.exp (-(c * ‖z‖)) ≤ B :=
    ⟨_, fun z => (le_max_left _ _).trans (hw z)⟩
  refine ⟨B, fun z => ?_⟩
  have h1 := hB z
  rwa [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at h1

/-- The quotient of a zero mode and the core is square integrable. -/
private theorem integrable_div_exp (hκ : 0 < κ) (hg : ContDiff ℝ ∞ g)
    (h : IsVortex κ (realConnection g) fun z => z ^ d * Real.exp (g z))
    (hx : x ∈ zeroModes κ (realConnection g) fun z => z ^ d * Real.exp (g z)) :
    Integrable fun z => ‖x z‖ ^ 2 / Real.exp (g z) ^ 2 := by
  obtain ⟨c, C, hc, hC, h1⟩ := (isDecaying_iff.1
    ((isFramed_pow hκ hg h).isDecaying_of_mem_zeroModes hκ hx)).exists_norm_le_exp
  obtain ⟨B, hB⟩ := exists_inv_exp_le hκ hg h (half_pos hc)
  refine ((AndersenKashaev.integrable_exp_neg_mul_norm (volume : Measure ℂ) hc).const_mul
    ((C * B) ^ 2)).mono' ((hx.1.continuous.norm.pow 2).div (hg.continuous.rexp.pow 2)
      fun z => (pow_pos (Real.exp_pos _) 2).ne').aestronglyMeasurable (ae_of_all _ fun z => ?_)
  have h2 : ‖x z‖ / Real.exp (g z) ≤ C * B * Real.exp (-(c / 2) * ‖z‖) := by
    have h3 := mul_le_mul (h1 (0, z)).1 (hB z) (by positivity) (by positivity)
    refine h3.trans_eq ?_
    rw [show -(c / 2) * ‖z‖ = -c * ‖z‖ + c / 2 * ‖z‖ by ring, Real.exp_add]
    ring
  rw [Real.norm_of_nonneg (by positivity), ← div_pow]
  refine (pow_le_pow_left₀ (by positivity) h2 2).trans_eq ?_
  rw [mul_pow, ← Real.exp_nat_mul]
  congr 2
  push_cast
  ring

/-- The coupling of a zero mode by the core is square integrable. -/
private theorem memLp_bracket (hg : ContDiff ℝ ∞ g)
    (h : IsVortex κ (realConnection g) fun z => z ^ d * Real.exp (g z))
    (hx : x ∈ zeroModes κ (realConnection g) fun z => z ^ d * Real.exp (g z)) :
    MemLp (fun z => bracketFirst κ (x z) !₂[0, (Real.exp (g z) : ℂ)]) 2 := by
  obtain ⟨G, hG1, hG⟩ := h.exists_exp_le hg
  have hE : ContDiff ℝ ∞ fun z => (Real.exp (g z) : ℂ) :=
    ofRealCLM.contDiff.comp (Real.contDiff_exp.comp hg)
  have hx' (i) : ContDiff ℝ ∞ fun z => I * conj (x z i) * (Real.exp (g z) : ℂ) :=
    (contDiff_const.mul (conjCLE.contDiff.comp (contDiff_apply hx.1 i))).mul hE
  have hc : Continuous fun z => (√(2 * κ) : ℂ) • (!₂[I * conj (x z 1) * (Real.exp (g z) : ℂ),
      I * conj (x z 0) * (Real.exp (g z) : ℂ)] : EuclideanSpace ℂ (Fin 2)) :=
    (contDiff_pair (hx' 1) (hx' 0)).continuous.const_smul (√(2 * κ) : ℂ)
  simp only [bracketFirst_pair]
  refine hx.2.1.of_le_mul (c := √(2 * κ) * G) hc.aestronglyMeasurable (ae_of_all _ fun z => ?_)
  rw [norm_smul, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  refine (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)).trans_eq (mul_assoc _ _ _).symm
  have h1 : ‖(!₂[I * conj (x z 1) * (Real.exp (g z) : ℂ), I * conj (x z 0) * (Real.exp (g z) : ℂ)] :
      EuclideanSpace ℂ (Fin 2))‖ = Real.exp (g z) * ‖x z‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), mul_pow, EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [mul_pow, -ofReal_exp]
    ring
  rw [h1]
  exact mul_le_mul_of_nonneg_right (hG z).1 (norm_nonneg _)

/-- The estimate for a test function. -/
private theorem exists_forall_integral_le (hκ : 0 < κ) (hg : ContDiff ℝ ∞ g)
    (h : IsVortex κ (realConnection g) fun z => z ^ d * Real.exp (g z))
    (hx : x ∈ zeroModes κ (realConnection g) fun z => z ^ d * Real.exp (g z)) :
    ∃ K, 0 ≤ K ∧ ∀ δ, 0 < δ → ∀ y : TestPair, √(2 * κ) * ∫ z, ‖x z‖ ^ 2 ≤
      (1 / (4 * δ ^ 3) + 1 / (2 * δ)) * (∫ z, ‖adjointLinearised κ (realConnection g)
        (fun z => z ^ d * Real.exp (g z)) y z +
          bracketFirst κ (x z) !₂[0, (Real.exp (g z) : ℂ)]‖ ^ 2) +
        δ * (2 * (∫ z, ‖y z‖ ^ 2) + K) := by
  obtain ⟨G, hG1, hG⟩ := h.exists_exp_le hg
  have hs : 0 < √(2 * κ) := Real.sqrt_pos.2 (by positivity)
  set s := √(2 * κ) with hsd
  set W := ∫ z, ‖x z‖ ^ 2 / Real.exp (g z) ^ 2 with hW
  set X := ∫ z, ‖x z‖ ^ 2 with hX
  have hW0 : 0 ≤ W := integral_nonneg fun z => by positivity
  have hX0 : 0 ≤ X := integral_nonneg fun z => by positivity
  refine ⟨2 * G ^ 2 * X + (s + 1) * W, by positivity, fun δ hδ y => ?_⟩
  have hy (i) : ContDiff ℝ ∞ fun z => y z i := contDiff_apply y.contDiff i
  have hx' (i) : ContDiff ℝ ∞ fun z => x z i := contDiff_apply hx.1 i
  have hE : ContDiff ℝ ∞ fun z => (Real.exp (g z) : ℂ) :=
    ofRealCLM.contDiff.comp (Real.contDiff_exp.comp hg)
  have hE0 (z) : (Real.exp (g z) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.exp_pos _).ne'
  let F (z : ℂ) : ℂ := conj (y z 0) * conj (x z 1 * (Real.exp (g z) : ℂ)⁻¹)
  let F' (z : ℂ) : ℂ := (conj (z ^ d * Real.exp (g z)) * conj (y z 0) -
    conj (Real.exp (g z) : ℂ) * x z 0) * y z 1
  have hF : ContDiff ℝ ∞ F := (conjCLE.contDiff.comp (hy 0)).mul
    (conjCLE.contDiff.comp ((hx' 1).mul (hE.inv hE0)))
  have hF' : ContDiff ℝ ∞ F' := (((conjCLE.contDiff.comp h.contDiff_section).mul
    (conjCLE.contDiff.comp (hy 0))).sub ((conjCLE.contDiff.comp hE).mul (hx' 0))).mul (hy 1)
  have hyc (i) := hasCompactSupport_apply y.hasCompactSupport i
  have hFc : HasCompactSupport F :=
    HasCompactSupport.mul_right ((hyc 0).comp_left (map_zero (starRingEnd ℂ)))
  have hFc' : HasCompactSupport F' := HasCompactSupport.mul_left (hyc 1)
  have hd {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) (z) : DifferentiableAt ℝ f z :=
    hf.differentiable (by simp) z
  have hFz (z) : 2 * wirtinger F z = conj (2 * wirtingerBar (fun w => y w 0) z) *
      (conj (x z 1) / (Real.exp (g z) : ℝ)) + conj (y z 0) * conj (I * s * z ^ d * x z 0) := by
    have hv : ContDiff ℝ ∞ fun w => x w 1 * (Real.exp (g w) : ℂ)⁻¹ := (hx' 1).mul (hE.inv hE0)
    have e1 : 2 * wirtingerBar (fun w => x w 1 * (Real.exp (g w) : ℂ)⁻¹) z =
        I * s * z ^ d * x z 0 := by
      have e2 := dbar_realConnection (P := fun _ => 1) (hg.differentiable (by simp) z)
        (differentiableAt_const _)
      have e3 := congrArg (· 1) (hx.2.2 z)
      have e4 : (fun w => x w 1) = fun w => x w 1 * (Real.exp (g w) : ℂ)⁻¹ * Real.exp (g w) :=
        funext fun w => (inv_mul_cancel_right₀ (hE0 w) _).symm
      simp only [one_mul, dbar] at e2
      simp only [linearised, PiLp.zero_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one, dbar]
        at e3
      rw [e4, (wirtinger_mul (hd hv z) (hd hE z)).2] at e3
      refine mul_right_cancel₀ (hE0 z) ?_
      have e5 := inv_mul_cancel₀ (hE0 z)
      rw [← hsd] at e3
      linear_combination e3 - x z 1 * (Real.exp (g z) : ℂ)⁻¹ * e2 -
        I * realConnection g z * x z 1 * e5
    have e5 := (wirtinger_mul (hd (conjCLE.contDiff.comp (hy 0)) z)
      (hd (conjCLE.contDiff.comp hv) z)).1
    have e6 : wirtinger F z = _ := e5
    have e7 := (wirtinger_conj (hd (hy 0) z)).1
    have e8 := (wirtinger_conj (hd hv z)).1
    simp only [Function.comp_def, conjCLE_apply] at e6
    rw [e6, e7, e8, ← e1]
    simp only [map_mul, map_inv₀, conj_ofReal, conj_ofNat]
    ring
  set r := fun z => adjointLinearised κ (realConnection g) (fun z => z ^ d * Real.exp (g z)) y z +
    bracketFirst κ (x z) !₂[0, (Real.exp (g z) : ℂ)] with hr
  have hpt (z) : s * ‖x z‖ ^ 2 ≤ (I * (2 * wirtinger F z)).re +
      (I * (2 * wirtinger F' z)).re / (2 * δ) + (1 / (4 * δ ^ 3) + 1 / (2 * δ)) * ‖r z‖ ^ 2 +
      δ * (2 * ‖y z‖ ^ 2 + 2 * G ^ 2 * ‖x z‖ ^ 2) +
      (s + 1) * δ * (‖x z‖ ^ 2 / Real.exp (g z) ^ 2) := by
    have e1 := congrArg (· 0) (hx.2.2 z)
    have e2 := wirtinger_first (hd h.contDiff_section z) (hd hE z) (h.dbar_eq_zero z) (by
      simpa only [one_mul] using dbar_realConnection (P := fun _ => 1)
        (hg.differentiable (by simp) z) (differentiableAt_const _)) (hd (hx' 0) z) (hd (hy 0) z)
      (hd (hy 1) z)
    simp only [conj_ofReal (Real.exp (g z))] at e2
    have e3 : 2 * wirtinger F' z = _ := e2
    rw [hFz, e3]
    simp only [linearised, PiLp.zero_apply, Matrix.cons_val_zero, ← hsd] at e1
    have e4 := le_of_equations (x₀ := x z 0) (y₀ := y z 0) (y₁ := y z 1) (r₀ := r z 0) (r₁ := r z 1)
      (Y := 2 * wirtingerBar (fun w => y w 0) z) (Y' := del (realConnection g) (fun w => y w 1) z)
      hs hδ (Real.exp_pos (g z)) (h.norm_le_one z) rfl (eq_neg_of_add_eq_zero_left e1) (by
        simp only [hr, adjointLinearised, bracketFirst_pair, ← hsd]
        simp
        ring) (by
        simp only [hr, adjointLinearised, bracketFirst_pair, ← hsd]
        simp
        ring)
    have e5 (v : EuclideanSpace ℂ (Fin 2)) : ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    rw [e5, e5] at e4
    have e6 : ‖conj (z ^ d * (Real.exp (g z) : ℂ)) * conj (y z 0) - Real.exp (g z) * x z 0‖ ≤
        ‖y z 0‖ + G * ‖x z 0‖ := by
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, norm_conj, norm_conj]
        exact mul_le_of_le_one_left (norm_nonneg _) (h.norm_le_one z)
      · rw [norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact mul_le_mul_of_nonneg_right (hG z).1 (norm_nonneg _)
    have e7 := pow_le_pow_left₀ (norm_nonneg _) e6 2
    have e8 : ‖y z 1‖ ^ 2 + ‖conj (z ^ d * (Real.exp (g z) : ℂ)) * conj (y z 0) -
        Real.exp (g z) * x z 0‖ ^ 2 ≤ 2 * ‖y z‖ ^ 2 + 2 * G ^ 2 * ‖x z‖ ^ 2 := by
      have := e5 (y z)
      have := mul_le_mul_of_nonneg_left (e5 (x z)).le (sq_nonneg G)
      nlinarith [sq_nonneg (‖y z 0‖ - G * ‖x z 0‖), sq_nonneg ‖y z 1‖,
        mul_nonneg (sq_nonneg G) (sq_nonneg ‖x z 1‖)]
    have e9 := mul_le_mul_of_nonneg_left e8 hδ.le
    rw [mul_div_assoc ((s + 1) * δ)] at e4
    linarith
  have hn {F : ℂ → ℂ} (hF : ContDiff ℝ ∞ F) (hc : HasCompactSupport F) :
      Integrable (fun z => (I * (2 * wirtinger F z)).re) ∧
        ∫ z, (I * (2 * wirtinger F z)).re = 0 := by
    have e1 : Integrable fun z => I * (2 * wirtinger F z) :=
      (((contDiff_wirtinger hF).1.continuous.integrable_of_hasCompactSupport
        (hasCompactSupport_wirtinger hc).1).const_mul 2).const_mul I
    refine ⟨reCLM.integrable_comp e1, (reCLM.integral_comp_comm e1).trans ?_⟩
    rw [integral_const_mul, integral_const_mul,
      (integral_wirtinger_eq_zero (hF.of_le (by simp)) hc).1]
    simp
  have i1 := hn hF hFc
  have i2 := hn hF' hFc'
  have i3 : Integrable fun z => ‖r z‖ ^ 2 := ((memLp_adjointLinearised h.contDiff_connection
    h.contDiff_section y).add (memLp_bracket hg h hx)).integrable_norm_pow two_ne_zero
  have i4 : Integrable fun z => ‖y z‖ ^ 2 := (memLp_test y).integrable_norm_pow two_ne_zero
  have i5 : Integrable fun z => ‖x z‖ ^ 2 := hx.2.1.integrable_norm_pow two_ne_zero
  have i6 := integrable_div_exp hκ hg h hx
  have i7 := integral_mono (i5.const_mul s) ((((i1.1.add (i2.1.div_const (2 * δ))).add
    (i3.const_mul _)).add (((i4.const_mul 2).add (i5.const_mul (2 * G ^ 2))).const_mul δ)).add
      (i6.const_mul _)) hpt
  rw [integral_const_mul, integral_add' ((((i1.1.add (i2.1.div_const (2 * δ))).add
    (i3.const_mul _)).add (((i4.const_mul 2).add (i5.const_mul (2 * G ^ 2))).const_mul δ)))
      (i6.const_mul _), integral_add' ((i1.1.add (i2.1.div_const (2 * δ))).add (i3.const_mul _))
    (((i4.const_mul 2).add (i5.const_mul (2 * G ^ 2))).const_mul δ),
    integral_add' (i1.1.add (i2.1.div_const (2 * δ))) (i3.const_mul _),
    integral_add' i1.1 (i2.1.div_const (2 * δ)), i1.2, integral_div, i2.2, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_add' (i4.const_mul 2)
      (i5.const_mul (2 * G ^ 2)), integral_const_mul, integral_const_mul, ← hW, ← hX] at i7
  refine i7.trans_eq ?_
  ring

/-- Zero modes of norm zero vanish. -/
theorem eq_zero_of_integral_norm_sq {q α : ℂ → ℂ} (hx : x ∈ zeroModes κ q α)
    (h0 : ∫ z, ‖x z‖ ^ 2 = 0) : x = 0 := by
  rw [integral_eq_zero_iff_of_nonneg (fun z => by positivity)
    (hx.2.1.integrable_norm_pow two_ne_zero)] at h0
  refine (Continuous.ae_eq_iff_eq volume hx.1.continuous continuous_const).1 ?_
  filter_upwards [h0] with z hz
  simpa using hz

/-- **The coupling of the zero modes by the core is not degenerate.** -/
theorem IsVortex.eq_zero_of_integral_bracket (hκ : 0 < κ) (hg : ContDiff ℝ ∞ g)
    (h : IsVortex κ (realConnection g) fun z => z ^ d * Real.exp (g z))
    (hx : x ∈ zeroModes κ (realConnection g) fun z => z ^ d * Real.exp (g z)) {ι : Type*}
    (m : Module.Basis ι ℂ (zeroModes κ (realConnection g) fun z => z ^ d * Real.exp (g z)))
    (h0 : ∀ i, ∫ z, inner ℂ ((m i).1 z) (bracketFirst κ (x z) !₂[0, (Real.exp (g z) : ℂ)]) = 0) :
    x = 0 := by
  obtain ⟨K, hK, hle⟩ := exists_forall_integral_le hκ hg h hx
  obtain ⟨C, hC, hle'⟩ := exists_norm_testMap_le hκ (∫ z, (1 - ‖z ^ d * (Real.exp (g z) : ℂ)‖ ^ 2))
  have hf := memLp_bracket hg h hx
  set A := adjointMap κ h.contDiff_connection h.contDiff_section with hA
  have h1 : -hf.toLp _ ∈ (LinearMap.range A).topologicalClosure := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure]
    refine neg_mem fun w hw => ?_
    obtain ⟨e, he, hwe⟩ := exists_mem_zeroModes (κ := κ) h.contDiff_connection h.contDiff_section
      (Lp.memLp w) fun y hy hys => by
        have h1 := inner_toLp (Lp.memLp w) (memLp_adjointLinearised (κ := κ) h.contDiff_connection
          h.contDiff_section ⟨y, hy, hys, Set.subset_univ _⟩)
        rw [Lp.toLp_coeFn] at h1
        exact h1.symm.trans
          (Submodule.inner_left_of_mem_orthogonal (LinearMap.mem_range_self A _) hw)
    let L : zeroModes κ (realConnection g) (fun z => z ^ d * Real.exp (g z)) →ₗ[ℂ] PairSpace :=
      { toFun x := x.2.2.1.toLp _
        map_add' _ _ := rfl
        map_smul' _ _ := rfl }
    have h2 : innerₛₗ ℂ (hf.toLp _) ∘ₗ L = 0 := m.ext fun i =>
      inner_eq_zero_symm.1 ((inner_toLp (m i).2.2.1 hf).trans (h0 i))
    have h3 : w = L ⟨e, he⟩ := Lp.ext (hwe.trans he.2.1.coeFn_toLp.symm)
    rw [h3]
    exact inner_eq_zero_symm.1 (LinearMap.congr_fun h2 ⟨e, he⟩)
  have hs : 0 < √(2 * κ) := Real.sqrt_pos.2 (by positivity)
  have h2 : √(2 * κ) * ∫ z, ‖x z‖ ^ 2 ≤ 0 := by
    refine le_of_forall_pos_le_add fun η hη => ?_
    set M := 2 * (C * (‖hf.toLp _‖ + 1)) ^ 2 + K with hM
    have hM0 : 0 ≤ M := by positivity
    set δ := η / (2 * (M + 1)) with hδd
    have hδ : 0 < δ := by positivity
    set D := 1 / (4 * δ ^ 3) + 1 / (2 * δ) with hD
    have hD0 : 0 ≤ D := by positivity
    set ε := min 1 (η / (2 * (D + 1))) with hεd
    have hε : 0 < ε := by positivity
    obtain ⟨_, ⟨y, rfl⟩, hy⟩ := Metric.mem_closure_iff.1 h1 ε hε
    have h3 := hle δ hδ y
    have h4 : ‖A y + hf.toLp _‖ < ε := by
      rw [dist_comm, dist_eq_norm, sub_neg_eq_add] at hy
      exact hy
    have h5 : ∫ z, ‖adjointLinearised κ (realConnection g) (fun z => z ^ d * Real.exp (g z)) y z +
        bracketFirst κ (x z) !₂[0, (Real.exp (g z) : ℂ)]‖ ^ 2 = ‖A y + hf.toLp _‖ ^ 2 := by
      rw [hA, adjointMap, LinearMap.coe_mk, AddHom.coe_mk, ← MemLp.toLp_add, norm_toLp_sq]
      rfl
    have h6 : ∫ z, ‖y z‖ ^ 2 = ‖testMap y‖ ^ 2 := (norm_toLp_sq (memLp_test y)).symm
    have h7 : ‖testMap y‖ ≤ C * (‖hf.toLp _‖ + 1) := by
      refine (hle' h le_rfl y).trans (mul_le_mul_of_nonneg_left ?_ hC.le)
      have h8 := norm_sub_le (A y + hf.toLp _) (hf.toLp _)
      rw [add_sub_cancel_right] at h8
      linarith [min_le_left 1 (η / (2 * (D + 1)))]
    rw [h5, h6] at h3
    have h8 : ‖A y + hf.toLp _‖ ^ 2 ≤ η / (2 * (D + 1)) := by
      have h9 := pow_le_pow_left₀ (norm_nonneg _) h4.le 2
      have h10 : ε ^ 2 ≤ 1 * ε := by
        rw [sq]
        exact mul_le_mul_of_nonneg_right (min_le_left _ _) hε.le
      linarith [min_le_right 1 (η / (2 * (D + 1)))]
    have h9 := mul_le_mul_of_nonneg_left h8 hD0
    have h10 : D * (η / (2 * (D + 1))) ≤ η / 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
      nlinarith
    have h11 : δ * (2 * ‖testMap y‖ ^ 2 + K) ≤ δ * M :=
      mul_le_mul_of_nonneg_left (add_le_add_left (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) h7 2) two_pos.le) _) hδ.le
    have h12 : δ * M ≤ η / 2 := by
      rw [hδd, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
      nlinarith
    linarith
  exact eq_zero_of_integral_norm_sq hx (le_antisymm (nonpos_of_mul_nonpos_right h2 hs)
    (integral_nonneg fun z => by positivity))

end SeibergWitten.PlaneVortex
