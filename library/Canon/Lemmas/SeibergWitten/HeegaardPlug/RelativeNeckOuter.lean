/-
One-forms relative to a moving curve are positive in the neck, far from the curve.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ExistsGuide
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RelativeNeckForm

/-!
# One-forms in the neck, far from the curve

The curve from the edge of a disc to a handle is brought to the line `0` in the neck. We show that
the one-form that vanishes on its surface is positive in the neck, far from the curve.

## Main result

* `SeibergWitten.HeegaardPlug.IsSqueeze.exists_isPositiveForm_far_neck`
-/

open Complex Filter Set Topology
open scoped ComplexConjugate ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The collar has the height of the strips behind the pages. -/
private theorem collarHeight_eq {μ t : ℝ} (h : ℝ → ℝ) (hμ : 0 < μ) (ht : μ / 16 ≤ t) :
    collarHeight μ h t = h t := by
  have h1 : Real.smoothTransition (32 * t / μ - 1) = 1 := by
    refine Real.smoothTransition.one_of_one_le ?_
    rw [le_sub_iff_add_le, le_div_iff₀ hμ]
    linarith
  rw [collarHeight, h1]
  ring

variable {w σ κ ℓ μ d D η s t : ℝ} {C : ℕ → ℝ} {S h : ℝ → ℝ} {ν : ℂ × ℝ → ℂ} {f : ℝ × ℝ → ℂ}
  {z : ℂ}

/-- The vector that follows the curve is near the velocity of the curve, up to a factor. -/
private theorem abs_vector_sub_le {E : Guide} {x : ℝ × ℝ} {M : ℝ} (hE : |E.sign| ≤ 1)
    (hμ : μ ∈ Ioc 0 1) (hM : 1 ≤ M) (hMμ : 4 * (M ^ 2 * μ ^ 2) ≤ 1)
    (hν : E.turn (E.curve x, x.2) = (μ ^ 2 : ℝ) * I) :
    let a := fderiv ℝ E.curve x (1, 0)
    let b := fderiv ℝ E.curve x (0, 1)
    |a.re| ≤ M → |a.im| ≤ M * μ ^ 3 → |b.re| ≤ M / μ → |b.im| ≤ M * μ ^ 2 →
      |(E.vector x).2 * b.re - (E.vector x).1.re| ≤ 6 * M ^ 3 * μ := by
  intro a b ha ha' hb hb'
  have hμ0 := hμ.1
  have hμ2 : μ ^ 2 ≠ 0 := pow_ne_zero 2 hμ0.ne'
  let v : ℂ × ℝ := (b + E.sign * quarterTurn ((μ ^ 2 : ℝ) * I) a, 1 - E.sign * (conj a * b).im)
  have hE' : E.vector x = (√(turnSq ((μ ^ 2 : ℝ) * I) v))⁻¹ • v := by
    simp only [Guide.vector, hν]
    rfl
  have h1 : |E.sign * (conj a * b).im| ≤ 2 * M ^ 2 * μ ^ 2 := by
    have h2 : (conj a * b).im = a.re * b.im - a.im * b.re := by
      simp
      ring
    rw [h2]
    refine (mul_bound hE (sub_bound (mul_bound ha hb') (mul_bound ha' hb))).trans (le_of_eq ?_)
    field_simp
    ring
  have h2 : 1 / 2 ≤ √(turnSq ((μ ^ 2 : ℝ) * I) v) := by
    refine le_trans ?_ (le_sqrt_turnSq hμ0 v).2.2
    refine le_trans ?_ (le_abs_self _)
    linarith [(abs_le.1 h1).2]
  have h3 : v.1.re = b.re - E.sign * (a.im / μ ^ 2) := by
    have h3 (r : ℝ) : (quarterTurn (r * I) a).re = -(a.im / r) := by simp [quarterTurn]
    simp only [v]
    rw [add_re, re_ofReal_mul, h3]
    ring
  have h4 : |(√(turnSq ((μ ^ 2 : ℝ) * I) v))⁻¹| ≤ 2 := by
    rw [abs_of_pos (by positivity)]
    exact inv_le_of_inv_le₀ two_pos (by linarith)
  have h5 : (E.vector x).2 * b.re - (E.vector x).1.re = (√(turnSq ((μ ^ 2 : ℝ) * I) v))⁻¹ *
      (E.sign * (a.im / μ ^ 2) - E.sign * (conj a * b).im * b.re) := by
    rw [hE', Prod.smul_fst, Prod.smul_snd, smul_re, h3]
    simp only [v, smul_eq_mul]
    ring
  have h6 : |a.im / μ ^ 2| ≤ M * μ := by
    rw [abs_div, abs_of_pos (pow_pos hμ0 2), div_le_iff₀ (pow_pos hμ0 2)]
    linarith
  rw [h5]
  refine (mul_bound h4 (sub_bound (mul_bound hE h6) (mul_bound h1 hb))).trans ?_
  have h7 : M ≤ M ^ 3 := by simpa using pow_le_pow_right₀ hM (show 1 ≤ 3 by norm_num)
  calc _ = (2 * M + 4 * M ^ 3) * μ := by
        field_simp
        ring
    _ ≤ _ := by
        gcongr
        linarith

/-- In the neck the cut-off depends on the imaginary part only. -/
private theorem exists_fderiv_neckFactor {B : ℝ} (hB : ∀ q, |deriv Real.smoothTransition q| ≤ B)
    (hμ : 0 < μ) (hη : 0 < η) (hS : ContDiff ℝ ∞ S) (hS1 : ∀ r ≤ d, S r = 1)
    (ht : D - μ * d < t) (hz : |z.im| ≤ η * μ ^ 2) :
    ∃ k, |k| ≤ 8 * B / η / μ ^ 2 ∧ ∀ v : ℝ × ℂ × ℝ,
      fderiv ℝ (neckFactor η (neckHeight S μ D)) (s, z, t) v = k * v.2.1.im := by
  have hr : (D - t) / μ < d := by
    rw [div_lt_iff₀ hμ]
    linarith
  have h1 : S =ᶠ[𝓝 ((D - t) / μ)] fun _ => 1 := by
    filter_upwards [Iio_mem_nhds hr] with r hr
    exact hS1 r hr.le
  have h0 : S ((D - t) / μ) ≠ 0 := by simp [h1.eq_of_nhds]
  have h2 := fderiv_neckFactor (s := s) (z := z) hμ.ne' hη.ne' hS h0
  simp only [h1.eq_of_nhds, h1.deriv_eq, deriv_const, zero_div, mul_zero, zero_mul, add_zero,
    mul_one] at h2
  have hρ : 0 < η * μ ^ 2 / 2 := by positivity
  refine ⟨deriv Real.smoothTransition (2 - (z.im / (η * μ ^ 2 / 2)) ^ 2) *
    -(2 * (z.im / (η * μ ^ 2 / 2)) / (η * μ ^ 2 / 2)), ?_, fun v => (h2 v.1 v.2).trans (by ring)⟩
  have h3 : |z.im / (η * μ ^ 2 / 2)| ≤ 2 := by
    rw [abs_div, abs_of_pos hρ, div_le_iff₀ hρ]
    linarith
  have h4 := (abs_nonneg _).trans (hB 0)
  rw [abs_mul, abs_neg, abs_div, abs_mul, abs_two, abs_of_pos hρ]
  calc _ ≤ B * (2 * 2 / (η * μ ^ 2 / 2)) := by
        gcongr
        exact hB _
    _ = _ := by
        field_simp
        norm_num

/-- The vector that follows the curve, and its change. -/
private theorem vector_edgeGuide_bounds {b : ℝ} (hf : IsEdge σ κ ℓ C ν f) (hℓ : 0 < ℓ)
    (hσ : σ ^ 2 = 1) (hμ : 0 < μ) (hS : ContDiff ℝ ∞ S) (hS0 : ∀ r, 0 < S r)
    (hN : ∀ s, ∀ t ∈ Ioo μ D, 0 < neckRun S μ d (fun s => (f (s, 0)).re) (s, (D - t) / μ))
    (ht : t ∈ Ioo μ D) (hb : b ≤ 1)
    (hβ : JetLE b (neckAngle S μ d fun s => (f (s, 0)).re) (s, (D - t) / μ)) :
    let E := edgeGuide w σ μ d D ν (neckHeight S μ D) f
    let β := neckAngle S μ d fun s => (f (s, 0)).re
    let v' := fderiv ℝ E.vector (s, t)
    DifferentiableAt ℝ E.vector (s, t) ∧ 1 / 2 ≤ (E.vector (s, t)).2 ∧ (E.vector (s, t)).2 ≤ 1 ∧
      |(v' (1, 0)).2| ≤ 1 ∧ |(v' (0, 1)).2| ≤ 1 / μ ∧
      (v' (0, 1)).2 = Real.sin (β (s, (D - t) / μ)) * fderiv ℝ β (s, (D - t) / μ) (0, 1) / μ := by
  intro E β v'
  have h1 : E.vector =ᶠ[𝓝 (s, t)] fun y => (((-Real.sin (β (y.1, (D - y.2) / μ)) /
      (μ * S ((D - y.2) / μ)) : ℝ) : ℂ), Real.cos (β (y.1, (D - y.2) / μ))) := by
    filter_upwards [continuous_snd.continuousAt.eventually (Ioo_mem_nhds ht.1 ht.2)] with y hy
    exact vector_edgeGuide w hf hℓ hσ hμ hy hS (hS0 _) (hN y.1 y.2 hy)
  let L : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-(μ⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ))
  have h2 : HasFDerivAt (fun y : ℝ × ℝ => (y.1, (D - y.2) / μ)) L (s, t) := by
    refine hasFDerivAt_fst.prodMk ((((hasFDerivAt_snd (𝕜 := ℝ)).const_sub D).mul_const
      μ⁻¹).congr_fderiv ?_)
    rw [smul_neg]
  have h3 := (hβ.1.differentiableAt (by simp)).hasFDerivAt.comp (s, t) h2
  have h4 : HasFDerivAt (fun y => (E.vector y).2) _ (s, t) :=
    h3.cos.congr_of_eventuallyEq (h1.mono fun y hy => congrArg Prod.snd hy)
  have h5 : DifferentiableAt ℝ E.vector (s, t) := by
    refine DifferentiableAt.congr_of_eventuallyEq ?_ h1
    have h5 : DifferentiableAt ℝ (fun y : ℝ × ℝ => μ * S ((D - y.2) / μ)) (s, t) :=
      ((hS.differentiable (by simp) ((D - t) / μ)).comp (s, t) h2.differentiableAt.snd).const_mul μ
    have h6 := h5.fun_inv (mul_pos hμ (hS0 ((D - t) / μ))).ne'
    exact (ofRealCLM.differentiableAt.comp (s, t)
      (h3.sin.differentiableAt.fun_neg.fun_mul h6)).prodMk h3.cos.differentiableAt
  have h6 (a : ℝ × ℝ) : (v' a).2 = -Real.sin (β (s, (D - t) / μ)) *
      fderiv ℝ β (s, (D - t) / μ) (a.1, -(a.2 / μ)) := by
    rw [show (v' a).2 = _ from congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L a)
      (h5.hasFDerivAt.snd.unique h4)]
    simp [L, div_eq_mul_inv, mul_comm]
    rfl
  have h7 : |Real.sin (β (s, (D - t) / μ))| ≤ 1 := Real.abs_sin_le_one _
  have h8 : (E.vector (s, t)).2 = Real.cos (β (s, (D - t) / μ)) := congrArg Prod.snd h1.eq_of_nhds
  have h9 : β (s, (D - t) / μ) ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).2 (hβ.2.trans hb)
  refine ⟨h5, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h8]
    linarith [Real.one_sub_sq_div_two_le_cos (x := β (s, (D - t) / μ))]
  · rw [h8]
    exact Real.cos_le_one _
  · rw [h6, abs_mul, abs_neg]
    refine mul_le_one₀ h7 (abs_nonneg _) ((hβ.abs_fderiv_le (n := 1) ?_).trans (by simpa))
    simp
  · rw [h6, abs_mul, abs_neg]
    refine (mul_le_of_le_one_left (abs_nonneg _) h7).trans
      ((hβ.abs_fderiv_le (n := 1 / μ) ?_).trans ?_)
    · simp [abs_of_pos hμ, hμ.le]
    · exact mul_le_of_le_one_left (by positivity) hb
  · rw [h6]
    have h10 : ((0 : ℝ), -(1 / μ)) = -(1 / μ) • ((0 : ℝ), (1 : ℝ)) := by simp
    rw [h10, map_smul, smul_eq_mul]
    ring

/-- The field that follows the curve, in the neck. -/
private theorem field_edgeGuide (hf : IsEdge σ κ ℓ C ν f) (hℓ : 0 < ℓ) (hσ : σ ^ 2 = 1) (hμ : 0 < μ)
    (hS : ContDiff ℝ ∞ S) (hS0 : ∀ r, 0 < S r)
    (hN : ∀ s, ∀ t ∈ Ioo μ D, 0 < neckRun S μ d (fun s => (f (s, 0)).re) (s, (D - t) / μ))
    (ht : t ∈ Ioo μ D) :
    let h := neckHeight S μ D
    let θ (s : ℝ) : ℝ := (f (s, 0)).re
    (edgeGuide w σ μ d D ν h f).field η μ h (s, z, t) = curlField (fun x => neckFactor η h x •
      neckForm w μ D S (neckAngle S μ d θ) (fun y => neckFade d y.2 * θ y.1)
        (fun y => σ * deriv θ y.1 * (μ ^ 3 * neckArea S d y.2)) x) (s, z, t) := by
  intro h θ
  rw [Guide.field, if_neg (by simp only; linarith [ht.1]), curlField, curlField,
    EventuallyEq.fderiv_eq (f₁ := (edgeGuide w σ μ d D ν h f).cutForm fun t => η * h t / 2) ?_]
  have h2 : Continuous fun x : ℝ × ℂ × ℝ => x.2.2 := by fun_prop
  filter_upwards [h2.continuousAt.eventually (Ioo_mem_nhds ht.1 ht.2)] with x hx
  rw [← form_edgeGuide hf hℓ hσ hμ hS hS0 hN hx]
  rfl

/-- The parts of this field. -/
private theorem field_edgeGuide_eq {k T : ℝ} (hf : IsEdge σ κ ℓ C ν f) (hℓ : 0 < ℓ) (hσ : σ ^ 2 = 1)
    (hw : w ≠ 0) (hμ : 0 < μ) (hη : 0 < η) (hS : ContDiff ℝ ∞ S) (hS0 : ∀ r, 0 < S r)
    (hN : ∀ s, ∀ t ∈ Ioo μ D, 0 < neckRun S μ d (fun s => (f (s, 0)).re) (s, (D - t) / μ))
    (ht : t ∈ Ioo μ D) (hk : ∀ v : ℝ × ℂ × ℝ,
      fderiv ℝ (neckFactor η (neckHeight S μ D)) (s, z, t) v = k * v.2.1.im)
    (hT : let β := neckAngle S μ d fun s => (f (s, 0)).re
      T = Real.sin (β (s, (D - t) / μ)) * fderiv ℝ β (s, (D - t) / μ) (0, 1) / μ) :
    let h := neckHeight S μ D
    let E := edgeGuide w σ μ d D ν h f
    let χ := neckFactor η h (s, z, t)
    let v := E.vector (s, t)
    let Y := (E.curve (s, t)).im
    let φ := 2 * π * (z - E.curve (s, t)).re / w
    E.field η μ h (s, z, t) = (⟨χ * v.1.re + k * (v.1.re * z.im - T * Y *
      (w / (2 * π) * Real.sin φ)), χ * (T * (Y * Real.cos φ - z.im))⟩,
        1 + χ * (v.2 - 1) - k * ((1 - v.2) * z.im)) := by
  intro h E χ v Y φ
  have h2 := field_edgeGuide (w := w) (η := η) (s := s) (z := z) hf hℓ hσ hμ hS hS0 hN ht
  have hθ := hf.contDiff_re hℓ
  set θ : ℝ → ℝ := fun s => (f (s, 0)).re
  set β := neckAngle S μ d θ
  set X' : ℝ × ℝ → ℝ := fun y => neckFade d y.2 * θ y.1
  set Y' : ℝ × ℝ → ℝ := fun y => σ * deriv θ y.1 * (μ ^ 3 * neckArea S d y.2)
  have hβ : ContDiffAt ℝ ∞ β (s, (D - t) / μ) :=
    contDiffAt_neckAngle hS (hS0 _).ne' hθ (hN s t ht).ne'
  have e1 := contDiff_neckFade d
  have e2 := contDiff_neckArea hS d
  have e3 : ContDiff ℝ ∞ (deriv θ) := (contDiff_infty_iff_deriv.1 hθ).2
  have hX : ContDiff ℝ ∞ X' := by fun_prop
  have hY : ContDiff ℝ ∞ Y' := by fun_prop
  have h3 := curlField_smul (χ := neckFactor η h) (x := (s, z, t))
    ((contDiffAt_neckFactor hμ.ne' hη.ne' hS (hS0 _).ne').differentiableAt (by simp))
    ((contDiffAt_neckForm (w := w) hμ.ne' hS (hS0 _).ne' hβ hX.contDiffAt
      hY.contDiffAt).differentiableAt (by simp))
  rw [curlField_neckForm hw hμ.ne' hS (hS0 _).ne' hβ hX.contDiffAt hY.contDiffAt,
    show curlField _ _ = _ from h2.symm, sub_eq_iff_eq_add] at h3
  have h4 : E.curve (s, t) = ⟨X' (s, (D - t) / μ), Y' (s, (D - t) / μ)⟩ :=
    edgeCurve_eq hμ ht.1.le ht.2.le
  have h5 := vector_edgeGuide w hf hℓ hσ hμ ht hS (hS0 _) (hN s t ht)
  have h6 : v.1.re = -Real.sin (β (s, (D - t) / μ)) / (μ * S ((D - t) / μ)) ∧
      v.2 = Real.cos (β (s, (D - t) / μ)) := by
    simp only [v, E, h]
    rw [h5]
    exact ⟨ofReal_re _, rfl⟩
  rw [h3, hk, hk, hk, h6.1, h6.2, hT]
  simp only [Y, φ, h4, neckForm, shearForm, neckField]
  refine Prod.ext (Complex.ext ?_ ?_) ?_
  · simp [χ]
  · simp [χ]
  · simp [χ]
    ring

/-- The function that falls from the pages to the handle is small in the neck. -/
private theorem collarWeight_bounds (B : ℝ) (hμ : 0 < μ) (hS : ContDiff ℝ ∞ S)
    (hS1 : ∀ r ≤ d, S r = 1) (ht : t ∈ Ioo μ D) (htD : D - μ * d < t) :
    let q := collarWeight B μ d D (neckHeight S μ D)
    DifferentiableAt ℝ q t ∧ |q t| ≤ |B| * d * μ ^ 3 ∧ |deriv q t| ≤ |B| * μ ^ 2 := by
  intro q
  let h := neckHeight S μ D
  have hh : Continuous h := (contDiff_neckHeight hS).continuous
  have hc : Continuous fun r => neckCut μ d D r * collarHeight μ h r := by
    have h1 : Continuous (neckCut μ d D) := contDiff_neckCut.continuous
    have h2 : Continuous Real.smoothTransition := Real.smoothTransition.continuous
    unfold collarHeight
    fun_prop
  have h1 (r : ℝ) (hr : t ≤ r) : |neckCut μ d D r * collarHeight μ h r| ≤ μ ^ 2 := by
    have h2 : h r = μ ^ 2 := by
      simp only [h, neckHeight]
      rw [hS1 _ ((div_le_iff₀ hμ).2 (by linarith)), one_pow, mul_one]
    rw [collarHeight_eq h hμ (by linarith [ht.1]), h2]
    refine (mul_bound (abs_neckCut_le r) (abs_of_pos (pow_pos hμ 2)).le).trans_eq (one_mul _)
  have h2 := (intervalIntegral.integral_hasDerivAt_left (hc.intervalIntegrable t D)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).const_mul B
  refine ⟨h2.differentiableAt, ?_, ?_⟩
  · have h3 := intervalIntegral.norm_integral_le_of_norm_le_const (a := t) (b := D) (C := μ ^ 2)
      (f := fun r => neckCut μ d D r * collarHeight μ h r)
      fun r hr => h1 r (uIoc_of_le ht.2.le ▸ hr).1.le
    have h4 : |D - t| ≤ μ * d := by
      rw [abs_of_pos (sub_pos.2 ht.2)]
      linarith
    refine (mul_bound (le_refl |B|) (h3.trans (mul_le_mul_of_nonneg_left h4
      (sq_nonneg μ)))).trans_eq ?_
    ring
  · rw [show deriv q t = _ from h2.deriv, mul_neg, abs_neg]
    exact mul_bound (le_refl |B|) (h1 t le_rfl)

/-- Far from the curve the one-form is far from zero. -/
private theorem relative_bounds {M χ l y Y : ℝ} (hμ : 0 < μ) (hη : 0 < η) (hMμ : M * μ ≤ η / 8)
    (hχ : χ ∈ Icc 0 1) (hl : 1 / 2 ≤ l) (hl' : l ≤ 1) (hy : |y| ∈ Icc (η * μ ^ 2 / 2) (η * μ ^ 2))
    (hY : |Y| ≤ M * μ ^ 3) :
    (η * μ ^ 2 / 8) ^ 2 ≤ (y - χ * (y - l * (y - Y))) ^ 2 ∧
      (y - χ * (y - l * (y - Y))) ^ 2 ≤ (2 * (η * μ ^ 2)) ^ 2 := by
  have h1 : |Y| ≤ η * μ ^ 2 / 8 := by
    refine hY.trans ?_
    calc _ = M * μ * μ ^ 2 := by ring
      _ ≤ η / 8 * μ ^ 2 := by gcongr
      _ = _ := by ring
  have h2 : 0 ≤ 1 - χ * (1 - l) ∧ 1 / 2 ≤ 1 - χ * (1 - l) ∧ 1 - χ * (1 - l) ≤ 1 := by
    have h3 := mul_nonneg hχ.1 (sub_nonneg.2 hl')
    have h4 := mul_le_mul_of_nonneg_right hχ.2 (sub_nonneg.2 hl')
    refine ⟨by linarith, by linarith, by linarith⟩
  have h3 : |χ * l * Y| ≤ η * μ ^ 2 / 8 := by
    refine (mul_bound (A := 1) ?_ h1).trans_eq (one_mul _)
    rw [abs_of_nonneg (mul_nonneg hχ.1 (by linarith))]
    exact mul_le_one₀ hχ.2 (by linarith) hl'
  have h4 : y - χ * (y - l * (y - Y)) = (1 - χ * (1 - l)) * y - χ * l * Y := by ring
  have h5 : |(1 - χ * (1 - l)) * y| = (1 - χ * (1 - l)) * |y| := by rw [abs_mul, abs_of_nonneg h2.1]
  have h6 := mul_le_mul_of_nonneg_right h2.2.1 (abs_nonneg y)
  have h7 := mul_le_mul_of_nonneg_right h2.2.2 (abs_nonneg y)
  have h8 : 0 < η * μ ^ 2 := by positivity
  rw [h4]
  constructor
  · refine sq_le_sq.2 ?_
    rw [abs_of_pos (by positivity)]
    refine le_trans ?_ (abs_sub_abs_le_abs_sub _ _)
    rw [h5]
    linarith [hy.1]
  · refine sq_le_sq.2 ?_
    rw [abs_of_pos (show 0 < 2 * (η * μ ^ 2) by positivity)]
    refine (abs_sub _ _).trans ?_
    rw [h5]
    linarith [hy.2]

/-- The growth of the one-form, compared with its distance from zero. -/
private theorem mul_sq_bounds {C₀ K η μ P y : ℝ} (hμ : 0 < μ) (hη : 0 < η)
    (hη' : η ≤ 1 / (2 * (|C₀| + 1))) (hP : 0 ≤ P) (hP0 : 1024 * K / η ^ 2 ≤ μ * μ ^ 2 * P)
    (hP1 : μ ^ 2 * μ ^ 2 * P ≤ C₀) (hy : (η * μ ^ 2 / 8) ^ 2 ≤ y ^ 2)
    (hy' : y ^ 2 ≤ (2 * (η * μ ^ 2)) ^ 2) : 16 * (K * μ) ≤ P * y ^ 2 ∧ P * y ^ 2 ≤ 1 := by
  constructor
  · calc _ = 1024 * K / η ^ 2 * (η ^ 2 * μ / 64) := by
          field_simp
          ring
      _ ≤ μ * μ ^ 2 * P * (η ^ 2 * μ / 64) := mul_le_mul_of_nonneg_right hP0 (by positivity)
      _ = P * (η * μ ^ 2 / 8) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hy hP
  · have h4 : 2 * η * (|C₀| + 1) ≤ 1 := by
      have h5 := (le_div_iff₀ (by positivity)).1 hη'
      linarith
    have h5 : (2 * η) ^ 2 * |C₀| ≤ 1 := by
      refine le_trans ?_ (pow_le_one₀ (by positivity) h4 (n := 2))
      rw [mul_pow (2 * η)]
      exact mul_le_mul_of_nonneg_left (by nlinarith [abs_nonneg C₀]) (sq_nonneg _)
    calc _ ≤ P * (2 * (η * μ ^ 2)) ^ 2 := mul_le_mul_of_nonneg_left hy' hP
      _ = (2 * η) ^ 2 * (μ ^ 2 * μ ^ 2 * P) := by ring
      _ ≤ (2 * η) ^ 2 * |C₀| := by
          gcongr
          exact hP1.trans (le_abs_self C₀)
      _ ≤ 1 := h5

/-- The curve in the neck, and the vector that follows it. -/
private theorem IsSqueeze.exists_neck_curve_le {w δ σ κ ℓ : ℝ} {S : Type*} [TopologicalSpace S]
    [ChartedSpace ℂ S] {P : ℂ → S} {ν : ℂ × ℝ → ℂ} (hν : IsSqueeze w δ P ν)
    (hP : ∀ z : ℂ, |z.im| < δ → Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P z)) (hw : 0 < w)
    (hδ : 0 < δ) (hσ : σ = 1 ∨ σ = -1) (hκ : 0 < κ) (hℓ : 0 < ℓ) (C : ℕ → ℝ) {d : ℝ} (hd : 2 < d)
    (H : Handle w d) :
    ∃ M ≥ 1, ∀ᶠ μ in 𝓝[>] 0, ∀ D f, IsEdge σ κ ℓ C ν f → IsNeck H μ D ν →
      let E := edgeGuide w σ μ d D ν (neckHeight H.stretch μ D) f
      ∀ s, ∀ t ∈ Ioo (D - μ * d) D,
        let a := fderiv ℝ E.curve (s, t) (1, 0)
        let b := fderiv ℝ E.curve (s, t) (0, 1)
        ContDiffAt ℝ 2 E.curve (s, t) ∧ |(E.curve (s, t)).im| ≤ M * μ ^ 3 ∧ |a.re| ≤ M ∧
          |a.im| ≤ M * μ ^ 3 ∧ |b.re| ≤ M / μ ∧ |b.im| ≤ M * μ ^ 2 ∧
            |(E.vector (s, t)).2 * b.re - (E.vector (s, t)).1.re| ≤ M * μ := by
  obtain ⟨K, h1⟩ := hν.exists_edgeCurve_le hw hδ hP hσ hκ hℓ C hd H
  set M := 1 + |K| + |C 1|
  have hM : 1 ≤ M := by linarith [abs_nonneg K, abs_nonneg (C 1)]
  have hKM : K ≤ M := by linarith [le_abs_self K, abs_nonneg (C 1)]
  have hM3 : M ≤ 6 * M ^ 3 := by
    have h2 : M ≤ M ^ 3 := by simpa using pow_le_pow_right₀ hM (show 1 ≤ 3 by norm_num)
    linarith
  refine ⟨6 * M ^ 3, by linarith, ?_⟩
  filter_upwards [h1, Ioc_mem_nhdsGT one_pos, eventually_le_of_continuous
    (g := fun μ => 4 * (M ^ 2 * μ ^ 2)) (ε := 1) (by fun_prop) (by simp)] with μ h1 hμ hμM D f hf hN
  intro E s t ht a b
  have hμ0 := hμ.1
  have ht' : t ∈ Ioo μ D := ⟨by linarith [hN.le, ht.1], ht.2⟩
  obtain ⟨g1, -, -, g2⟩ := h1 D f hf hN
  obtain ⟨g3, g4, g5⟩ := g2 s t ⟨(hμ0.trans ht'.1).le, ht'.2⟩
  rw [if_neg ht.1.not_ge] at g5
  have hh : neckHeight H.stretch μ D t = μ ^ 2 := by
    rw [neckHeight, H.stretch_eq_one _ ((div_le_iff₀ hμ0).2 (by linarith [ht.1])), one_pow, mul_one]
  rw [hh] at g3
  have hY : |(E.curve (s, t)).im| + |a.im| ≤ M * μ ^ 3 := by
    refine g3.trans ?_
    rw [mul_assoc, ← pow_succ']
    exact mul_le_mul_of_nonneg_right hKM (by positivity)
  have hY1 := (le_add_of_nonneg_right (abs_nonneg _)).trans hY
  have hY2 := (le_add_of_nonneg_left (abs_nonneg _)).trans hY
  have ha : |a.re| ≤ M := by
    refine (abs_re_le_norm a).trans ((le_add_of_nonneg_right (norm_nonneg _)).trans (g4.trans ?_))
    refine (mul_le_mul_of_nonneg_right (le_abs_self K) (Real.exp_pos _).le).trans
      ((mul_le_of_le_one_right (abs_nonneg K) (Real.exp_le_one_iff.2 ?_)).trans ?_)
    · nlinarith [abs_nonneg s]
    · linarith [abs_nonneg (C 1)]
  have hb : |b.re| ≤ M / μ := (abs_re_le_norm b).trans ((le_add_of_nonneg_right
    (norm_nonneg _)).trans (g5.trans (by gcongr)))
  have hb' : |b.im| ≤ M * μ ^ 2 := by
    have h2 := (hf.fderiv_edgeCurve (d := d) (h := neckHeight H.stretch μ D) hℓ hμ0
      (contDiff_neckHeight H.contDiff_stretch).continuous (x := (s, t)) ht').2
    have h3 : b.im = -(σ * neckHeight H.stretch μ D t *
        (neckCut μ d D t * deriv (fun s => (f (s, 0)).re) s)) := by
      rw [show b = _ from h2]
      simp
    have h4 : |deriv (fun s => (f (s, 0)).re) s| ≤ M := by
      have h4 := hf.abs_iteratedDeriv_le hκ hℓ 1 s
      rw [iteratedDeriv_one] at h4
      linarith [abs_nonneg K]
    have h5 : |σ| ≤ 1 := by rcases hσ with rfl | rfl <;> simp
    rw [h3, hh, abs_neg]
    refine (mul_bound (mul_bound h5 (abs_sq μ).le) (mul_bound (abs_neckCut_le t) h4)).trans_eq ?_
    ring
  have hE : |E.sign| ≤ 1 := by rcases hσ with rfl | rfl <;> simp [E, edgeGuide]
  refine ⟨(g1.contDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, by
    linarith [ht'.1], ht.2⟩)).of_le (by norm_cast), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hY1.trans (by gcongr)
  · exact ha.trans hM3
  · exact hY2.trans (by gcongr)
  · exact hb.trans (by gcongr)
  · exact hb'.trans (by gcongr)
  · refine abs_vector_sub_le hE hμ hM hμM ?_ ha hY2 hb hb'
    rw [← hh]
    exact if_neg ht'.1.not_gt

/-- The one-form is positive far from the curve, in the neck. -/
theorem IsSqueeze.exists_isPositiveForm_far_neck {w δ σ κ ℓ : ℝ} {S : Type*} [TopologicalSpace S]
    [ChartedSpace ℂ S] {P : ℂ → S} {ν : ℂ × ℝ → ℂ} (hν : IsSqueeze w δ P ν)
    (hP : ∀ z : ℂ, |z.im| < δ → Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P z)) (hw : 0 < w)
    (hδ : 0 < δ) (hσ : σ = 1 ∨ σ = -1) (hκ : 0 < κ) (hℓ : 0 < ℓ) (C : ℕ → ℝ) (C₀ : ℝ) :
    ∃ d₀, ∀ d ≥ d₀, ∀ H : Handle w d, ∀ B : ℝ, ∃ η₁ > 0, ∀ η ∈ Ioc 0 η₁, ∃ C₁ ℓ₁ : ℝ, 0 < ℓ₁ ∧
      ∀ᶠ μ in 𝓝[>] 0, ∀ D f, IsEdge σ κ ℓ C ν f → IsNeck H μ D ν →
        let h := neckHeight H.stretch μ D
        let E := edgeGuide w σ μ d D ν h f
        ∀ p s t z, t ∈ Ioo (D - μ * d) (D - μ) →
          |z.im| ∈ Icc (η * collarHeight μ h t / 2) (η * collarHeight μ h t) →
          IsSteepAt C₀ C₁ η μ E.turn h p t →
            let A := E.edgeRelativeForm B η μ d D h p
            ∃ m > 0, deriv p t * (z.im - (A (s, z, t)).1.1) ^ 2 / 32 ≤ m ∧
              IsPositiveForm σ m (E.turn (z, t)) (E.field η μ h (s, z, t)) A (s, z, t) := by
  obtain ⟨B₁, hB1, hB, -⟩ := exists_jetLE_neckFade
  set c := ∑ k ∈ Finset.range 5, |C k| with hc'
  have hc : 0 ≤ c := Finset.sum_nonneg fun k _ => abs_nonneg _
  obtain ⟨d₀, hd₀, h0⟩ := hν.exists_neck_bounds hδ hσ hc (B := 64 * (2 + 16 * B₁)) (by positivity)
  refine ⟨d₀, fun d hd H B => ?_⟩
  have hd3 : 3 ≤ d := hd₀.trans hd
  obtain ⟨K₁, hK₁, h1⟩ := h0 d hd H
  obtain ⟨M₀, hM₀, h2⟩ := hν.exists_neck_curve_le hP hw hδ hσ hκ hℓ C (by linarith : 2 < d) H
  refine ⟨min 1 (1 / (2 * (|C₀| + 1))), by positivity, fun η hη => ?_⟩
  have hη0 : 0 < η := hη.1
  obtain ⟨M, hM, hM1, hM2, hM3, hM4, hM5⟩ : ∃ M, M₀ ≤ M ∧ 8 * B₁ / η ≤ M ∧ |w / (2 * π)| ≤ M ∧
      |2 * π / w| ≤ M ∧ |B| * d ≤ M ∧ |B| ≤ M := by
    have e1 : 0 ≤ 8 * B₁ / η := by positivity
    have e2 : 0 ≤ |B| * d := by positivity
    have e3 := abs_nonneg (w / (2 * π))
    have e4 := abs_nonneg (2 * π / w)
    have e5 := abs_nonneg B
    exact ⟨M₀ + 8 * B₁ / η + |w / (2 * π)| + |2 * π / w| + |B| * d + |B|, by linarith, by linarith,
      by linarith, by linarith, by linarith, by linarith⟩
  refine ⟨1024 * (24 * M ^ 4) / η ^ 2, 1, one_pos, ?_⟩
  filter_upwards [h1, h2, Ioc_mem_nhdsGT one_pos,
    eventually_le_of_continuous (g := fun μ => 256 * (24 * M ^ 4 * μ)) (ε := 1) (by fun_prop)
      (by simp),
    eventually_le_of_continuous (g := fun μ => M * μ) (ε := η / 8) (by fun_prop) (by simpa),
    eventually_le_of_continuous (g := fun μ => K₁ * (1 + w) * μ) (ε := η) (by fun_prop)
      (by simpa)] with μ h1 h2 hμ hμ1 hμ2 hμ3 D f hf hN
  intro h E p s t z ht hz hp A
  have hμ0 := hμ.1
  have ht' : t ∈ Ioo μ D := ⟨by linarith [hN.le, ht.1], by linarith [ht.2]⟩
  have hS := H.contDiff_stretch
  have hS0 := H.stretch_pos
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hr : (D - t) / μ ≤ d := (div_le_iff₀ hμ0).2 (by linarith [ht.1])
  have hS1 : H.stretch ((D - t) / μ) = 1 := H.stretch_eq_one _ hr
  have hh : h t = μ ^ 2 := by
    simp only [h, neckHeight]
    rw [hS1, one_pow, mul_one]
  rw [collarHeight_eq h hμ0 (by linarith [ht'.1]), hh] at hz
  have hθ := hf.contDiff_re hℓ
  have hθc (k : ℕ) (hk : k ≤ 4) (s : ℝ) : |iteratedDeriv k (fun s => (f (s, 0)).re) s| ≤ c :=
    (hf.abs_iteratedDeriv_le hκ hℓ k s).trans (Finset.single_le_sum (f := fun k => |C k|)
      (fun k _ => abs_nonneg _) (Finset.mem_range.2 (by omega)))
  have h3 := h1 D hN _ hθ hθc
  obtain ⟨-, -, n2, n3, b, hb, hβ, n4, -⟩ := h3 s t ht'
  have hN' (s t : ℝ) (ht : t ∈ Ioo μ D) := (h3 s t ht).1
  obtain ⟨v1, v2, v3, v4, v5, v6⟩ :=
    vector_edgeGuide_bounds (w := w) hf hℓ hσ2 hμ0 hS hS0 hN' ht' hb hβ
  obtain ⟨k, hk, hk'⟩ := exists_fderiv_neckFactor (s := s) hB hμ0 hη0 hS H.stretch_eq_one ht.1 hz.2
  have hV := field_edgeGuide_eq (w := w) hf hℓ hσ2 hw.ne' hμ0 hη0 hS hS0 hN' ht' hk' v6
  -- the field is near the lines
  have hη1 : η ≤ 1 := hη.2.trans (min_le_left _ _)
  have hfield := field_edgeGuide (w := w) (η := η) (s := s) (z := z) hf hℓ hσ2 hμ0 hS hS0 hN' ht'
  have hV' : stripNorm (μ ^ 2) (E.field η μ h (s, z, t) - (0, 1)) ≤ 1 / 64 := by
    have h5 : (μ * H.stretch ((D - t) / μ)) ^ 2 = μ ^ 2 := by rw [hS1, mul_one]
    have h6 := n3.2
    rw [h5] at h6
    have h4 := stripNorm_curlField_neckForm_le (s := s) (z := z) hB hw.ne' hμ0 ⟨hη0, hη1⟩ hS
      (hS0 _) hβ hb n2.1 n3.1 (by
        rw [h5, abs_of_pos hw]
        refine (mul_le_mul_of_nonneg_right h6 (by positivity)).trans ?_
        rw [show K₁ * μ * μ ^ 2 * (1 + w) = K₁ * (1 + w) * μ * μ ^ 2 by ring]
        exact mul_le_mul_of_nonneg_right hμ3 (sq_nonneg μ)) (by rw [h5]; exact hz.2)
    rw [h5] at h4
    refine (le_of_eq (congrArg (fun v => stripNorm (μ ^ 2) (v - (0, 1))) hfield)).trans
      (h4.trans ?_)
    linarith
  rw [stripNorm, Real.sqrt_sq hμ0.le] at hV'
  simp only [Prod.fst_sub, sub_zero, Prod.snd_sub] at hV'
  have hV1 : 0 ≤ μ * |(E.field η μ h (s, z, t)).1.re| := by positivity
  have hV2 : 0 ≤ |(E.field η μ h (s, z, t)).1.im| / μ := by positivity
  have hV3 := abs_nonneg ((E.field η μ h (s, z, t)).2 - 1)
  -- the one-form
  obtain ⟨g0, g1, g2, g3, g4, g5, g6⟩ := h2 D f hf hN s t ⟨ht.1, ht'.2⟩
  obtain ⟨q1, q2, q3⟩ := collarWeight_bounds B hμ0 hS H.stretch_eq_one ht' ht.1
  have hcut : neckFactor η (collarHeight μ h) =ᶠ[𝓝 (s, z, t)] neckFactor η h := by
    have h4 : Continuous fun x : ℝ × ℂ × ℝ => x.2.2 := by fun_prop
    filter_upwards [h4.continuousAt.eventually (Ioi_mem_nhds ht'.1)] with x hx
    rw [neckFactor, neckFactor, collarHeight_eq h hμ0 (by linarith [show μ < x.2.2 from hx])]
  have hA : (A (s, z, t)).1.1 = neckFactor η h (s, z, t) * (z.im - (E.vector (s, t)).2 *
      (z.im - (E.curve (s, t)).im)) := by
    rw [← hcut.eq_of_nhds]
    simp only [A, Guide.edgeRelativeForm, Guide.relativeForm, neckFactor, sub_im]
    ring
  obtain ⟨y1, y2⟩ := relative_bounds (M := M) (χ := neckFactor η h (s, z, t)) hμ0 hη0 hμ2
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩ v2 v3 hz
    (g1.trans (by gcongr))
  rw [← hA] at y1 y2
  set y := z.im - (A (s, z, t)).1.1
  have hP0 := hp.le_mul (by linarith [ht'.1])
  have hP1 := hp.mul_le (by linarith [ht'.1])
  have hP2 := hp.mul_sq_le z (by rw [collarHeight_eq h hμ0 (by linarith [ht'.1]), hh]; exact hz.2)
  have hturn : E.turn (z, t) = (μ ^ 2 : ℝ) * I := by
    rw [← hh]
    exact if_neg ht'.1.not_gt
  rw [hh] at hP0 hP1
  rw [hturn, im_ofReal_mul, I_im, mul_one] at hP2
  have hP3 : 0 ≤ deriv p t := le_trans (by positivity) hP2
  obtain ⟨hP4, hP5⟩ := mul_sq_bounds hμ0 hη0 (hη.2.trans (min_le_right _ _)) hP3 hP0 hP1 y1 y2
  have hM' : 1 ≤ M := hM₀.trans hM
  have hP6 : 0 < deriv p t * y ^ 2 := lt_of_lt_of_le (by positivity) hP4
  refine ⟨49 / 64 * (deriv p t * y ^ 2) / 16, by positivity, by linarith, ?_⟩
  rw [hturn]
  refine isPositiveForm_relativeForm (E := E) (h := collarHeight μ h) (M := M) (k := k) (η := η)
    (p := p) (q := collarWeight B μ d D h) (V := E.field η μ h (s, z, t)) (z := z) (s := s) (t := t)
    hσ2 hμ hM' hμ1 g0 v1 hp.1 q1 ?_ ?_ (hk.trans (div_le_div_of_nonneg_right hM1 (sq_nonneg μ)))
      (hz.2.trans (mul_le_of_le_one_left (sq_nonneg μ) hη1)) (g1.trans ?_) (g2.trans hM)
        (g3.trans ?_) (g4.trans ?_) (g5.trans ?_) (abs_le.2 ⟨by linarith, v3⟩) (g6.trans ?_)
          (v4.trans hM') (v5.trans ?_) hM2 hM3 (q2.trans ?_) (q3.trans ?_) ?_ ?_ ?_ ?_ hP2 hP4 hP5
  · exact ((contDiffAt_neckFactor hμ0.ne' hη0.ne' hS (hS0 _).ne').differentiableAt
      (by simp)).congr_of_eventuallyEq hcut
  · exact fun v => (congrArg (fun L : ℝ × ℂ × ℝ →L[ℝ] ℝ => L v) hcut.fderiv_eq).trans (hk' v)
  · exact mul_le_mul_of_nonneg_right hM (by positivity)
  · exact mul_le_mul_of_nonneg_right hM (by positivity)
  · exact div_le_div_of_nonneg_right hM hμ0.le
  · exact mul_le_mul_of_nonneg_right hM (sq_nonneg μ)
  · exact mul_le_mul_of_nonneg_right hM hμ0.le
  · exact div_le_div_of_nonneg_right hM' hμ0.le
  · exact mul_le_mul_of_nonneg_right hM4 (by positivity)
  · exact mul_le_mul_of_nonneg_right hM5 (sq_nonneg μ)
  · rw [hcut.eq_of_nhds]
    exact hV
  · linarith
  · rw [← sub_nonneg] at hV2
    have h4 : |(E.field η μ h (s, z, t)).1.im| / μ ≤ 1 / 64 := by linarith
    rw [div_le_iff₀ hμ0] at h4
    linarith
  · linarith

end SeibergWitten.HeegaardPlug
