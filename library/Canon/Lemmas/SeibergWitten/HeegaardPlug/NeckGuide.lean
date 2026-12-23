/-
The guides from edges to handles in the neck: their fields, and the derivatives of their vectors.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.NeckField
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RelativeForm

/-!
# The guides in the neck

Near the curve from an edge to a handle the field of a guide has a simple form in the neck. The
vector that follows the curve is given by the angle by which the lines turn.

## Main results

* `SeibergWitten.HeegaardPlug.field_edgeGuide`: the field.
* `SeibergWitten.HeegaardPlug.fderiv_vector_edgeGuide`: the derivatives of the vector.
-/

open Complex Filter Set Topology
open scoped ContDiff

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {w σ κ ℓ μ d D s t η : ℝ} {C : ℕ → ℝ} {S : ℝ → ℝ} {ν : ℂ × ℝ → ℂ} {f : ℝ × ℝ → ℂ} {z : ℂ}

/-- The curve is smooth behind the front. -/
theorem contDiffAt_edgeCurve (hf : IsEdge σ κ ℓ C ν f) (hℓ : 0 < ℓ) (hμ : 0 < μ)
    (hS : ContDiff ℝ ∞ S) (ht : t ∈ Ioo μ D) :
    ContDiffAt ℝ ∞ (edgeCurve σ μ d D (stripTurn μ ν (neckHeight S μ D)) f) (s, t) := by
  have h1 : ContDiff ℝ ∞ fun s => (f (s, 0)).re := hf.contDiff_re hℓ
  have h2 : ContDiff ℝ ∞ (deriv fun s => (f (s, 0)).re) := (contDiff_infty_iff_deriv.1 h1).2
  have h3 := contDiff_neckFade d
  have h4 := contDiff_neckArea hS d
  have h5 : ContDiff ℝ ∞ fun y : ℝ × ℝ => equivRealProdCLM.symm
      (neckFade d ((D - y.2) / μ) * (f (y.1, 0)).re,
        σ * deriv (fun s => (f (s, 0)).re) y.1 * (μ ^ 3 * neckArea S d ((D - y.2) / μ))) := by
    refine equivRealProdCLM.symm.contDiff.comp (ContDiff.prodMk (ContDiff.mul ?_ ?_) ?_)
    · fun_prop
    · exact h1.comp contDiff_fst
    · fun_prop
  refine h5.contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [continuous_snd.continuousAt.eventually (Ioo_mem_nhds ht.1 ht.2)] with y hy
  exact edgeCurve_eq hμ hy.1.le hy.2.le

/-- **The field of a guide** in the neck, near the curve. -/
theorem field_edgeGuide (hf : IsEdge σ κ ℓ C ν f) (hℓ : 0 < ℓ) (hσ : σ ^ 2 = 1) (hμ : 0 < μ)
    (hw : w ≠ 0) (hS : ContDiff ℝ ∞ S) (hS0 : ∀ r, 0 < S r)
    (hN : ∀ s, ∀ t ∈ Ioo μ D, 0 < neckRun S μ d (fun s => (f (s, 0)).re) (s, (D - t) / μ))
    (ht : t ∈ Ioo μ D) (hz : |z.im| < η * neckHeight S μ D t / 2) :
    let θ (s : ℝ) : ℝ := (f (s, 0)).re
    (edgeGuide w σ μ d D ν (neckHeight S μ D) f).field η μ (neckHeight S μ D) (s, z, t) =
      neckField w μ D S (neckAngle S μ d θ) (fun y => neckFade d y.2 * θ y.1)
        (fun y => σ * deriv θ y.1 * (μ ^ 3 * neckArea S d y.2)) (s, z, t) := by
  intro θ
  have hθ : ContDiff ℝ ∞ θ := hf.contDiff_re hℓ
  have hθ' : ContDiff ℝ ∞ (deriv θ) := (contDiff_infty_iff_deriv.1 hθ).2
  have h1 := contDiff_neckFade d
  have h2 := contDiff_neckArea hS d
  have h3 : Continuous (neckHeight S μ D) := (contDiff_neckHeight hS).continuous
  have h4 : IsOpen
      {x : ℝ × ℂ × ℝ | x.2.2 ∈ Ioo μ D ∧ |x.2.1.im| < η * neckHeight S μ D x.2.2 / 2} :=
    (isOpen_Ioo.preimage (by fun_prop : Continuous fun x : ℝ × ℂ × ℝ => x.2.2)).inter
      (isOpen_lt (continuous_im.comp (by fun_prop)).abs (by fun_prop))
  have hβ := contDiffAt_neckAngle (y := (s, (D - t) / μ)) hS (hS0 _).ne' hθ (hN s t ht).ne'
  have hX : ContDiff ℝ ∞ fun y : ℝ × ℝ => neckFade d y.2 * θ y.1 := by fun_prop
  have hY : ContDiff ℝ ∞ fun y : ℝ × ℝ => σ * deriv θ y.1 * (μ ^ 3 * neckArea S d y.2) := by
    fun_prop
  have h5 (x : ℝ × ℂ × ℝ) (hx : x.2.2 ∈ Ioo μ D) :=
    form_edgeGuide (w := w) hf hℓ hσ hμ hS hS0 hN hx
  refine (if_neg (by simp only; linarith [ht.1])).trans ?_
  refine Eq.trans ?_ (curlField_neckForm (x := (s, z, t)) hw hμ.ne' hS (hS0 _).ne' hβ
    hX.contDiffAt hY.contDiffAt)
  have h6 : (edgeGuide w σ μ d D ν (neckHeight S μ D) f).cutForm
      (fun t => η * neckHeight S μ D t / 2) =ᶠ[𝓝 (s, z, t)]
        neckForm w μ D S (neckAngle S μ d θ) (fun y => neckFade d y.2 * θ y.1)
          fun y => σ * deriv θ y.1 * (μ ^ 3 * neckArea S d y.2) := by
    filter_upwards [h4.mem_nhds ⟨ht, hz⟩] with x hx
    rw [← h5 x hx.1]
    have h7 : 0 < η * neckHeight S μ D x.2.2 / 2 := (abs_nonneg _).trans_lt hx.2
    have h8 : |x.2.1.im / (η * neckHeight S μ D x.2.2 / 2)| ≤ 1 := by
      rw [abs_div, abs_of_pos h7, div_le_one h7]
      exact hx.2.le
    rw [Guide.cutForm, Real.smoothTransition.one_of_one_le, one_smul]
    linarith [(sq_le_one_iff_abs_le_one _).2 h8]
  simp only [curlField, h6.fderiv_eq]

/-- The derivatives of the vector that follows the curve, in the neck. -/
theorem fderiv_vector_edgeGuide (w : ℝ) (hf : IsEdge σ κ ℓ C ν f) (hℓ : 0 < ℓ) (hσ : σ ^ 2 = 1)
    (hμ : 0 < μ) (hS : ContDiff ℝ ∞ S) (hS0 : ∀ r, 0 < S r)
    (hN : ∀ s, ∀ t ∈ Ioo μ D, 0 < neckRun S μ d (fun s => (f (s, 0)).re) (s, (D - t) / μ))
    (ht : t ∈ Ioo μ D) :
    let β := neckAngle S μ d (fun s => (f (s, 0)).re)
    let y : ℝ × ℝ := (s, (D - t) / μ)
    let V := (edgeGuide w σ μ d D ν (neckHeight S μ D) f).vector
    DifferentiableAt ℝ V (s, t) ∧
      (fderiv ℝ V (s, t) (1, 0)).2 = -(Real.sin (β y) * fderiv ℝ β y (1, 0)) ∧
      (fderiv ℝ V (s, t) (0, 1)).2 = Real.sin (β y) * fderiv ℝ β y (0, 1) / μ := by
  intro β y V
  have hβ : DifferentiableAt ℝ β y :=
    (contDiffAt_neckAngle hS (hS0 _).ne' (hf.contDiff_re hℓ) (hN s t ht).ne').differentiableAt
      (by simp)
  let τ (y : ℝ × ℝ) : ℝ × ℝ := (y.1, (D - y.2) / μ)
  have h1 : HasFDerivAt τ ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      ((-μ⁻¹ : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)) (s, t) := by
    refine hasFDerivAt_fst.prodMk (((hasFDerivAt_snd.const_sub D).mul_const μ⁻¹).congr_fderiv ?_)
    ext <;> simp
  have h2 := (hβ.hasFDerivAt (x := τ (s, t))).comp (s, t) h1
  have h3 : DifferentiableAt ℝ (fun y => μ * S (τ y).2) (s, t) :=
    ((hS.differentiable (by simp) _).comp (s, t) h1.differentiableAt.snd).const_mul μ
  have h4 : DifferentiableAt ℝ (fun y => -Real.sin (β (τ y)) * (μ * S (τ y).2)⁻¹) (s, t) :=
    h2.differentiableAt.sin.neg.mul (h3.inv (mul_pos hμ (hS0 (τ (s, t)).2)).ne')
  have hV : V =ᶠ[𝓝 (s, t)] fun y =>
      (((-Real.sin (β (τ y)) * (μ * S (τ y).2)⁻¹ : ℝ) : ℂ), Real.cos (β (τ y))) := by
    filter_upwards [continuous_snd.continuousAt.eventually (Ioo_mem_nhds ht.1 ht.2)] with y hy
    exact vector_edgeGuide w hf hℓ hσ hμ hy hS (hS0 _) (hN y.1 y.2 hy)
  have h5 := ((ofRealCLM.hasFDerivAt.comp (s, t) h4.hasFDerivAt).prodMk
    h2.cos).congr_of_eventuallyEq hV
  refine ⟨h5.differentiableAt, ?_, ?_⟩
  · rw [h5.fderiv]
    simp [τ, y]
  · rw [h5.fderiv]
    have h6 : ((0 : ℝ), -μ⁻¹) = (-μ⁻¹) • ((0 : ℝ), (1 : ℝ)) := by simp
    simp [τ, y, h6, -Prod.smul_mk]
    ring

end SeibergWitten.HeegaardPlug
