/-
Phases of functions without zeros.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Bundle.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Phases

A smooth function without zeros on a bidisc around a ray that has a phase relative to the second
coordinate away from the ray has one up to the ray: the phase continues along the radii.

## Main results

* `SeibergWitten.FlatRay.exists_eq_mul_exp`: functions without zeros on paths.
* `SeibergWitten.FlatRay.exists_phase_of_ne_zero`: phases continue.
-/

open Complex FurtherTheory.Faithful Metric Set
open scoped ContDiff

noncomputable section

namespace SeibergWitten.FlatRay

/-- The exponential of the integral of the logarithmic derivative of a path without zeros. -/
private theorem eq_mul_exp_integral {W W' : ℝ → ℂ} (hW : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt W (W' t) t)
    (hc : ContinuousOn W' (Icc 0 1)) (h0 : ∀ t ∈ Icc (0 : ℝ) 1, W t ≠ 0) :
    W 1 = W 0 * exp (∫ t in (0 : ℝ)..1, W' t / W t) := by
  have h1 : ContinuousOn (fun t => W' t / W t) (Icc 0 1) :=
    hc.div (fun t ht => (hW t ht).continuousAt.continuousWithinAt) h0
  have h2 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivWithinAt
      (fun t => W t * exp (-∫ s in (0 : ℝ)..t, W' s / W s)) 0 (Icc 0 1) t := by
    have : Fact (t ∈ Icc (0 : ℝ) 1) := ⟨ht⟩
    have h3 := intervalIntegral.integral_hasDerivWithinAt_right (s := Icc 0 1) (t := Icc 0 1)
      ((h1.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
      (h1.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (h1 t ht)
    refine ((hW t ht).hasDerivWithinAt.mul (HasDerivWithinAt.cexp h3.fun_neg)).congr_deriv ?_
    have := h0 t ht
    field_simp
    ring
  have h3 := constant_of_derivWithin_zero (fun t ht => (h2 t ht).differentiableWithinAt)
    (fun t ht => (h2 t (Ico_subset_Icc_self ht)).derivWithin
      (uniqueDiffOn_Icc zero_lt_one t (Ico_subset_Icc_self ht))) 1 (right_mem_Icc.2 zero_le_one)
  simp only [intervalIntegral.integral_same, neg_zero, exp_zero, mul_one, exp_neg] at h3
  rw [← h3, inv_mul_cancel_right₀ (exp_ne_zero _)]

/-- **A function without zeros on paths** changes along them by a factor with a smooth
logarithm. -/
theorem exists_eq_mul_exp {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : E × ℝ → ℂ) :
    ∃ J : E → ℂ, ∀ p, (∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ F (p, t)) →
      (∀ t ∈ Icc (0 : ℝ) 1, F (p, t) ≠ 0) →
        ContDiffAt ℝ ∞ J p ∧ F (p, 1) = F (p, 0) * exp (J p) := by
  refine ⟨fun p => ∫ t in (0 : ℝ)..1, fderiv ℝ F (p, t) (0, 1) / F (p, t), fun p hF h0 =>
    ⟨contDiffAt_integral (f := fun x => fderiv ℝ F x (0, 1) / F x) fun t ht => ?_,
      eq_mul_exp_integral (W := fun t => F (p, t)) (fun t ht => ?_) (fun t ht => ?_) h0⟩⟩
  · simp only [div_eq_mul_inv]
    exact (contDiffAt_fderiv_apply (hF t ht) _).mul ((hF t ht).inv (h0 t ht))
  · exact ((hF t ht).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t p).prodMk (hasDerivAt_id t))
  · exact ((contDiffAt_fderiv_apply (hF t ht) (0, 1)).continuousAt.comp
      (f := fun t : ℝ => (p, t)) (by fun_prop)).continuousWithinAt

/-- **Phases** continue towards the ray as long as there are no zeros. -/
theorem exists_phase_of_ne_zero {f : ℂ × ℂ → ℂ} {ξ : ℂ × ℂ → ℝ} {b : ℂ} {r r₀ r₁ r₂ : ℝ}
    (h0 : 0 ≤ r₀) (h01 : r₀ ≤ r₁) (h12 : r₁ < r₂)
    (hf : ContDiffOn ℝ ∞ f {p ∈ ball b r ×ˢ ball 0 r₂ | r₀ < ‖p.2‖})
    (hf0 : ∀ p ∈ ball b r ×ˢ ball (0 : ℂ) r₂, r₀ < ‖p.2‖ → f p ≠ 0)
    (hξ : ContDiffOn ℝ ∞ ξ {p ∈ ball b r ×ˢ ball 0 r₂ | r₁ < ‖p.2‖})
    (h : ∀ p ∈ ball b r ×ˢ ball (0 : ℂ) r₂, r₁ < ‖p.2‖ →
      f p * ‖p.2‖ = ‖f p‖ * p.2 * exp (I * ξ p)) :
    ∃ ξ' : ℂ × ℂ → ℝ, ContDiffOn ℝ ∞ ξ' {p ∈ ball b r ×ˢ ball 0 r₂ | r₀ < ‖p.2‖} ∧
      ∀ p ∈ ball b r ×ˢ ball (0 : ℂ) r₂, r₀ < ‖p.2‖ →
        f p * ‖p.2‖ = ‖f p‖ * p.2 * exp (I * ξ' p) := by
  obtain ⟨r₃, h13, h32⟩ := exists_between h12
  have h3 : 0 < r₃ := by linarith
  have hS (ρ : ℝ) : IsOpen {p ∈ ball b r ×ˢ ball (0 : ℂ) r₂ | ρ < ‖p.2‖} :=
    (isOpen_ball.prod isOpen_ball).inter (isOpen_lt continuous_const continuous_snd.norm)
  -- the radii
  set q : (ℂ × ℂ) × ℝ → ℂ × ℂ := fun x => (x.1.1, (1 + x.2 * (r₃ / ‖x.1.2‖ - 1)) • x.1.2) with hq
  have hqn (p : ℂ × ℂ) (hp : r₀ < ‖p.2‖) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ‖(q (p, t)).2‖ = (1 - t) * ‖p.2‖ + t * r₃ := by
    have hp0 : 0 < ‖p.2‖ := h0.trans_lt hp
    have h1 : (1 + t * (r₃ / ‖p.2‖ - 1)) * ‖p.2‖ = (1 - t) * ‖p.2‖ + t * r₃ := by
      field_simp
      ring
    have h2 : 0 ≤ 1 + t * (r₃ / ‖p.2‖ - 1) := by
      have := mul_nonneg ht.1 (div_pos h3 hp0).le
      linarith [ht.2]
    rw [← h1, hq, norm_smul, Real.norm_of_nonneg h2]
  have hqS (p : ℂ × ℂ) (hp : p ∈ ball b r ×ˢ ball (0 : ℂ) r₂) (hp' : r₀ < ‖p.2‖) (t : ℝ)
      (ht : t ∈ Icc (0 : ℝ) 1) : q (p, t) ∈ {p ∈ ball b r ×ˢ ball (0 : ℂ) r₂ | r₀ < ‖p.2‖} := by
    have h4 : (1 - t) * ‖p.2‖ + t * r₃ ∈ Ioo r₀ r₂ :=
      convex_Ioo r₀ r₂ ⟨hp', mem_ball_zero_iff.1 hp.2⟩ ⟨h01.trans_lt h13, h32⟩
        (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
    rw [← hqn p hp' t ht] at h4
    exact ⟨⟨hp.1, mem_ball_zero_iff.2 h4.2⟩, h4.1⟩
  have hq' (p : ℂ × ℂ) (hp : r₀ < ‖p.2‖) (t : ℝ) : ContDiffAt ℝ ∞ q (p, t) := by
    have hp0 : p.2 ≠ 0 := norm_pos_iff.1 (h0.trans_lt hp)
    have h4 : ContDiffAt ℝ ∞ (fun x : (ℂ × ℂ) × ℝ => ‖x.1.2‖) (p, t) :=
      ContDiffAt.norm ℝ contDiffAt_fst.snd hp0
    exact contDiffAt_fst.fst.prodMk ((contDiffAt_const.add (contDiffAt_snd.mul
      ((contDiffAt_const.div h4 (norm_ne_zero_iff.2 hp0)).sub contDiffAt_const))).smul
        contDiffAt_fst.snd)
  have hf' (p : ℂ × ℂ) (hp : p ∈ ball b r ×ˢ ball (0 : ℂ) r₂) (hp' : r₀ < ‖p.2‖) (t : ℝ)
      (ht : t ∈ Icc (0 : ℝ) 1) : ContDiffAt ℝ ∞ (f ∘ q) (p, t) :=
    (hf.contDiffAt ((hS r₀).mem_nhds (hqS p hp hp' t ht))).comp (p, t) (hq' p hp' t)
  -- the quotient of the values at both ends of the radii
  obtain ⟨J, hJ⟩ := exists_eq_mul_exp (f ∘ q)
  replace hJ (p : ℂ × ℂ) (hp : p ∈ ball b r ×ˢ ball (0 : ℂ) r₂) (hp' : r₀ < ‖p.2‖) :
      ContDiffAt ℝ ∞ J p ∧ f (q (p, 1)) = f p * exp (J p) := by
    have h4 := hJ p (hf' p hp hp') fun t ht => hf0 _ (hqS p hp hp' t ht).1 (hqS p hp hp' t ht).2
    rwa [show (f ∘ q) (p, 0) = f p by simp [hq]] at h4
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hq1 (p : ℂ × ℂ) (hp : p ∈ ball b r ×ˢ ball (0 : ℂ) r₂) (hp' : r₀ < ‖p.2‖) :
      ‖(q (p, 1)).2‖ = r₃ := by simp [hqn p hp' 1 h1]
  refine ⟨fun p => ξ (q (p, 1)) - (J p).im, fun p hp => ?_, fun p hp hp' => ?_⟩
  · have h4 : ContDiffAt ℝ ∞ ξ (q (p, 1)) := hξ.contDiffAt ((hS r₁).mem_nhds
      ⟨(hqS p hp.1 hp.2 1 h1).1, by rwa [hq1 p hp.1 hp.2]⟩)
    have h5 : ContDiffAt ℝ ∞ (fun p => q (p, 1)) p :=
      (hq' p hp.2 1).comp p (contDiffAt_id.prodMk contDiffAt_const)
    exact ((h4.comp p h5).sub
      (imCLM.contDiff.contDiffAt.comp p (hJ p hp.1 hp.2).1)).contDiffWithinAt
  · have h4 := h _ (hqS p hp hp' 1 h1).1 (by rwa [hq1 p hp hp'])
    rw [hq1 p hp hp', (hJ p hp hp').2, norm_mul, norm_exp] at h4
    have h5 : (q (p, 1)).2 = r₃ / ‖p.2‖ * p.2 := by simp [hq]
    have h6 : exp (J p) = Real.exp (J p).re * exp (I * (J p).im) := by
      rw [ofReal_exp, ← exp_add, mul_comm I, re_add_im]
    have h7 : (‖p.2‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 (h0.trans_lt hp').ne'
    have h8 : (Real.exp (J p).re : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.exp_pos _).ne'
    have h9 : (r₃ : ℂ) ≠ 0 := ofReal_ne_zero.2 h3.ne'
    rw [h5, h6, ofReal_mul] at h4
    rw [ofReal_sub, mul_sub, exp_sub]
    have h10 := exp_ne_zero (I * (J p).im)
    field_simp at h4 ⊢
    linear_combination h4

end SeibergWitten.FlatRay
