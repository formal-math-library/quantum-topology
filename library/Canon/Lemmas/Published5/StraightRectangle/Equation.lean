/-
Solutions of the Cauchy-Riemann equation on the strip that grow at most like a weight.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.EndCalculus
import Canon.Lemmas.FloerAnalysis.Orientation.Model.Coefficients
import Canon.Lemmas.FloerAnalysis.Orientation.Model.EndDecay
import Canon.Lemmas.FloerAnalysis.Orientation.Model.StripSolution

/-!
# The Cauchy-Riemann equation with a weight

## Main definitions

* `Published5.StraightRectangle.dbar`: the operator `∂/∂s + i ∂/∂t` on functions on the strip.
* `Published5.StraightRectangle.IsWeight`: a weight of one of the coefficients of
  `FloerAnalysis.Orientation.Coefficient`.

## Main results

* `Published5.StraightRectangle.exists_weighted_solution`: the equation has solutions, real on the
  edges, that grow less than a weight.
-/

open scoped ContDiff Pointwise Real
open Set Complex HeegaardFloer FloerAnalysis.Orientation

noncomputable section

namespace Published5.StraightRectangle

/-- The operator `∂/∂s + i ∂/∂t` on functions on the strip. -/
def dbar (f : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  fderivWithin ℝ f strip p (1, 0) + I * fderivWithin ℝ f strip p (0, 1)

theorem dbar_add {f g : ℝ × ℝ → ℂ} {p : ℝ × ℝ} (hp : p ∈ strip)
    (hf : DifferentiableWithinAt ℝ f strip p) (hg : DifferentiableWithinAt ℝ g strip p) :
    dbar (fun q => f q + g q) p = dbar f p + dbar g p := by
  simp only [dbar, fderivWithin_fun_add (uniqueDiffOn_strip p hp) hf hg, add_apply]
  ring

theorem dbar_mul {f g : ℝ × ℝ → ℂ} {p : ℝ × ℝ} (hp : p ∈ strip)
    (hf : DifferentiableWithinAt ℝ f strip p) (hg : DifferentiableWithinAt ℝ g strip p) :
    dbar (fun q => f q * g q) p = f p * dbar g p + g p * dbar f p := by
  simp only [dbar, fderivWithin_fun_mul (uniqueDiffOn_strip p hp) hf hg, add_apply, smul_apply,
    smul_eq_mul]
  ring

/-- The operator commutes with the translations along the strip. -/
theorem dbar_comp_add (f : ℝ × ℝ → ℂ) (k : ℝ) (p : ℝ × ℝ) :
    dbar (fun q => f (q + (0, k))) p = dbar f (p + (0, k)) := by
  have e : ((0 : ℝ), k) +ᵥ strip = strip := by
    ext q
    rw [mem_vadd_set_iff_neg_vadd_mem]
    simp [strip]
  rw [dbar, fderivWithin_comp_add_right, e, dbar]

/-- Smooth functions that tend to zero at both ends decay to every order. -/
theorem isRapid_of_endLimit {f : ℝ × ℝ → ℂ} (hf : ContDiffOn ℝ ∞ f strip)
    (h : ∀ σ, EndLimit f (fun _ => 0) σ) : IsRapid f := by
  have h1 : (strip.indicator fun p (_ : Fin 1) => f p) ∈ stripTargets 1 := by
    refine mem_stripTargets_of_ends (fun p hp => indicator_of_notMem hp _)
      ((contDiffOn_pi.2 fun _ => hf).congr fun p hp => indicator_of_mem hp _) fun σ => ?_
    exact (((h σ).comp_contDiff (Φ := fun z (_ : Fin 1) => z)
      (contDiff_pi.2 fun _ => contDiff_id)).congr (T₀ := 0)
        fun p hp _ => indicator_of_mem hp _).convergesAtEnd
  exact fun m => ((mem_stripTargets_iff.1 h1).2 m |>.clm_comp (ContinuousLinearMap.proj 0)).congr
    fun p hp => by simp [indicator_of_mem hp]

/-- Functions that decay to every order tend to zero at both ends. -/
theorem endLimit_of_isRapid {f : ℝ × ℝ → ℂ} (hf : IsRapid f) (σ : ℤˣ) :
    EndLimit f (fun _ => 0) σ := by
  refine endLimit_of_convergesAtEnd (R := 0) (hf.contDiffOn.mono fun p hp => hp.1) contDiffOn_const
    fun n => ?_
  obtain ⟨-, δ, hδ, C, -, hC⟩ := hf n
  exact ⟨δ, hδ, C, 0, fun p hp _ => by simpa using hC n le_rfl p hp⟩

/-- The function `w` is a *weight* of the coefficient `A`: it has no zeros and satisfies
`w' = A w`. -/
structure IsWeight (A : Coefficient) (w : ℝ → ℝ) : Prop where
  /-- It has no zeros. -/
  ne_zero (t : ℝ) : w t ≠ 0
  /-- It is smooth. -/
  contDiff : ContDiff ℝ ∞ w
  /-- Its logarithmic derivative is the coefficient. -/
  hasDerivAt (t : ℝ) : HasDerivAt w (A.toFun t * w t) t

/-- **Solutions with a weight.**  The equation has solutions, real on the edges, whose quotients by
the weight tend to zero. -/
theorem exists_weighted_solution {A : Coefficient} {w : ℝ → ℝ} (hwA : IsWeight A w)
    {g : ℝ × ℝ → ℂ} (hg : ContDiffOn ℝ ∞ g strip)
    (hge : ∀ σ, EndLimit (fun p => ((w p.2)⁻¹ : ℝ) * g p) (fun _ => 0) σ) :
    ∃ η : ℝ × ℝ → ℂ, ContDiffOn ℝ ∞ η strip ∧ (∀ t, (η (0, t)).im = 0 ∧ (η (1, t)).im = 0) ∧
      (∀ p ∈ strip, dbar η p = g p) ∧
      ∀ σ, EndLimit (fun p => ((w p.2)⁻¹ : ℝ) * η p) (fun _ => 0) σ := by
  obtain ⟨hw0, hws, hw⟩ := hwA
  have hws' : ContDiff ℝ ∞ fun p : ℝ × ℝ => ((w p.2 : ℝ) : ℂ) :=
    ofRealCLM.contDiff.comp (hws.comp contDiff_snd)
  have hwi : ContDiff ℝ ∞ fun p : ℝ × ℝ => (((w p.2)⁻¹ : ℝ) : ℂ) :=
    ofRealCLM.contDiff.comp ((hws.comp contDiff_snd).inv fun p => hw0 p.2)
  have hR : IsRapid fun p => -I * (((w p.2)⁻¹ : ℝ) * g p) :=
    (isRapid_of_endLimit (hwi.contDiffOn.mul hg) hge).const_mul (-I)
  obtain ⟨ζ, hζ, hζr, hζe⟩ := A.exists_solution hR
  refine ⟨fun p => w p.2 * ζ p, hws'.contDiffOn.mul hζ.contDiffOn, fun t => ?_, fun p hp => ?_,
    fun σ => (endLimit_of_isRapid hζ σ).congr (T₀ := 0) fun p _ _ => ?_⟩
  · simp [(hζr t).1, (hζr t).2]
  · have hu := uniqueDiffOn_strip p hp
    have h1 : HasFDerivWithinAt (fun p : ℝ × ℝ => ((w p.2 : ℝ) : ℂ))
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight ((A.toFun p.2 * w p.2 : ℝ) : ℂ)) strip p := by
      refine ((ofRealCLM.hasFDerivAt.comp p ((hw p.2).hasFDerivAt.comp p
        (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt)).congr_fderiv ?_).hasFDerivWithinAt
      ext <;> simp
    have h2 : fderivWithin ℝ (fun p => w p.2 * ζ p) strip p = _ :=
      (h1.mul (hζ.differentiableOn p hp).hasFDerivWithinAt).fderivWithin hu
    have h3 := hζe hp
    rw [modeOperator, dsWithin, dtWithin] at h3
    have hw1 : (w p.2 : ℂ) * ((w p.2)⁻¹ : ℝ) = 1 := by
      rw [← ofReal_mul, mul_inv_cancel₀ (hw0 _), ofReal_one]
    rw [dbar, h2]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.coe_snd', smul_eq_mul, zero_smul, one_smul, ofReal_mul]
    linear_combination (I * w p.2) * h3 + g p * hw1 +
      (w p.2 * fderivWithin ℝ ζ strip p (1, 0) - w p.2 * ((w p.2)⁻¹ : ℝ) * g p) * I_sq
  · rw [← mul_assoc, ← ofReal_mul, inv_mul_cancel₀ (hw0 _), ofReal_one, one_mul]

end Published5.StraightRectangle

end
