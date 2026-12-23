import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue

open Set

noncomputable section

namespace TangleStacking

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A map of a real Banach space whose differential has norm at most `½` everywhere moves pairs of
points apart by at most half their distance: `x ↦ x + V x` approximates the identity on the
whole space with constant `½`. -/
theorem approximatesLinearOn_add_of_norm_fderiv_le {V : E → E} (hd : Differentiable ℝ V)
    (hD : ∀ x, ‖fderiv ℝ V x‖ ≤ 1 / 2) :
    ApproximatesLinearOn (fun x => x + V x)
      ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E) univ (1 / 2) := by
  intro x _ y _
  have h := convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ => hd z)
    (fun z _ => hD z) (mem_univ y) (mem_univ x)
  have e : x + V x - (y + V y) - ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E)
      (x - y) = V x - V y := by
    simp only [ContinuousLinearEquiv.coe_refl, ContinuousLinearMap.id_apply]
    abel
  rw [e]
  simpa using h

/-- The differential of `x ↦ x + V x` is invertible at every point when `‖DV‖ ≤ ½`: it is given
as a continuous linear equivalence whose underlying map is `id + DV a`. -/
theorem exists_equiv_id_add_fderiv [CompleteSpace E] {V : E → E}
    (hD : ∀ x, ‖fderiv ℝ V x‖ ≤ 1 / 2) (a : E) :
    ∃ e : E ≃L[ℝ] E, (e : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E + fderiv ℝ V a := by
  have hT : ‖fderiv ℝ V a‖ < 1 := (hD a).trans_lt (by norm_num)
  let u := Units.oneSub (-fderiv ℝ V a) (by rw [norm_neg]; exact hT)
  refine ⟨ContinuousLinearEquiv.unitsEquiv ℝ E u, ?_⟩
  ext v
  simp [u, sub_eq_add_neg]

/-- A smooth perturbation `x ↦ x + V x` of the identity with `‖DV‖ ≤ ½` everywhere is a
homeomorphism whose inverse is smooth. -/
theorem exists_homeomorph_add [CompleteSpace E] [Nontrivial E] {V : E → E}
    (hV : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) V)
    (hD : ∀ x, ‖fderiv ℝ V x‖ ≤ 1 / 2) :
    ∃ h : E ≃ₜ E, (∀ x, h x = x + V x) ∧
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (h.symm : E → E) := by
  have hd : Differentiable ℝ V := hV.differentiable (by simp)
  have happ := approximatesLinearOn_add_of_norm_fderiv_le hd hD
  have hN : (1 / 2 : NNReal) <
      ‖(((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E).symm : E ≃L[ℝ] E) : E →L[ℝ] E)‖₊⁻¹ := by
    have : (((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E).symm : E ≃L[ℝ] E) : E →L[ℝ] E) =
        ContinuousLinearMap.id ℝ E := rfl
    rw [this, ContinuousLinearMap.nnnorm_id, inv_one]
    exact NNReal.half_lt_self one_ne_zero
  let h := happ.toHomeomorph _ (Or.inr hN)
  have hh : ∀ x, h x = x + V x := fun x => rfl
  choose f₀ hf₀ using exists_equiv_id_add_fderiv hD
  have hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x => x + V x) := contDiff_id.add hV
  refine ⟨h, hh, h.contDiff_symm (f₀' := f₀) (fun a => ?_) hs⟩
  rw [hf₀]
  exact (hasFDerivAt_id a).add (hd a).hasFDerivAt

/-- The form in which isotopies ask for inverses: for a smooth `V` with `‖DV‖ ≤ ½` everywhere,
`x ↦ x + V x` has a smooth two-sided inverse `ψ`. -/
theorem exists_smooth_inverse_add [CompleteSpace E] [Nontrivial E] {V : E → E}
    (hV : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) V)
    (hD : ∀ x, ‖fderiv ℝ V x‖ ≤ 1 / 2) :
    ∃ ψ : E → E, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ ∧ (∀ p, ψ (p + V p) = p) ∧
      ∀ p, ψ p + V (ψ p) = p := by
  obtain ⟨h, hh, hs⟩ := exists_homeomorph_add hV hD
  refine ⟨h.symm, hs, fun p => ?_, fun p => ?_⟩
  · rw [← hh]
    exact h.symm_apply_apply p
  · rw [← hh]
    exact h.apply_symm_apply p

end TangleStacking
