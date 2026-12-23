/-
The coefficient of a map conjugated by conformal maps.
-/
import Canon.Lemmas.MeasurableRiemannMapping.ConformalPullback
import Canon.Lemmas.MeasurableRiemannMapping.Locality
import Canon.Lemmas.Kleinian.Teichmueller.Conjugation

/-!
# Conjugation by conformal maps

If on an open set `V` the normalised map `P` is `Φ'⁻¹ ∘ H ∘ Φ`, with `Φ` conformal on `V` and `Φ'`
conformal on `P '' V`, then the coefficient of `P` on `V` is that of `H` pulled back by `Φ`.

## Main results

* `MeasurableRiemann.differentiableOn_symm`: the inverse of a conformal homeomorphism.
* `MeasurableRiemann.coefficient_eq_pullback_of_conj`: the coefficient.
-/

open Complex Filter Function MeasureTheory Set Topology
open scoped ComplexConjugate
open StableMappingClass.Moduli

noncomputable section

namespace MeasurableRiemann

variable {k : ℝ} {V : Set ℂ}

/-- The inverse of a homeomorphism holomorphic on an open set is holomorphic on the image. -/
theorem differentiableOn_symm (f : ℂ ≃ₜ ℂ) (hV : IsOpen V) (hf : DifferentiableOn ℂ f V) :
    DifferentiableOn ℂ f.symm (f '' V) := by
  rintro _ ⟨z, hz, rfl⟩
  refine (HasDerivAt.of_local_left_inverse (f := f) f.symm.continuous.continuousAt ?_
    (deriv_ne_zero_of_injOn hV hf f.injective.injOn hz)
    (Eventually.of_forall f.apply_symm_apply)).differentiableAt.differentiableWithinAt
  rw [f.symm_apply_apply]
  exact (hf.differentiableAt (hV.mem_nhds hz)).hasDerivAt

/-- **The coefficient of a conjugate by conformal maps.** -/
theorem coefficient_eq_pullback_of_conj (h₀ : 0 ≤ k) (h₁ : k < 1) {κ π p r : ℂ → ℂ}
    {H P Φ Φ' : ℂ ≃ₜ ℂ} (hκm : AEStronglyMeasurable κ volume) (hκb : ∀ᵐ z, ‖κ z‖ ≤ k)
    (hπm : AEStronglyMeasurable π volume) (hπb : ∀ᵐ z, ‖π z‖ ≤ k)
    (H0 : H 0 = 0) (H1 : H 1 = 1) (hH : HasWeakWirtinger H p fun z => κ z * p z)
    (P0 : P 0 = 0) (P1 : P 1 = 1) (hP : HasWeakWirtinger P r fun z => π z * r z)
    (hV : IsOpen V) (hΦ : DifferentiableOn ℂ Φ V) (hΦ' : DifferentiableOn ℂ Φ' (P '' V))
    (heq : ∀ w ∈ V, H (Φ w) = Φ' (P w)) :
    ∀ᵐ w, w ∈ V → π w = κ (Φ w) * (conj (deriv Φ w) / deriv Φ w) := by
  obtain ⟨ν, hν, hκν⟩ := hκm
  set ρ : ℂ → ℂ := V.indicator fun w => ν (Φ w) * (conj (deriv Φ w) / deriv Φ w) with hρ
  have hρm : AEStronglyMeasurable ρ volume :=
    (Measurable.indicator ((hν.measurable.comp Φ.continuous.measurable).mul
      (((continuous_conj.measurable).comp (measurable_deriv _)).div (measurable_deriv _)))
      hV.measurableSet).aestronglyMeasurable
  have hκΦ := ae_comp_of_injOn hV hΦ Φ.injective.injOn hκν
  have hval : ∀ᵐ w, w ∈ V → ρ w = κ (Φ w) * (conj (deriv Φ w) / deriv Φ w) := by
    filter_upwards [hκΦ] with w hw hwV
    rw [hρ, indicator_of_mem hwV, hw hwV]
  have hρb : ∀ᵐ w, ‖ρ w‖ ≤ k := by
    filter_upwards [hval, ae_comp_of_injOn hV hΦ Φ.injective.injOn hκb] with w h1 h2
    by_cases hw : w ∈ V
    · rw [h1 hw, norm_mul, norm_div, norm_conj]
      exact (mul_le_mul (h2 hw) (div_self_le_one _) (by positivity) h₀).trans_eq (mul_one k)
    · rwa [hρ, indicator_of_notMem hw, norm_zero]
  obtain ⟨K, s, K0, K1, hK⟩ := Kleinian.Teichmueller.exists_solution h₀ h₁ hρm hρb
  have hol := differentiableOn_comp_symm_of_pullback h₀ h₁ ⟨ν, hν, hκν⟩ hκb hρm hρb H0 H1 hH K0 K1
    hK hV hΦ Φ.injective.injOn hval
  have hPK : DifferentiableOn ℂ (fun w => P (K.symm w)) (K '' V) := by
    refine ((differentiableOn_symm Φ' (P.isOpenMap _ hV) hΦ').comp hol ?_).congr ?_
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨P z, mem_image_of_mem P hz, by simp only [K.symm_apply_apply, heq z hz]⟩
    · rintro _ ⟨z, hz, rfl⟩
      simp only [comp_apply, K.symm_apply_apply, heq z hz, Φ'.symm_apply_apply]
  filter_upwards [coefficient_ae_eq_of_differentiableOn h₀ h₁ hρm hρb hπm hπb K0 K1 hK P0 P1 hP hV
    hPK, hval] with w h1 h2 hw
  rw [← h1 hw, h2 hw]

end MeasurableRiemann
