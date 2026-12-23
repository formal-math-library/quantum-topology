/-
Solutions of the Beltrami equation in another scale.
-/
import Canon.Lemmas.Kleinian.Teichmueller.Solution
import Canon.Lemmas.MeasurableRiemannMapping.CoefficientLimit
import Canon.Lemmas.MeasurableRiemannMapping.ConformalPullback

/-!
# Quasiconformal maps in another scale

If `F` is the normalised solution for `μ`, then `F (c z) / F c` is the one for the coefficient
`μ (c z)`, turned by `conj c / c`. If the coefficients tend to zero almost everywhere, then the
inverses of the solutions tend to the identity.

## Main results

* `MeasurableRiemann.exists_rescaled`: the solution in another scale.
* `MeasurableRiemann.tendsto_id_of_coefficients`: coefficients near zero.
-/

open Complex Filter MeasureTheory Set Topology
open scoped ComplexConjugate
open StableMappingClass.Moduli

noncomputable section

namespace MeasurableRiemann

variable {k : ℝ} {F : ℂ ≃ₜ ℂ} {μ p : ℂ → ℂ}

/-- **A solution in another scale.** -/
theorem exists_rescaled (h₀ : 0 ≤ k) (h₁ : k < 1) (hμ : Measurable μ) (hμb : ∀ z, ‖μ z‖ ≤ k)
    (F0 : F 0 = 0) (F1 : F 1 = 1) (hF : HasWeakWirtinger F p fun z => μ z * p z) {c : ℂ}
    (hc : c ≠ 0) : ∃ (K : ℂ ≃ₜ ℂ) (q : ℂ → ℂ), K 0 = 0 ∧ K 1 = 1 ∧
      (HasWeakWirtinger K q fun z => μ (c * z) * (conj c / c) * q z) ∧
        ∀ z, F (c * z) = F c * K z := by
  have hm : Measurable fun z => μ (c * z) * (conj c / c) :=
    (hμ.comp (measurable_const_mul c)).mul_const _
  have hb (z : ℂ) : ‖μ (c * z) * (conj c / c)‖ ≤ k := by
    rw [norm_mul, norm_div, norm_conj, div_self (norm_ne_zero_iff.2 hc), mul_one]
    exact hμb _
  obtain ⟨K, q, K0, K1, hK⟩ := Kleinian.Teichmueller.exists_solution h₀ h₁
    hm.aestronglyMeasurable (ae_of_all _ hb)
  have hFc : F c ≠ 0 := F0 ▸ F.injective.ne hc
  have hd : Differentiable ℂ fun w => F (c * K.symm w) := by
    have h1 := differentiableOn_comp_symm_of_pullback (φ := (c * ·)) h₀ h₁ hμ.aestronglyMeasurable
      (ae_of_all _ hμb) hm.aestronglyMeasurable (ae_of_all _ hb) F0 F1 hF K0 K1 hK isOpen_univ
      (differentiable_id.const_mul c).differentiableOn (mul_right_injective₀ hc).injOn
      (ae_of_all _ fun z _ => by simp)
    rwa [image_univ, K.surjective.range_eq, differentiableOn_univ] at h1
  refine ⟨K, q, K0, K1, hK, fun z => ?_⟩
  have h2 := homeomorph_eq_id_of_differentiable (K := K.symm.trans ((Homeomorph.mulLeft₀ c hc).trans
    (F.trans (Homeomorph.mulLeft₀ (F c)⁻¹ (inv_ne_zero hFc))))) (hd.const_mul (F c)⁻¹)
    (by simp [K.symm_apply_eq.2 K0.symm, F0]) (by simp [K.symm_apply_eq.2 K1.symm, hFc]) (K z)
  simp only [Homeomorph.trans_apply, K.symm_apply_apply, Homeomorph.coe_mulLeft₀] at h2
  rw [← h2, mul_inv_cancel_left₀ hFc]

/-- Solutions are near the identity if the coefficients are near zero. -/
theorem tendsto_id_of_coefficients (h₀ : 0 ≤ k) (h₁ : k < 1) {μn pn : ℕ → ℂ → ℂ} {Fn : ℕ → ℂ ≃ₜ ℂ}
    (hm : ∀ n, AEStronglyMeasurable (μn n) volume) (hb : ∀ n, ∀ᵐ z, ‖μn n z‖ ≤ k)
    (hlim : ∀ᵐ z, Tendsto (fun n => μn n z) atTop (𝓝 0)) (hn0 : ∀ n, Fn n 0 = 0)
    (hn1 : ∀ n, Fn n 1 = 1) (hFn : ∀ n, HasWeakWirtinger (Fn n) (pn n) fun z => μn n z * pn n z)
    (z : ℂ) : Tendsto (fun n => (Fn n).symm z) atTop (𝓝 z) := by
  obtain ⟨E, q, E0, E1, hE⟩ := Kleinian.Teichmueller.exists_solution le_rfl one_pos
    (μ := fun _ => 0) aestronglyMeasurable_const (ae_of_all _ fun _ => norm_zero.le)
  obtain rfl : E = Homeomorph.refl ℂ := IsNormalisedQC.eq_refl
    ⟨E0, E1, _, q, aestronglyMeasurable_const, ae_of_all _ fun _ => norm_zero.le, hE⟩
  exact (tendsto_of_coefficients_ae h₀ h₁ hm hb hlim hn0 hn1 hFn E0 E1 hE z).2

end MeasurableRiemann
