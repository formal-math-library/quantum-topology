/-
Correctors with coefficients bounded by the energy.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Dbar
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.HolomorphicForms
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Residue
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Correctors bounded by separation constants

When the pairings with finitely many forms bound the energy of every holomorphic form, `∂̄u = σ`
is solved up to a combination of these forms with coefficients bounded by the same constant: the
functional of `σ` is read on the pairings and extended by the Hahn-Banach theorem.

## Main results

* `FarTopology.ConformalBlocks.exists_dbar_eq_sub_sum_of_le`: the bounded correctors.
-/

noncomputable section

open Complex MeasureTheory Set RiemannSurface StableMappingClass.Moduli
open scoped Topology ContDiff Manifold ComplexConjugate

namespace FarTopology.ConformalBlocks

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]

/-- The pairing with a fixed form of type `(0, 1)` as a functional on the holomorphic forms. -/
def pairingFunctional {σ : atlas ℂ X → ℂ → ℂ} (hσ : σ ∈ zeroOneForms X) :
    holomorphicOneForms X →ₗ[ℂ] ℂ where
  toFun θ := formPairing σ θ.1
  map_add' θ θ' := by
    simp only [formPairing, Submodule.coe_add, Pi.add_apply, mul_add]
    exact integralForm_add (isDensity_zeroOne_mul hσ θ.2) (isDensity_zeroOne_mul hσ θ'.2)
  map_smul' c θ := by
    simp only [formPairing, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [← integralForm_smul]
    congr 1
    funext e z
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

/-- **Bounded correctors**: if the norm of the pairings with the `τ i` bounds the square root of
the energy of every holomorphic form with factor `C`, and the pairing of `σ` is at most `B` times
this square root, `∂̄u` is `σ` less a combination of the `τ i` with coefficients at most `C B`. -/
theorem exists_dbar_eq_sub_sum_of_le {ι : Type*} [Fintype ι] {τ : ι → atlas ℂ X → ℂ → ℂ}
    (hτ : ∀ i, τ i ∈ zeroOneForms X) {C : ℝ} (hC : 0 ≤ C)
    (hsep : ∀ θ ∈ holomorphicOneForms X, Real.sqrt (formEnergy fun e z => conj (θ e z)) ≤
      C * ‖fun i => formPairing (τ i) θ‖)
    {σ : atlas ℂ X → ℂ → ℂ} (hσ : σ ∈ zeroOneForms X) {B : ℝ} (hB : 0 ≤ B)
    (hσb : ∀ θ ∈ holomorphicOneForms X,
      ‖formPairing σ θ‖ ≤ B * Real.sqrt (formEnergy fun e z => conj (θ e z))) :
    ∃ (a : ι → ℂ) (u : X → ℂ), IsSmoothFunction u ∧ dbar u = σ - ∑ i, a i • τ i ∧
      ∀ i, ‖a i‖ ≤ C * B := by
  classical
  set V := holomorphicOneForms X
  let J : V →ₗ[ℂ] ι → ℂ := LinearMap.pi fun i => pairingFunctional (hτ i)
  let F : V →ₗ[ℂ] ℂ := pairingFunctional hσ
  have hFJ : ∀ θ : V, ‖F θ‖ ≤ C * B * ‖J θ‖ := fun θ => by
    refine (hσb θ.1 θ.2).trans ?_
    rw [mul_comm C B, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hsep θ.1 θ.2) hB
  have hker : LinearMap.ker J ≤ LinearMap.ker F := fun θ hθ => by
    rw [LinearMap.mem_ker] at hθ ⊢
    exact norm_le_zero_iff.1 ((hFJ θ).trans (by simp [hθ]))
  let G₀ : LinearMap.range J →ₗ[ℂ] ℂ :=
    ((LinearMap.ker J).liftQ F hker).comp J.quotKerEquivRange.symm.toLinearMap
  have hG₀ : ∀ θ : V, G₀ ⟨J θ, ⟨θ, rfl⟩⟩ = F θ := fun θ => by
    simp only [G₀, LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [show J.quotKerEquivRange.symm ⟨J θ, ⟨θ, rfl⟩⟩ = (LinearMap.ker J).mkQ θ from
      J.quotKerEquivRange_symm_apply_image θ _]
    rfl
  have hbound : ∀ y : LinearMap.range J, ‖G₀ y‖ ≤ C * B * ‖y‖ := by
    rintro ⟨_, θ, rfl⟩
    rw [hG₀]
    exact hFJ θ
  obtain ⟨G, hG, hGn⟩ := exists_extension_norm_eq (LinearMap.range J)
    (G₀.mkContinuous (C * B) hbound)
  set a : ι → ℂ := fun i => G fun j => if i = j then 1 else 0 with ha
  have hexp : ∀ v : ι → ℂ, G v = ∑ i, v i * a i := fun v => by
    conv_lhs => rw [pi_eq_sum_univ v]
    simp [a, smul_eq_mul]
  have hterm : ∀ i, a i • τ i ∈ zeroOneForms X := fun i => Submodule.smul_mem _ _ (hτ i)
  obtain ⟨u, hu, hdu⟩ := (exists_dbar_eq_iff
    (sub_mem hσ (sum_mem (t := Finset.univ) fun i _ => hterm i))).2 fun θ hθ => by
      have hF : ∑ i, formPairing (τ i) θ * a i = formPairing σ θ := by
        have h := hG ⟨J ⟨θ, hθ⟩, ⟨_, rfl⟩⟩
        rw [LinearMap.mkContinuous_apply, hG₀, hexp] at h
        exact h
      have hsum : formPairing (∑ i, a i • τ i) θ = formPairing σ θ := by
        rw [← hF]
        simp only [formPairing, Finset.sum_apply, Finset.sum_mul]
        rw [integralForm_sum _ fun i _ => isDensity_zeroOne_mul (hterm i) hθ]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_comm, ← integralForm_smul]
        congr 1
        funext e z
        simp only [Pi.smul_apply, smul_eq_mul]
        ring
      have hadd : formPairing (σ - ∑ i, a i • τ i) θ + formPairing (∑ i, a i • τ i) θ =
          formPairing σ θ := by
        rw [formPairing, formPairing, ← integralForm_add
          (isDensity_zeroOne_mul (sub_mem hσ (sum_mem fun i _ => hterm i)) hθ)
          (isDensity_zeroOne_mul (sum_mem fun i _ => hterm i) hθ), formPairing]
        congr 1
        funext e z
        simp only [Pi.add_apply, Pi.sub_apply]
        ring
      linear_combination hadd - hsum
  refine ⟨a, u, hu, hdu, fun i => (G.le_opNorm _).trans ?_⟩
  rw [hGn]
  refine le_trans (mul_le_mul (LinearMap.mkContinuous_norm_le _ (mul_nonneg hC hB) _)
    ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => ?_) (norm_nonneg _) (mul_nonneg hC hB))
    (mul_one _).le
  split <;> simp

end FarTopology.ConformalBlocks

end
