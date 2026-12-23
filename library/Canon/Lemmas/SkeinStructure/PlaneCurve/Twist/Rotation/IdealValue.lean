/-
The pair of an ideal read on any model of the ideal modulo its multiples of `x`.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Orbit.Pieces

/-!
# The pair of an ideal

A conjugation invariant function of an operator and a covector takes the same value on an ideal
as on any space onto which the ideal maps with kernel its multiples of `x`, with the transported
operator and covector.

## Main results

* `SkeinStructure.PlaneCurve.idealValue_eq`: the value on a model of `I / x I`.
-/

open Set Module Polynomial

noncomputable section

namespace SkeinStructure.PlaneCurve

variable {A : Type*} [Zero A] {φ : ∀ d : ℕ, End ℂ (Fin d → ℂ) → Dual ℂ (Fin d → ℂ) → A}
  {f : Polynomial (PowerSeries ℂ)} {L : ℕ}

/-- **The pair of an ideal.** The value on an ideal is the value on a space onto which it maps
with kernel its multiples of `x`. -/
theorem idealValue_eq (hf : f.Monic)
    (hφ : ∀ d (e : (Fin d → ℂ) ≃ₗ[ℂ] Fin d → ℂ) a η,
      φ d (e.toLinearMap ∘ₗ a ∘ₗ e.symm.toLinearMap) (η ∘ₗ e.symm.toLinearMap) = φ d a η)
    {W : Submodule ℂ (Fin L × Fin f.natDegree → ℂ)}
    (hY : ∀ v ∈ W, mulY f L f.natDegree v ∈ W) {V : Type} [AddCommGroup V] [Module ℂ V]
    (π : W →ₗ[ℂ] V) (hπ : Function.Surjective π)
    (hker : LinearMap.ker π = shifted L f.natDegree W) (a : End ℂ V) (η : Dual ℂ V)
    (ha : ∀ w : W, π ⟨mulY f L f.natDegree w, hY w w.2⟩ = a (π w))
    (hη : ∀ w : W, η (π w) = topCoeff L f.natDegree w) {d : ℕ} (e : V ≃ₗ[ℂ] Fin d → ℂ) :
    idealValue φ f L W = φ d (e.toLinearMap ∘ₗ a ∘ₗ e.symm.toLinearMap)
      (η ∘ₗ e.symm.toLinearMap) := by
  rw [idealValue, dif_pos ⟨hY, shifted_le_ker_topCoeff W⟩, dif_pos (shifted_le_comap_mulY hf hY)]
  let ψ : (W ⧸ shifted L f.natDegree W) ≃ₗ[ℂ] V :=
    (Submodule.quotEquivOfEq _ _ hker.symm).trans (π.quotKerEquivOfSurjective hπ)
  have hψ : ∀ w : W, ψ (Submodule.Quotient.mk w) = π w := fun w => rfl
  refine (apply_finBasis_eq hφ _ _ (ψ ≪≫ₗ e)).trans ?_
  congr 1
  · refine LinearMap.ext fun z => ?_
    obtain ⟨v, rfl⟩ := (ψ ≪≫ₗ e).surjective z
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    simp only [LinearEquiv.trans_apply, Submodule.mapQ_apply, hψ, LinearMap.restrict_apply, ha,
      LinearEquiv.symm_apply_apply]
  · refine LinearMap.ext fun z => ?_
    obtain ⟨v, rfl⟩ := (ψ ≪≫ₗ e).surjective z
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    simp only [LinearEquiv.trans_apply, Submodule.liftQ_apply, hψ, LinearMap.comp_apply,
      Submodule.coe_subtype, hη, LinearEquiv.symm_apply_apply]

end SkeinStructure.PlaneCurve

end
