import Canon.Lemmas.FurtherNotions.HitchinFormula.Tensor
import Canon.Lemmas.Disproofs.HitchinConnection.CriticalPoint

/-!
# Hitchin's tensor as the contraction of the variation of a complex structure

A symplectic form `ω` turns the derivative `v[I]` of a compatible complex structure into a symmetric
bivector `G(v)` of holomorphic tangent vectors with `v[I] = G(v) ω`, and there is only one
(Section 3 of Andersen's paper on asymptotic faithfulness).

## Main results

* `QuantumRep.SUn.isContractedBivector_iff`
* `QuantumRep.SUn.existsUnique_isContractedBivector`
-/

open Complex

namespace QuantumRep.SUn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {J : E →L[ℝ] E}

/-- **The equation `v[I] = G(v) ω`**: the contracted bivectors are the symmetric bivectors of
holomorphic vectors whose contraction with the form has the same value as the variation `J'` of the
complex structure `J` on every complex linear covector. -/
theorem isContractedBivector_iff (hJ : ∀ v, J (J v) = -v) {J' : E → E} {η : E → E →L[ℝ] ℂ}
    {G : LinearMap.BilinForm ℂ (E →L[ℝ] ℂ)} :
    IsContractedBivector J J' η G ↔ (∀ α β, G α β = G β α) ∧
      (∀ α β, (∀ X, α (J X) = -I * α X) → G α β = 0) ∧
        ∀ α, (∀ X, α (J X) = I * α X) → ∀ Y, G α (η Y) = α (J' Y) := by
  refine ⟨fun h => ⟨h.symm, h.vanish, fun α hα Y => ?_⟩,
    fun ⟨h₁, h₂, h₃⟩ => ⟨h₁, h₂, fun α Y => ?_⟩⟩
  · rw [h.contract, hα]
    linear_combination -(1 / 2 * α (J' Y)) * I_sq
  · -- the two parts of a covector
    let γ : E →L[ℝ] ℂ := (1 / 2 : ℂ) • (α - I • α.comp J)
    let δ : E →L[ℝ] ℂ := (1 / 2 : ℂ) • (α + I • α.comp J)
    have hγ : ∀ X, γ X = (1 / 2 : ℂ) * (α X - I * α (J X)) := fun _ => rfl
    have hδ : ∀ X, δ X = (1 / 2 : ℂ) * (α X + I * α (J X)) := fun _ => rfl
    have h : α = γ + δ := ContinuousLinearMap.ext fun X => by
      change _ = γ X + δ X
      rw [hγ, hδ]
      ring
    have h₄ : ∀ X, γ (J X) = I * γ X := fun X => by
      rw [hγ, hγ, hJ, map_neg]
      linear_combination (1 / 2 * α (J X)) * I_sq
    have h₅ : ∀ X, δ (J X) = -I * δ X := fun X => by
      rw [hδ, hδ, hJ, map_neg]
      linear_combination (1 / 2 * α (J X)) * I_sq
    rw [← hγ, ← h₃ γ h₄]
    conv_lhs => rw [h]
    rw [map_add, LinearMap.add_apply, h₂ δ _ h₅, add_zero]

/-- **The equation `v[I] = G(v) ω` defines the tensor `G(v)`**: for a symplectic form and a
variation `J'` within the complex structures compatible with it there is exactly one contracted
bivector. -/
theorem existsUnique_isContractedBivector [FiniteDimensional ℝ E] {B : E →L[ℝ] E →L[ℝ] ℝ}
    (hB : ∀ v, (∀ w, B v w = 0) → v = 0) (hs : ∀ v w, B v w = -B w v)
    (hBJ : ∀ v w, B (J v) w = -B v (J w)) {J' : E →ₗ[ℝ] E} (hJ' : ∀ v, J (J' v) = -J' (J v))
    (hBJ' : ∀ v w, B (J' v) w = -B v (J' w)) :
    ∃! G, IsContractedBivector J J' (complexCovector B) G := by
  obtain ⟨G, hG⟩ := FurtherNotions.HitchinFormula.exists_isContractedBivector hB hs J.toLinearMap J'
    (fun v w => by rw [hBJ', hs, neg_neg]) fun v w => by
      change B (J (J' v)) w = B (J (J' w)) v
      rw [hBJ, hBJ', neg_neg, hs (J (J' w)), hJ', map_neg, neg_neg]
  change IsContractedBivector J J' (complexCovector B) G at hG
  refine ⟨G, hG, fun G' hG' => LinearMap.ext₂ fun α β => ?_⟩
  obtain ⟨Y, Z, rfl⟩ := Disproofs.exists_eq_complexCovector (Ω := B)
    (fun w hw => hB w fun v => by rw [hs, hw, neg_zero]) β
  simp only [map_add, map_smul, hG.contract, hG'.contract]

end QuantumRep.SUn
