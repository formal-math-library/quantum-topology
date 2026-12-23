/-
Factoring a normal representation through an injective one.
-/
import Canon.Lemmas.VonNeumann.NormalHom.Range
import Canon.Lemmas.VonNeumann.SpatialTensor.Normal

/-!
# Factoring through an injective representation

A normal representation that maps generators into the image of an injective normal representation
of another algebra factors through it by a normal homomorphism.

## Main results

* `VonNeumannAlgebra.IsNormalMap.exists_hom_comp_eq`: the homomorphism.
-/

universe u

noncomputable section

namespace VonNeumannAlgebra

variable {H H' K : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra H'} {S : Set (H →L[ℂ] H)}

/-- **A representation whose values on generators are values of an injective one factors through
it.** -/
theorem IsNormalMap.exists_hom_comp_eq (hS : M ≤ generated S)
    (σ : M.toStarSubalgebra →⋆ₐ[ℂ] (K →L[ℂ] K)) (hσ : IsNormalMap fun x => σ x)
    (ρ : N.toStarSubalgebra →⋆ₐ[ℂ] (K →L[ℂ] K)) (hρ : IsNormalMap fun y => ρ y)
    (hρi : Function.Injective ρ)
    (h : ∀ s ∈ S, ∃ x : M.toStarSubalgebra, (x : H →L[ℂ] H) = s ∧ ∃ y, σ x = ρ y) :
    ∃ κ : NormalStarAlgHom M N, ∀ x, ρ (κ x) = σ x := by
  have hmem : ∀ x, σ x ∈ IsNormalMap.range ρ hρ :=
    IsNormalMap.apply_mem_of_generators hS σ hσ _ fun s hs => by
      obtain ⟨x, hx, y, hy⟩ := h s hs
      exact ⟨x, hx, IsNormalMap.mem_range.2 ⟨y, hy.symm⟩⟩
  obtain ⟨τ, -, hτ⟩ := (IsNormalMap.toRange ρ hρ).exists_inverse
    ⟨fun a b hab => hρi (congrArg Subtype.val hab), IsNormalMap.toRange_surjective ρ hρ⟩
  exact ⟨τ.comp (.ofRep σ hσ hmem), fun x =>
    congrArg (fun g => (g (NormalStarAlgHom.ofRep σ hσ hmem x) :
      (IsNormalMap.range ρ hρ).toStarSubalgebra).1) hτ⟩

end VonNeumannAlgebra
