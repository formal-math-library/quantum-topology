/-
Renaming the elements of a pairing in an antisymmetrised product of two-forms.
-/
import Canon.Lemmas.Manifold3.KKT.Stokes.EdgeFormRules
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Renamed pairings

A bijection of the elements that carries one pairing to another changes the antisymmetrised
product by its sign, whichever element of each pair is chosen, provided the two forms of a pair
agree with the two arguments exchanged.

## Main results

* `Manifold3.KKT.edgeForm_perm`
* `Manifold3.KKT.fluxForm_perm`
* `Manifold3.KKT.det_id_add_comp_comm`

This file contains lemmas and auxiliary definitions only.
-/

noncomputable section

namespace Manifold3.KKT

/-- The determinant of the identity plus a composite does not see the order of the factors. -/
theorem det_id_add_comp_comm {E V : Type*} [AddCommGroup E] [Module ℝ E] [Module.Finite ℝ E]
    [AddCommGroup V] [Module ℝ V] [Module.Finite ℝ V] (A : V →ₗ[ℝ] E) (B : E →ₗ[ℝ] V) :
    LinearMap.det (LinearMap.id + A ∘ₗ B) = LinearMap.det (LinearMap.id + B ∘ₗ A) := by
  classical
  let e := Module.finBasis ℝ E
  let v := Module.finBasis ℝ V
  rw [← LinearMap.det_toMatrix e, ← LinearMap.det_toMatrix v, map_add, map_add,
    LinearMap.toMatrix_comp e v e, LinearMap.toMatrix_comp v e v, LinearMap.toMatrix_id,
    LinearMap.toMatrix_id]
  exact Matrix.det_one_add_mul_comm _ _

variable {H : Type*} [Fintype H] [DecidableEq H] {M : Type*} [AddCommGroup M] [Module ℝ M]
  {p p' : H → H} {T T' : Finset H} (hp : Function.Involutive p) (hT : ∀ h, h ∈ T ↔ p h ∉ T)
  (hp' : Function.Involutive p') (hT' : ∀ h, h ∈ T' ↔ p' h ∉ T')

/-- **A renaming of the pairing changes the product by its sign.** -/
theorem edgeForm_perm (π : Equiv.Perm H) (hπ : ∀ h, p' (π h) = π (p h))
    (β : H → M →ₗ[ℝ] M →ₗ[ℝ] ℝ) (hβ : ∀ h x y, β (p' h) x y = β h y x) (w : H → M) :
    edgeForm hp' hT' β w =
      ((Equiv.Perm.sign π : ℤ) : ℝ) * edgeForm hp hT (fun h => β (π h)) w := by
  simp only [edgeForm_apply, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulRight π) _ _ fun σ => ?_
  have hsign : ((Equiv.Perm.sign π : ℤ) : ℝ) * ((Equiv.Perm.sign π : ℤ) : ℝ) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, ← sq, Int.units_sq]
    simp
  simp only [Equiv.coe_mulRight, map_mul, Units.val_mul, Int.cast_mul]
  rw [← mul_assoc, show ((Equiv.Perm.sign π : ℤ) : ℝ) * (((Equiv.Perm.sign σ : ℤ) : ℝ) *
      ((Equiv.Perm.sign π : ℤ) : ℝ)) = ((Equiv.Perm.sign σ : ℤ) : ℝ) *
      (((Equiv.Perm.sign π : ℤ) : ℝ) * ((Equiv.Perm.sign π : ℤ) : ℝ)) by ring,
    hsign, mul_one]
  refine congrArg (_ * ·) ?_
  -- the chosen element of the pair of an element
  have hchoose : ∀ k, k ∈ T' → (π.symm k ∈ T ∨ π.symm (p' k) ∈ T) := fun k _ => by
    by_cases h : π.symm k ∈ T
    · exact Or.inl h
    · refine Or.inr ?_
      have e : π.symm (p' k) = p (π.symm k) := π.injective (by
        rw [Equiv.apply_symm_apply, ← hπ, Equiv.apply_symm_apply])
      rw [e, hT, hp]
      exact h
  have hsymm : ∀ k, π.symm (p' k) = p (π.symm k) := fun k => π.injective (by
    rw [Equiv.apply_symm_apply, ← hπ, Equiv.apply_symm_apply])
  symm
  refine Finset.prod_bij (fun h _ => if π h ∈ T' then π h else p' (π h)) ?_ ?_ ?_ ?_
  · intro h _
    split_ifs with hm
    · exact hm
    · rw [hT', hp']
      exact hm
  · intro h hh h₂ hh₂ he
    split_ifs at he with hm hm₂ hm₂
    · exact π.injective he
    · rw [hπ] at he
      exact absurd (π.injective he ▸ hh) ((hT h₂).1 hh₂)
    · rw [hπ] at he
      exact absurd ((π.injective he).symm ▸ hh₂) ((hT h).1 hh)
    · exact π.injective (hp'.injective he)
  · intro k hk
    rcases hchoose k hk with h | h
    · exact ⟨_, h, by simp [hk]⟩
    · refine ⟨_, h, ?_⟩
      rw [Equiv.apply_symm_apply, if_neg ((hT' k).1 hk), hp']
  · intro h _
    simp only [Equiv.Perm.mul_apply]
    split_ifs with hm
    · rw [hπ]
    · rw [hp', hβ, hπ]

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- **A renaming of the pairing changes the flux by its sign.** -/
theorem fluxForm_perm (π : Equiv.Perm H) (hπ : ∀ h, p' (π h) = π (p h))
    (β : H → (ℝ × E) →ₗ[ℝ] (ℝ × E) →ₗ[ℝ] ℝ) (hβ : ∀ h x y, β (p' h) x y = β h y x)
    (ℓ : E →ₗ[ℝ] ℝ) :
    fluxForm hp' hT' β ℓ =
      ((Equiv.Perm.sign π : ℤ) : ℝ) • fluxForm hp hT (fun h => β (π h)) ℓ := by
  refine AlternatingMap.ext fun w => ?_
  show edgeForm hp' hT' β _ - edgeForm hp' hT' β _ = _
  rw [edgeForm_perm hp hT hp' hT' π hπ β hβ, edgeForm_perm hp hT hp' hT' π hπ β hβ, ← mul_sub]
  rfl

end Manifold3.KKT

end
