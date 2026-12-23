/-
Infinitesimal rigidity read on the fundamental group.
-/
import Canon.Lemmas.SpineCalculus.InfinitesimalRigidity.Coboundary
import Canon.Lemmas.SpineCalculus.InfinitesimalRigidity.Transfer

/-!
# Rigidity on the fundamental group

A crossed homomorphism of the fundamental group of a space that deforms into a subspace with a
complete hyperbolic structure is principal when the cocycle it gives on the group of the structure
has an equivariant map of finite energy.

## Main results

* `SpineCalculus.InfinitesimalRigidity.exists_eq_sub_of_holonomy`
-/

noncomputable section

open Set Topology
open scoped unitInterval MatrixGroups

namespace SpineCalculus.InfinitesimalRigidity

open Hyperbolic

variable {X : Type*} [TopologicalSpace X] {U : Set X}

/-- A crossed homomorphism on the fundamental group is principal when the cocycle that it gives
on the group of the structure has equivariant maps of finite energy. -/
theorem exists_eq_sub_of_holonomy (S : CompleteStructure U) (a : U)
    {ρ : FundamentalGroup X a →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ}
    (hρ : S.IsHolonomy
      (ρ.comp (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)) a)))
    (hsurj : Function.Surjective
      (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)) a))
    (C : FundamentalGroup X a → Fin 3 → ℂ)
    (hC : ∀ g h, C (g * h) = C g + adjointAct (ρ g) (C h))
    (hfin : ∀ (e : FundamentalGroup U a ≃* S.Γ)
      (L : S.Γ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) (F : Set UpperHalfSpace)
      (c : S.Γ → Fin 3 → ℂ),
      (∀ g, L (e g) = ρ (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ a g)) →
      (∀ g, c (e g) = C (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ a g)) →
      IsLift L → IsUnfolding S.Γ F → (∀ g h, c (g * h) = c g + adjointAct (L g) (c h)) →
        ∃ f, IsEquivariant L c f ∧ energy F f ≠ ⊤) :
    ∃ v, ∀ g, C g = adjointAct (ρ g) v - v := by
  obtain ⟨e, he⟩ := exists_holonomyEquiv S hρ
  obtain ⟨F, hF⟩ := exists_isUnfolding S
  set ι := FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)) a
  let L : S.Γ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ :=
    (ρ.comp ι).comp e.symm.toMonoidHom
  let c : S.Γ → Fin 3 → ℂ := fun g => C (ι (e.symm g))
  have hL : IsLift L := fun g => by
    show pslIsometry (ρ.comp ι (e.symm g)) = _
    rw [← he, e.apply_symm_apply]
  have hc : ∀ g h, c (g * h) = c g + adjointAct (L g) (c h) := fun g h => by
    show C (ι (e.symm (g * h))) = C (ι (e.symm g)) + _
    rw [map_mul, map_mul, hC]
    rfl
  obtain ⟨f, hf, hfE⟩ := hfin e L F c (fun g => by simp [L]) (fun g => by simp [c]) hL hF hc
  obtain ⟨v, hv⟩ := exists_eq_sub_of_finite_energy hL hF hf hfE
  refine ⟨v, fun g => ?_⟩
  obtain ⟨g', rfl⟩ := hsurj g
  have := hv (e g')
  simpa [c, L] using this

end SpineCalculus.InfinitesimalRigidity

end
