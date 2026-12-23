/-
Two module endofunctors of the regular module category that do not commute.
-/
import Canon.Lemmas.TensorCat.ModuleCategoryInstances
import Canon.Lemmas.TensorCat.SemisimpleExact
import Canon.Lemmas.TensorCat.VecG.Fusion
import Canon.Lemmas.TensorCat.VecG.Simples
import Canon.TensorCat.OppositeDualCategory
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.GroupTheory.Perm.Fin

/-!
# The dual category need not be commutative

Graded vector spaces of the symmetric group on three letters act on themselves, and their module
endofunctors, with the opposite composition, multiply as the group does.

* `TensorCat.BoundaryStrip.exists_not_nonempty_iso_tensor_comm`: two of them whose products in
  the two orders are not isomorphic.
-/

noncomputable section

namespace TensorCat.BoundaryStrip

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalOpposite

attribute [local instance] MonoidalCategory.selfLeftAction

/-- Graded vector spaces of the symmetric group on three letters. -/
abbrev PermVec : Type 1 :=
  VecG ℂ (1 : groupCohomology.mulCocycles₃ (Equiv.Perm (Fin 3)) ℂˣ)

/-- Two module endofunctors of the regular module category of `Vec_{S₃}` whose products in the
two orders are not isomorphic. -/
theorem exists_not_nonempty_iso_tensor_comm :
    ∃ F G : oppositeDualCat ℂ PermVec PermVec, ¬ Nonempty (F ⊗ G ≅ G ⊗ F) := by
  classical
  have : ∀ X : PermVec, PreservesFiniteColimits (tensorRight X) := fun X =>
    preservesFiniteColimits_of_isSemisimple_of_isLocallyFinite ℂ _
  let g : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let h : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  let δ : Equiv.Perm (Fin 3) → PermVec := fun a => VecG.single ℂ _ a
  let R : Equiv.Perm (Fin 3) → oppositeDualCat ℂ PermVec PermVec :=
    fun a => mop (rightMul ℂ PermVec (δ a))
  refine ⟨R g, R h, fun ⟨i⟩ => ?_⟩
  let j := (oppositeDualCat.toModuleEnd ℂ PermVec PermVec).mapIso i
  have e : (δ 1 ⊗ δ g) ⊗ δ h ≅ (δ 1 ⊗ δ h) ⊗ δ g :=
    { hom := (ModuleEnd.natTrans j.hom).app (δ 1)
      inv := (ModuleEnd.natTrans j.inv).app (δ 1)
      hom_inv_id := congrArg (fun t => (ModuleEnd.natTrans t).app (δ 1)) j.hom_inv_id
      inv_hom_id := congrArg (fun t => (ModuleEnd.natTrans t).app (δ 1)) j.inv_hom_id }
  have red : ∀ a b : Equiv.Perm (Fin 3), Nonempty ((δ 1 ⊗ δ a) ⊗ δ b ≅ δ (a * b)) := fun a b => by
    obtain ⟨i₁⟩ := VecG.nonempty_single_tensor_single_iso (k := ℂ)
      (ω := (1 : groupCohomology.mulCocycles₃ (Equiv.Perm (Fin 3)) ℂˣ)) 1 a
    obtain ⟨i₂⟩ := VecG.nonempty_single_tensor_single_iso (k := ℂ)
      (ω := (1 : groupCohomology.mulCocycles₃ (Equiv.Perm (Fin 3)) ℂˣ)) (1 * a) b
    exact ⟨whiskerRightIso i₁ (δ b) ≪≫ i₂ ≪≫ eqToIso (by rw [one_mul])⟩
  obtain ⟨a⟩ := red g h
  obtain ⟨b⟩ := red h g
  have hne : g * h ≠ h * g := by decide
  exact hne (VecG.single_iso_iff.mp ⟨a.symm ≪≫ e ≪≫ b⟩)

end TensorCat.BoundaryStrip
