import Canon.Other.Proofs.Lemmas.Category.Unitary.Positive
import Mathlib.CategoryTheory.Idempotents.Basic

/-!
# Splitting self-adjoint idempotents by isometries

In a fusion category with a positive definite dagger a self-adjoint idempotent splits through an
isometry: the square root of the Gram endomorphism of any splitting straightens it.

## Main results

* `Canon.MonoidalUnitaryStructure.exists_isometry_splitting`
-/

open CategoryTheory MonoidalCategory

namespace Canon.MonoidalUnitaryStructure

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [IsFusionCategory ℂ C]

/-- A self-adjoint idempotent is the range projection of an isometry. -/
theorem exists_isometry_splitting (U : MonoidalUnitaryStructure C) (hU : U.IsPositiveDefinite)
    {X : C} (e : X ⟶ X) (he : e ≫ e = e) (hs : U.dagger e = e) :
    ∃ (T : C) (i : T ⟶ X) (p : X ⟶ T), i ≫ p = 𝟙 T ∧ p ≫ i = e ∧ U.dagger i = p ∧
      U.dagger p = i := by
  obtain ⟨T, ι, π, hιπ, hπι⟩ := IsIdempotentComplete.idempotents_split X e he
  obtain ⟨s, hs', hss⟩ := U.exists_sqrt hU (U.isPositiveEnd_comp_dagger hU ι fun S f hf => by
    simpa [hιπ] using hf =≫ π)
  have := U.isIso_of_isPositiveEnd hU hs'
  have hinv : U.dagger (inv s) = inv s := by
    refine IsIso.eq_inv_of_hom_inv_id ?_
    have h := U.dagger_comp (inv s) s
    rw [IsIso.inv_hom_id, U.dagger_id', hs'.1] at h
    exact h.symm
  set i := inv s ≫ ι with hi
  have hdag : U.dagger i = U.dagger ι ≫ inv s := by rw [hi, U.dagger_comp, hinv]
  have hip : i ≫ U.dagger i = 𝟙 T := by
    rw [hdag, hi, Category.assoc, ← Category.assoc ι, ← hss]
    simp
  have hie : i ≫ e = i := by rw [hi, Category.assoc, ← hπι, reassoc_of% hιπ]
  have heq : e ≫ U.dagger i ≫ i = e := by
    rw [← hπι, Category.assoc, hdag, hi]
    simp only [Category.assoc]
    rw [← Category.assoc ι, ← hss]
    simp
  refine ⟨T, i, U.dagger i, hip, ?_, rfl, U.dagger_dagger i⟩
  have h := congrArg U.dagger heq
  rw [U.dagger_comp, U.dagger_comp, U.dagger_dagger, hs, Category.assoc, hie] at h
  exact h

end Canon.MonoidalUnitaryStructure
