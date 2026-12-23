/-
Daggers on complex linear categories.
-/
import Canon.CategoryTheory.Monoidal.Rigid.Conjugate
import Canon.TensorCat.Unitary

/-!
# Conjugate-linear daggers

A dagger of a complex linear category is given either as a conjugate-linear map on each space of
morphisms (`TensorCat.DaggerCategory`), or as a dagger of the underlying category
(`CategoryTheory.DaggerCategory`) that is additive and conjugate-homogeneous
(`CategoryTheory.IsStarCategory`).

## Main results

* `SharedLemmasB.daggerEquiv`: the two structures are the same data.
* `SharedLemmasB.isPositiveStar_daggerEquiv_iff`: they are positive at the same time.
-/

universe v u

open CategoryTheory

namespace SharedLemmasB

variable (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C]

/-- The conjugate-linear daggers are the daggers of the underlying category that are additive and
conjugate-homogeneous; that identities are fixed follows from the other laws. -/
def daggerEquiv :
    TensorCat.DaggerCategory C ≃ {_D : CategoryTheory.DaggerCategory C // IsStarCategory C} where
  toFun D :=
    ⟨{ dagger := fun f => D.dagger f
       dagger_id := fun X => by
        have h := D.dagger_comp (D.dagger (𝟙 X)) (𝟙 X)
        rw [Category.comp_id, D.dagger_dagger, Category.comp_id] at h
        exact h.symm
       dagger_comp := D.dagger_comp
       dagger_dagger := D.dagger_dagger },
      @IsStarCategory.mk C _ _ _ (_) (fun f g => map_add D.dagger f g)
        fun c f => map_smulₛₗ D.dagger c f⟩
  invFun D :=
    { dagger :=
        { toFun := fun f => D.1.dagger f
          map_add' := D.2.dagger_add
          map_smul' := D.2.dagger_smul }
      dagger_comp := D.1.dagger_comp
      dagger_dagger := D.1.dagger_dagger }
  left_inv _ := rfl
  right_inv _ := rfl

variable {C} in
/-- The dagger of the underlying category is positive exactly when `f† f = 0` holds for `f = 0`
only, which is the positivity of a unitary fusion category (`TensorCat.IsUnitaryFusion`). -/
theorem isPositiveStar_daggerEquiv_iff (D : TensorCat.DaggerCategory C) :
    @IsPositiveStar C _ _ _ (daggerEquiv C D).1 ↔
      ∀ {X Y : C} (f : X ⟶ Y), D.dagger f ≫ f = 0 → f = 0 := by
  refine ⟨fun h X Y f hf => ?_, fun h => ?_⟩
  · have := h.eq_zero_of_comp_dagger_eq_zero (D.dagger f)
      ((congrArg _ (D.dagger_dagger f)).trans hf)
    rw [← D.dagger_dagger f, this, map_zero]
  · refine @IsPositiveStar.mk C _ _ _ (_) (daggerEquiv C D).2 fun {X Y} f hf => ?_
    have := h (D.dagger f) ((congrArg (· ≫ _) (D.dagger_dagger f)).trans hf)
    rw [← D.dagger_dagger f, this, map_zero]

end SharedLemmasB
