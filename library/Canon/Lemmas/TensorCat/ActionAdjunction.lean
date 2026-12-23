/-
Acting by an object with a dual is a functor with an adjoint.
-/
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Limits.Preserves.Finite
import Mathlib.CategoryTheory.Monoidal.Action.Basic
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Acting by a dualisable object is an adjoint functor

Let a monoidal category `C` act on a category `M`. If `Y` is a right dual of `X` in `C`, the
functor `Y ⊙ₗ -` on `M` is left adjoint to `X ⊙ₗ -`, exactly as for tensoring in `C` itself.
Hence, when `C` is rigid, acting by any object is both a left and a right adjoint, and
preserves all limits and colimits that exist; in particular the action of a rigid category is
exact in the second variable.

* `TensorCat.actionLeftAdjunction`: the adjunction `Y ⊙ₗ - ⊣ X ⊙ₗ -`.
* `TensorCat.preservesFiniteColimits_actionLeft`, `TensorCat.preservesFiniteLimits_actionLeft`.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction

universe v₁ u₁ v₂ u₂

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  (M : Type u₂) [Category.{v₂} M] [MonoidalLeftAction C M]

variable {M} in
/-- The first triangle identity for acting by an exact pairing. -/
theorem actionHomRight_coevaluation_evaluation (X Y : C) [ExactPairing X Y] (m : M) :
    Y ⊴ₗ ((λₗ m).inv ≫ η_ X Y ⊵ₗ m ≫ (αₗ X Y m).hom) ≫
      (αₗ Y X (Y ⊙ₗ m)).inv ≫ ε_ X Y ⊵ₗ (Y ⊙ₗ m) ≫ (λₗ (Y ⊙ₗ m)).hom = 𝟙 (Y ⊙ₗ m) := by
  have h := congrArg (fun f => f ⊵ₗ m) (ExactPairing.coevaluation_evaluation X Y)
  simp only [comp_actionHomLeft, whiskerLeft_actionHomLeft, whiskerRight_actionHomLeft,
    rightUnitor_actionHom] at h
  have ha : (α_ Y X Y).inv ⊵ₗ m = (αₗ Y (X ⊗ Y) m).hom ≫ Y ⊴ₗ (αₗ X Y m).hom ≫
      (αₗ Y X (Y ⊙ₗ m)).inv ≫ (αₗ (Y ⊗ X) Y m).inv := by
    have h2 := associator_actionHom Y X Y m
    rw [← cancel_epi ((α_ Y X Y).hom ⊵ₗ m), hom_inv_actionHomLeft, reassoc_of% h2]
    simp
  have hl : (λ_ Y).inv ⊵ₗ m = (λₗ (Y ⊙ₗ m)).inv ≫ (αₗ (𝟙_ C) Y m).inv := by
    rw [← cancel_epi ((λ_ Y).hom ⊵ₗ m), hom_inv_actionHomLeft, leftUnitor_actionHom]
    simp
  rw [ha, hl] at h
  simp only [Category.assoc, Iso.inv_hom_id_assoc] at h
  have h' : Y ⊴ₗ η_ X Y ⊵ₗ m ≫ Y ⊴ₗ (αₗ X Y m).hom ≫ (αₗ Y X (Y ⊙ₗ m)).inv ≫
      ε_ X Y ⊵ₗ (Y ⊙ₗ m) = Y ⊴ₗ (λₗ m).hom ≫ (λₗ (Y ⊙ₗ m)).inv := by
    rw [← cancel_epi (αₗ Y (𝟙_ C) m).hom, ← cancel_mono (αₗ (𝟙_ C) Y m).inv]
    simpa only [Category.assoc] using h
  simp only [actionHomRight_comp, Category.assoc]
  rw [reassoc_of% h']
  simp

variable {M} in
/-- The second triangle identity for acting by an exact pairing. -/
theorem coevaluation_actionHomRight_evaluation (X Y : C) [ExactPairing X Y] (m : M) :
    ((λₗ (X ⊙ₗ m)).inv ≫ η_ X Y ⊵ₗ (X ⊙ₗ m) ≫ (αₗ X Y (X ⊙ₗ m)).hom) ≫
      X ⊴ₗ ((αₗ Y X m).inv ≫ ε_ X Y ⊵ₗ m ≫ (λₗ m).hom) = 𝟙 (X ⊙ₗ m) := by
  have h := congrArg (fun f => f ⊵ₗ m) (ExactPairing.evaluation_coevaluation X Y)
  simp only [comp_actionHomLeft, whiskerLeft_actionHomLeft, whiskerRight_actionHomLeft,
    leftUnitor_actionHom] at h
  have ha : (α_ X Y X).hom ⊵ₗ m = (αₗ (X ⊗ Y) X m).hom ≫ (αₗ X Y (X ⊙ₗ m)).hom ≫
      X ⊴ₗ (αₗ Y X m).inv ≫ (αₗ X (Y ⊗ X) m).inv := by
    have h2 := associator_actionHom X Y X m
    rw [← reassoc_of% h2]
    simp
  have hr : (ρ_ X).inv ⊵ₗ m = X ⊴ₗ (λₗ m).inv ≫ (αₗ X (𝟙_ C) m).inv := by
    rw [← cancel_epi ((ρ_ X).hom ⊵ₗ m), hom_inv_actionHomLeft, rightUnitor_actionHom]
    simp
  rw [ha, hr] at h
  simp only [Category.assoc, Iso.inv_hom_id_assoc] at h
  have h' : η_ X Y ⊵ₗ (X ⊙ₗ m) ≫ (αₗ X Y (X ⊙ₗ m)).hom ≫ X ⊴ₗ (αₗ Y X m).inv ≫
      X ⊴ₗ ε_ X Y ⊵ₗ m = (λₗ (X ⊙ₗ m)).hom ≫ X ⊴ₗ (λₗ m).inv := by
    rw [← cancel_epi (αₗ (𝟙_ C) X m).hom, ← cancel_mono (αₗ X (𝟙_ C) m).inv]
    simpa only [Category.assoc] using h
  simp only [actionHomRight_comp, Category.assoc]
  rw [reassoc_of% h']
  simp

/-- Acting by a right dual `Y` of `X` is left adjoint to acting by `X`: the unit at `m` is
`m ≅ 𝟙_ C ⊙ₗ m ⟶ (X ⊗ Y) ⊙ₗ m ≅ X ⊙ₗ Y ⊙ₗ m`, given by the coevaluation, and the counit is
`Y ⊙ₗ X ⊙ₗ m ≅ (Y ⊗ X) ⊙ₗ m ⟶ 𝟙_ C ⊙ₗ m ≅ m`, given by the evaluation. -/
def actionLeftAdjunction (X Y : C) [ExactPairing X Y] : actionLeft M Y ⊣ actionLeft M X :=
  Adjunction.mkOfUnitCounit
    { unit :=
        { app := fun m => (λₗ m).inv ≫ η_ X Y ⊵ₗ m ≫ (αₗ X Y m).hom
          naturality := fun m m' f => by
            change f ≫ (λₗ m').inv ≫ η_ X Y ⊵ₗ m' ≫ (αₗ X Y m').hom =
              ((λₗ m).inv ≫ η_ X Y ⊵ₗ m ≫ (αₗ X Y m).hom) ≫ X ⊴ₗ Y ⊴ₗ f
            rw [← actionUnitIso_inv_naturality_assoc, action_exchange_assoc,
              tensor_actionHomRight]
            simp }
      counit :=
        { app := fun m => (αₗ Y X m).inv ≫ ε_ X Y ⊵ₗ m ≫ (λₗ m).hom
          naturality := fun m m' f => by
            change Y ⊴ₗ X ⊴ₗ f ≫ (αₗ Y X m').inv ≫ ε_ X Y ⊵ₗ m' ≫ (λₗ m').hom =
              ((αₗ Y X m).inv ≫ ε_ X Y ⊵ₗ m ≫ (λₗ m).hom) ≫ f
            simp only [Category.assoc]
            rw [actionUnitIso_hom_naturality, ← action_exchange_assoc, tensor_actionHomRight]
            simp }
      left_triangle := by
        ext m
        dsimp
        rw [Category.id_comp]
        exact actionHomRight_coevaluation_evaluation X Y m
      right_triangle := by
        ext m
        dsimp
        rw [Category.id_comp]
        exact coevaluation_actionHomRight_evaluation X Y m }

/-- In a rigid monoidal category acting on `M`, acting by any object preserves finite colimits:
it is a left adjoint, since every object is the right dual of its left dual. -/
theorem preservesFiniteColimits_actionLeft [RigidCategory C] (X : C) :
    PreservesFiniteColimits (actionLeft M X) :=
  have := (actionLeftAdjunction M (ᘁX) X).leftAdjoint_preservesColimits
  inferInstance

/-- In a rigid monoidal category acting on `M`, acting by any object preserves finite limits:
it is a right adjoint, with left adjoint the action of the right dual. -/
theorem preservesFiniteLimits_actionLeft [RigidCategory C] (X : C) :
    PreservesFiniteLimits (actionLeft M X) :=
  have := (actionLeftAdjunction M X Xᘁ).rightAdjoint_preservesLimits
  inferInstance

end TensorCat
