/-
Monoidal daggers of the proofs are the monoidal star categories of the library.
-/
import Canon.Other.Proofs.Lemmas.Category.Unitary.MonoidalDagger
import Canon.Published3.TensorCat.MonoidalStarCategory

/-!
# Monoidal daggers and monoidal ∗-categories

The proofs keep an antilinear involutive monoidal dagger on a complex linear monoidal category as
one record.  The library has the dagger as a structure on the category and its compatibility with
the tensor product as a property.  The two say the same.

## Main results

* `Published3.Links.MonoidalStar.exists_equiv`: the records are the daggers with the property.
-/

open CategoryTheory

universe v u

namespace Published3.Links.MonoidalStar

variable (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]

/-- The monoidal daggers of the proofs correspond one to one to the daggers that make `C` a monoidal
∗-category, with the same adjoint of every morphism. -/
theorem exists_equiv : ∃ e : Canon.MonoidalDagger C ≃
    {_D : TensorCat.DaggerCategory C // IsMonoidalStarCategory C},
    ∀ (U : Canon.MonoidalDagger C) {X Y : C} (f : X ⟶ Y), (e U).1.dagger f = U.dagger f :=
  ⟨{  toFun := fun U => ⟨
        { dagger := ⟨⟨U.dagger, U.dagger_add⟩, U.dagger_smul⟩
          dagger_comp := U.dagger_comp
          dagger_dagger := U.dagger_dagger },
        @IsMonoidalStarCategory.mk _ _ _ _ _ (_) U.dagger_tensorHom U.dagger_associator
          U.dagger_leftUnitor U.dagger_rightUnitor⟩
      invFun := fun ⟨D, h⟩ =>
        { dagger := fun f => D.dagger f
          dagger_comp := D.dagger_comp
          dagger_dagger := D.dagger_dagger
          dagger_add := fun f g => map_add D.dagger f g
          dagger_smul := fun z f => map_smulₛₗ D.dagger z f
          dagger_tensorHom := h.dagger_tensorHom
          dagger_associator := h.dagger_associator
          dagger_leftUnitor := h.dagger_leftUnitor
          dagger_rightUnitor := h.dagger_rightUnitor }
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }, fun _ _ _ _ => rfl⟩

end Published3.Links.MonoidalStar
