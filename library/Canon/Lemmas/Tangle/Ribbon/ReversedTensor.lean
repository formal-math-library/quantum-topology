import Canon.Lemmas.Tangle.Ribbon.ClassCategory

/-!
# The reversed tensor product of classes of framed tangles

The category of classes of framed tangles has a second monoidal structure, the monoidal
opposite of `TangleB.FramedHom.monoidal`: the tensor product of two words is the second word
followed by the first, and the tensor product of two classes is the class of a member of the
first placed to the right of a member of the second
(`TangleB.FramedHom.reversedMonoidal`).  The two structures are different, so the side on which
the first factor stands is part of the tensor product of framed tangles.
-/

open CategoryTheory MonoidalCategory

namespace TangleB

namespace FramedHom

attribute [local instance] category

/-- The reversed tensor product of the category of classes of framed tangles: the second word
followed by the first, and the tensor product of classes with the first factor on the right;
the associators and the unitors are the morphisms of the equalities between the words. -/
@[reducible] noncomputable def reversedMonoidalStruct : MonoidalCategoryStruct (List Bool) where
  tensorObj v w := w ++ v
  tensorHom f g := tensor g f
  whiskerLeft v _ _ f := tensor f (strands v)
  whiskerRight f w := tensor (strands w) f
  tensorUnit := []
  associator u v w := eqToIso (List.append_assoc w v u).symm
  leftUnitor v := eqToIso (List.append_nil v)
  rightUnitor v := Iso.refl v

attribute [local instance] reversedMonoidalStruct

/-- The classes of framed tangles form a monoidal category on the sign words with the reversed
tensor product. -/
@[reducible] noncomputable def reversedMonoidal : MonoidalCategory (List Bool) :=
  MonoidalCategory.ofTensorHom (C := List Bool)
    (id_tensorHom_id := fun X Y => tensor_strands Y X)
    (id_tensorHom := fun _ _ _ _ => rfl)
    (tensorHom_id := fun _ _ => rfl)
    (tensorHom_comp_tensorHom := fun f₁ f₂ g₁ g₂ => (tensor_comp f₂ g₂ f₁ g₁).symm)
    (associator_naturality := fun f₁ f₂ f₃ =>
      comp_eqToHom_of_heq (tensor_assoc f₃ f₂ f₁).symm (List.append_assoc _ _ _).symm
        (List.append_assoc _ _ _).symm)
    (leftUnitor_naturality := fun f =>
      comp_eqToHom_of_heq (tensor_strands_nil f) (List.append_nil _) (List.append_nil _))
    (rightUnitor_naturality := fun f =>
      (Category.comp_id _).trans ((strands_nil_tensor f).trans (Category.id_comp _).symm))
    (pentagon := fun W X Y Z => by
      show tensor (strands Z) (eqToHom (List.append_assoc Y X W).symm) ≫
          eqToHom (List.append_assoc Z (Y ++ X) W).symm ≫
            tensor (eqToHom (List.append_assoc Z Y X).symm) (strands W) =
        eqToHom (List.append_assoc Z Y (X ++ W)).symm ≫
          eqToHom (List.append_assoc (Z ++ Y) X W).symm
      rw [tensor_strands_eqToHom, tensor_eqToHom_strands, eqToHom_trans, eqToHom_trans,
        eqToHom_trans])
    (triangle := fun X Y => by
      show eqToHom (List.append_assoc Y [] X).symm ≫
          tensor (eqToHom (List.append_nil Y)) (strands X) =
        tensor (strands Y) (strands X)
      rw [tensor_eqToHom_strands, eqToHom_trans, tensor_strands]
      exact eqToHom_refl _ _)

end FramedHom

end TangleB
