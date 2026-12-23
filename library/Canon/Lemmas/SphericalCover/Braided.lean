/-
The braiding of the spherical cover of a braided monoidal category.
-/
import Canon.Lemmas.SphericalCover.Monoidal
import Canon.Lemmas.Pivotal.BraidedMate

/-!
# The braiding of the spherical cover

Let `C` be a braided monoidal category. For the tensor pairings the right mate of the braiding
of two objects is the braiding of their duals (`Pivotal.rightMate_braiding`); the same holds
for the left mate, so the two mates of a braiding agree and the braiding of `C` lifts to the
spherical cover `TensorCat.SphericalCover C`.

* `Pivotal.leftMate_braiding`: the left mate of the braiding `X ⊗ Y ⟶ Y ⊗ X` is the braiding
  `X' ⊗ Y' ⟶ Y' ⊗ X'` of the duals.
* `Pivotal.matesAgree_braiding`: the two mates of a braiding agree.
* `TensorCat.matesAgree_iso_inv`: if the two mates of an isomorphism agree, so do those of its
  inverse.
* `TensorCat.SphericalCover.instBraidedCategory`: the spherical cover of a braided monoidal
  category is braided, and the forgetful functor to `C` is braided
  (`TensorCat.SphericalCover.instForgetBraided`); the underlying morphism of the braiding is
  the braiding of `C` (`TensorCat.SphericalCover.braiding_hom_hom`).
-/

open CategoryTheory MonoidalCategory BraidedCategory

universe v u

namespace Pivotal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The left mate of the braiding of `X` and `Y`, with respect to the tensor pairings, is the
braiding of the duals. -/
theorem leftMate_braiding (X X' Y Y' : C) [ExactPairing X' X] [ExactPairing Y' Y] :
    leftMate (X ⊗ Y) (Y' ⊗ X') (Y ⊗ X) (X' ⊗ Y') (β_ X Y).hom = (β_ X' Y').hom := by
  rw [← rightMate_braiding X' X Y' Y, leftMate_rightMate]

/-- The two mates of a braiding, with respect to the tensor pairings of two-sided duals,
agree. -/
theorem matesAgree_braiding (X X' Y Y' : C) [ExactPairing X X'] [ExactPairing X' X]
    [ExactPairing Y Y'] [ExactPairing Y' Y] :
    MatesAgree (X ⊗ Y) (Y' ⊗ X') (Y ⊗ X) (X' ⊗ Y') (β_ X Y).hom :=
  (rightMate_braiding X X' Y Y').trans (leftMate_braiding X X' Y Y').symm

end Pivotal

namespace TensorCat

open Pivotal

section

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
variable {X X' Y Y' : C} [ExactPairing X X'] [ExactPairing X' X] [ExactPairing Y Y']
  [ExactPairing Y' Y]

/-- If the two mates of an isomorphism agree, so do the two mates of its inverse. -/
theorem matesAgree_iso_inv (e : X ≅ Y) (h : MatesAgree X X' Y Y' e.hom) :
    MatesAgree Y Y' X X' e.inv := by
  unfold MatesAgree at h ⊢
  have hr : rightMate Y Y' X X' e.inv ≫ rightMate X X' Y Y' e.hom = 𝟙 X' := by
    rw [← CenterInduction.rightMate_comp, e.hom_inv_id, CenterInduction.rightMate_id]
  have hl : leftMate X X' Y Y' e.hom ≫ leftMate Y Y' X X' e.inv = 𝟙 Y' := by
    rw [← CenterInduction.leftMate_comp, e.inv_hom_id, CenterInduction.leftMate_id]
  calc rightMate Y Y' X X' e.inv
      = rightMate Y Y' X X' e.inv ≫ leftMate X X' Y Y' e.hom ≫ leftMate Y Y' X X' e.inv := by
        rw [hl, Category.comp_id]
    _ = (rightMate Y Y' X X' e.inv ≫ rightMate X X' Y Y' e.hom) ≫
          leftMate Y Y' X X' e.inv := by
        rw [h, Category.assoc]
    _ = leftMate Y Y' X X' e.inv := by rw [hr, Category.id_comp]

end

namespace SphericalCover

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The braiding of two objects of the spherical cover: the braiding of the underlying
objects. -/
def braidingIso (A B : SphericalCover C) : A ⊗ B ≅ B ⊗ A where
  hom := ⟨(β_ A.obj B.obj).hom, matesAgree_braiding A.obj A.dual B.obj B.dual⟩
  inv := ⟨(β_ A.obj B.obj).inv,
    matesAgree_iso_inv (X' := B.dual ⊗ A.dual) (Y' := A.dual ⊗ B.dual) (β_ A.obj B.obj)
      (matesAgree_braiding A.obj A.dual B.obj B.dual)⟩
  hom_inv_id := hom_ext (Iso.hom_inv_id _)
  inv_hom_id := hom_ext (Iso.inv_hom_id _)

instance instBraidedCategory : BraidedCategory (SphericalCover C) :=
  BraidedCategory.ofFaithful (forget C) braidingIso fun A B => by
    change 𝟙 (A.obj ⊗ B.obj) ≫ (β_ A.obj B.obj).hom = (β_ A.obj B.obj).hom ≫ 𝟙 (B.obj ⊗ A.obj)
    simp

/-- The underlying morphism of the braiding of the spherical cover is the braiding of the
underlying objects. -/
theorem braiding_hom_hom (A B : SphericalCover C) :
    (β_ A B).hom.hom = (β_ A.obj B.obj).hom :=
  rfl

/-- The underlying morphism of the inverse braiding of the spherical cover is the inverse
braiding of the underlying objects. -/
theorem braiding_inv_hom (A B : SphericalCover C) :
    (β_ A B).inv.hom = (β_ A.obj B.obj).inv :=
  rfl

instance instForgetBraided : (forget C).Braided where
  braided A B := by
    change 𝟙 (A.obj ⊗ B.obj) ≫ (β_ A.obj B.obj).hom = (β_ A.obj B.obj).hom ≫ 𝟙 (B.obj ⊗ A.obj)
    simp

end SphericalCover

end TensorCat
