import Canon.Other.Proofs.Lemmas.Category.Pivotal.Rotation
import Canon.Other.Proofs.Lemmas.Category.Pattern.Slots.TensorList

/-!
# Rotation of states of tensor products of lists

A state of a product over a concatenation `l ++ m` rotates to one over `m ++ l`. Blocks rotate
one after the other, rotating back is the inverse, and a full turn is the identity.
-/

open CategoryTheory MonoidalCategory ExactPairing

namespace Canon

universe v u w

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategory C] {α : Type w} (F : α → C)

/-- Rotate the block `l` of a state of the product over `l ++ m` to the end. -/
def rotateBlock (l m : List α) (f : 𝟙_ C ⟶ tensorList F (l ++ m)) :
    𝟙_ C ⟶ tensorList F (m ++ l) :=
  rotateHom (f ≫ (tensorListAppendIso F l m).hom) ≫ (tensorListAppendIso F m l).inv

/-- Rotating back gives the state back. -/
theorem rotateBlock_rotateBlock (l m : List α) (f : 𝟙_ C ⟶ tensorList F (l ++ m)) :
    rotateBlock F m l (rotateBlock F l m f) = f := by
  simp [rotateBlock, rotateHom_rotateHom]

/-- The full turn is the identity. -/
theorem rotateBlock_nil_right (l : List α) (f : 𝟙_ C ⟶ tensorList F (l ++ [])) :
    rotateBlock F l [] f = f ≫ eqToHom (congrArg (tensorList F) (by simp)) := by
  refine (congrArg (· ≫ (tensorListAppendIso F [] l).inv)
    (rotateHom_unit (V := tensorList F l) _)).trans ?_
  simp [tensorListAppendIso_nil_right]

/-- Rotating two blocks one after the other is rotating their concatenation. -/
theorem rotateBlock_append (l₁ l₂ m : List α)
    (f : 𝟙_ C ⟶ tensorList F ((l₁ ++ l₂) ++ m)) :
    rotateBlock F (l₁ ++ l₂) m f =
      rotateBlock F l₂ (m ++ l₁)
          (rotateBlock F l₁ (l₂ ++ m)
              (f ≫ eqToHom (congrArg (tensorList F) (List.append_assoc l₁ l₂ m))) ≫
            eqToHom (congrArg (tensorList F) (List.append_assoc l₂ m l₁))) ≫
        eqToHom (congrArg (tensorList F) (List.append_assoc m l₁ l₂)) := by
  have hf : f ≫ (tensorListAppendIso F (l₁ ++ l₂) m).hom ≫
      (tensorListAppendIso F l₁ l₂).hom ▷ tensorList F m ≫ (α_ _ _ _).hom =
      (f ≫ eqToHom (congrArg (tensorList F) (List.append_assoc l₁ l₂ m))) ≫
        (tensorListAppendIso F l₁ (l₂ ++ m)).hom ≫
          tensorList F l₁ ◁ (tensorListAppendIso F l₂ m).hom := by
    rw [← Category.assoc (tensorListAppendIso F (l₁ ++ l₂) m).hom, tensorListAppendIso_assoc]
    simp
  have hm : (tensorListAppendIso F l₂ m).hom ▷ tensorList F l₁ ≫ (α_ _ _ _).hom =
      (tensorListAppendIso F (l₂ ++ m) l₁).inv ≫
        eqToHom (congrArg (tensorList F) (List.append_assoc l₂ m l₁)) ≫
          (tensorListAppendIso F l₂ (m ++ l₁)).hom ≫
            tensorList F l₂ ◁ (tensorListAppendIso F m l₁).hom := by
    rw [Iso.eq_inv_comp, ← Category.assoc (tensorListAppendIso F (l₂ ++ m) l₁).hom,
      tensorListAppendIso_assoc]
    simp
  have he : (α_ (tensorList F m) (tensorList F l₁) (tensorList F l₂)).hom ≫
      tensorList F m ◁ (tensorListAppendIso F l₁ l₂).inv ≫
        (tensorListAppendIso F m (l₁ ++ l₂)).inv =
      (tensorListAppendIso F m l₁).inv ▷ tensorList F l₂ ≫
        (tensorListAppendIso F (m ++ l₁) l₂).inv ≫
          eqToHom (congrArg (tensorList F) (List.append_assoc m l₁ l₂)) := by
    rw [← cancel_mono ((tensorListAppendIso F m (l₁ ++ l₂)).hom ≫
      tensorList F m ◁ (tensorListAppendIso F l₁ l₂).hom ≫ (α_ _ _ _).inv)]
    simp only [Category.assoc]
    rw [← tensorListAppendIso_assoc]
    simp
  calc
    _ = rotateHom (f ≫ (tensorListAppendIso F (l₁ ++ l₂) m).hom ≫
          (tensorListAppendIso F l₁ l₂).hom ▷ tensorList F m) ≫
        tensorList F m ◁ (tensorListAppendIso F l₁ l₂).inv ≫
          (tensorListAppendIso F m (l₁ ++ l₂)).inv := by
      rw [← Category.assoc f, rotateHom_comp_whiskerRight, Category.assoc,
        ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.hom_inv_id]
      simp [rotateBlock]
    _ = _ := by
      rw [rotateHom_tensor]
      simp only [Category.assoc]
      rw [he, hf]
      simp only [← Category.assoc]
      rw [rotateHom_comp_whiskerLeft]
      simp only [Category.assoc]
      rw [hm]
      simp only [← Category.assoc]
      rw [rotateHom_comp_whiskerLeft]
      simp [rotateBlock]

end Canon
