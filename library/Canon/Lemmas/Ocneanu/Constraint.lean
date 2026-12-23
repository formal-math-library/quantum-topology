/-
Constraints on a fixed tensor product and the monoidal categories they define.
-/
import Canon.Lemmas.Ocneanu.KeyLemma
import Canon.TensorCat.Functor

/-!
# Constraints on a fixed tensor product

`TensorCat.Ocneanu.Constraint C`: associativity and unit isomorphisms for the tensor product and
the unit object of the monoidal category `C`, natural and subject to the pentagon and triangle
identities.  `TensorCat.Ocneanu.Twisted x`: the monoidal category with the objects, morphisms,
tensor product and unit object of `C` and the constraints `x`.
-/

namespace TensorCat.Ocneanu

open CategoryTheory MonoidalCategory

universe w v u

/-- Associativity and unit constraints for the tensor product and the unit object of `C`:
natural isomorphisms satisfying the pentagon and the triangle identities. -/
structure Constraint (C : Type u) [Category.{v} C] [MonoidalCategory C] where
  /-- the associativity constraint -/
  assoc : ∀ X Y Z : C, (X ⊗ Y) ⊗ Z ≅ X ⊗ (Y ⊗ Z)
  /-- the left unit constraint -/
  leftUnitor : ∀ X : C, 𝟙_ C ⊗ X ≅ X
  /-- the right unit constraint -/
  rightUnitor : ∀ X : C, X ⊗ 𝟙_ C ≅ X
  assoc_naturality : ∀ {X₁ X₂ X₃ Y₁ Y₂ Y₃ : C} (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂) (f₃ : X₃ ⟶ Y₃),
    ((f₁ ⊗ₘ f₂) ⊗ₘ f₃) ≫ (assoc Y₁ Y₂ Y₃).hom = (assoc X₁ X₂ X₃).hom ≫ (f₁ ⊗ₘ (f₂ ⊗ₘ f₃))
  leftUnitor_naturality : ∀ {X Y : C} (f : X ⟶ Y),
    (𝟙_ C ◁ f) ≫ (leftUnitor Y).hom = (leftUnitor X).hom ≫ f
  rightUnitor_naturality : ∀ {X Y : C} (f : X ⟶ Y),
    (f ▷ 𝟙_ C) ≫ (rightUnitor Y).hom = (rightUnitor X).hom ≫ f
  pentagon : ∀ W X Y Z : C,
    (assoc W X Y).hom ▷ Z ≫ (assoc W (X ⊗ Y) Z).hom ≫ W ◁ (assoc X Y Z).hom =
      (assoc (W ⊗ X) Y Z).hom ≫ (assoc W X (Y ⊗ Z)).hom
  triangle : ∀ X Y : C,
    (assoc X (𝟙_ C) Y).hom ≫ X ◁ (leftUnitor Y).hom = (rightUnitor X).hom ▷ Y

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The constraints of the monoidal category `C` itself. -/
def Constraint.std (C : Type u) [Category.{v} C] [MonoidalCategory C] : Constraint C where
  assoc X Y Z := α_ X Y Z
  leftUnitor X := λ_ X
  rightUnitor X := ρ_ X
  assoc_naturality f₁ f₂ f₃ := associator_naturality f₁ f₂ f₃
  leftUnitor_naturality f := MonoidalCategory.leftUnitor_naturality f
  rightUnitor_naturality f := MonoidalCategory.rightUnitor_naturality f
  pentagon W X Y Z := MonoidalCategory.pentagon W X Y Z
  triangle X Y := MonoidalCategory.triangle X Y

/-- The category `C` with the constraints `x`: a type synonym of `C`. -/
@[nolint unusedArguments]
def Twisted (_ : Constraint C) : Type u := C

namespace Twisted

variable (x : Constraint C)

/-- The category structure of `Twisted x` is that of `C`. -/
instance : Category.{v} (Twisted x) := inferInstanceAs (Category.{v} C)

/-- The preadditive structure of `Twisted x` is that of `C`. -/
instance [Preadditive C] : Preadditive (Twisted x) := inferInstanceAs (Preadditive C)

/-- The linear structure of `Twisted x` is that of `C`. -/
instance (k : Type w) [Semiring k] [Preadditive C] [Linear k C] : Linear k (Twisted x) :=
  inferInstanceAs (Linear k C)

/-- The monoidal structure with the tensor product and the unit object of `C` and the
constraints `x`. -/
instance : MonoidalCategory (Twisted x) where
  tensorObj X Y := (tensorObj (C := C) X Y)
  whiskerLeft X _ _ f := whiskerLeft (C := C) X f
  whiskerRight f Y := whiskerRight (C := C) f Y
  tensorHom f g := tensorHom (C := C) f g
  tensorUnit := (𝟙_ C)
  associator X Y Z := x.assoc X Y Z
  leftUnitor X := x.leftUnitor X
  rightUnitor X := x.rightUnitor X
  tensorHom_def f g := tensorHom_def (C := C) f g
  id_tensorHom_id X Y := id_tensorHom_id (C := C) X Y
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := tensorHom_comp_tensorHom (C := C) f₁ f₂ g₁ g₂
  whiskerLeft_id X Y := MonoidalCategory.whiskerLeft_id (C := C) X Y
  id_whiskerRight X Y := id_whiskerRight (C := C) X Y
  associator_naturality f₁ f₂ f₃ := x.assoc_naturality f₁ f₂ f₃
  leftUnitor_naturality f := x.leftUnitor_naturality f
  rightUnitor_naturality f := x.rightUnitor_naturality f
  pentagon W X Y Z := x.pentagon W X Y Z
  triangle X Y := x.triangle X Y

/-- The tensor product of `Twisted x` is additive in each variable, as that of `C` is. -/
instance [Preadditive C] [MonoidalPreadditive C] : MonoidalPreadditive (Twisted x) where
  whiskerLeft_zero := MonoidalPreadditive.whiskerLeft_zero (C := C)
  zero_whiskerRight := MonoidalPreadditive.zero_whiskerRight (C := C)
  whiskerLeft_add := MonoidalPreadditive.whiskerLeft_add (C := C)
  add_whiskerRight := MonoidalPreadditive.add_whiskerRight (C := C)

end Twisted

/-- The constraints as a point of the space of natural families. -/
def Constraint.toChange (x : Constraint C) : Change C where
  a X Y Z := (x.assoc X Y Z).hom
  l X := (x.leftUnitor X).hom
  r X := (x.rightUnitor X).hom
  a_naturality := x.assoc_naturality
  l_naturality := x.leftUnitor_naturality
  r_naturality := x.rightUnitor_naturality

end TensorCat.Ocneanu
