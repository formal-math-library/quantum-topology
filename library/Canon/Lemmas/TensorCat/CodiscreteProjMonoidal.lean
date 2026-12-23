/-
Monoidal categories whose tensor product of objects is a projection.
-/
import Mathlib.CategoryTheory.Monoidal.Category

/-!
# Projections as tensor products

`TensorCat.CodiscreteFst` and `TensorCat.CodiscreteSnd` are two copies of the codiscrete
category on the natural numbers: the objects are the natural numbers, and there is exactly
one morphism between any two of them, so every diagram commutes.  The first carries the
monoidal structure whose tensor product of objects is the first projection `(a, b) ↦ a`, the
second the one whose tensor product is the second projection `(a, b) ↦ b`; the unit object
is `0` in both.  Each tensor product is associative on the nose and unital on the nose on
one side only: in the first `a ⊗ 0` is `a` while `0 ⊗ 1` is `0`, and in the second `0 ⊗ a`
is `a` while `1 ⊗ 0` is `0`.
-/

namespace TensorCat

open CategoryTheory

/-- The natural numbers, as the objects of a category with exactly one morphism between any
two objects and with the first projection as tensor product. -/
structure CodiscreteFst where
  /-- The natural number. -/
  as : ℕ

/-- The natural numbers, as the objects of a category with exactly one morphism between any
two objects and with the second projection as tensor product. -/
structure CodiscreteSnd where
  /-- The natural number. -/
  as : ℕ

instance : Category CodiscreteFst where
  Hom _ _ := Unit
  id _ := ⟨⟩
  comp _ _ := ⟨⟩

instance : Category CodiscreteSnd where
  Hom _ _ := Unit
  id _ := ⟨⟩
  comp _ _ := ⟨⟩

/-- The tensor product of objects is the first projection, and the unit object is `0`. -/
instance : MonoidalCategory CodiscreteFst where
  tensorObj X _ := X
  whiskerLeft _ _ _ _ := ⟨⟩
  whiskerRight _ _ := ⟨⟩
  tensorHom _ _ := ⟨⟩
  tensorUnit := ⟨0⟩
  associator _ _ _ := Iso.refl _
  leftUnitor _ := ⟨⟨⟩, ⟨⟩, rfl, rfl⟩
  rightUnitor _ := Iso.refl _
  tensorHom_def _ _ := rfl
  id_tensorHom_id _ _ := rfl
  tensorHom_comp_tensorHom _ _ _ _ := rfl
  whiskerLeft_id _ _ := rfl
  id_whiskerRight _ _ := rfl
  associator_naturality _ _ _ := rfl
  leftUnitor_naturality _ := rfl
  rightUnitor_naturality _ := rfl
  pentagon _ _ _ _ := rfl
  triangle _ _ := rfl

/-- The tensor product of objects is the second projection, and the unit object is `0`. -/
instance : MonoidalCategory CodiscreteSnd where
  tensorObj _ Y := Y
  whiskerLeft _ _ _ _ := ⟨⟩
  whiskerRight _ _ := ⟨⟩
  tensorHom _ _ := ⟨⟩
  tensorUnit := ⟨0⟩
  associator _ _ _ := Iso.refl _
  leftUnitor _ := Iso.refl _
  rightUnitor _ := ⟨⟨⟩, ⟨⟩, rfl, rfl⟩
  tensorHom_def _ _ := rfl
  id_tensorHom_id _ _ := rfl
  tensorHom_comp_tensorHom _ _ _ _ := rfl
  whiskerLeft_id _ _ := rfl
  id_whiskerRight _ _ := rfl
  associator_naturality _ _ _ := rfl
  leftUnitor_naturality _ := rfl
  rightUnitor_naturality _ := rfl
  pentagon _ _ _ _ := rfl
  triangle _ _ := rfl

end TensorCat
