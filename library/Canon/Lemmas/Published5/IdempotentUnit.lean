/-
Monoidal categories from an associative tensor product and an object isomorphic to its square.
-/
import Mathlib.CategoryTheory.Monoidal.Category

/-!
# Monoidal categories given by an idempotent unit

Etingof, Gelaki, Nikshych and Ostrik define a monoidal category by a tensor product, an
associativity constraint with the pentagon, an object `E` and an isomorphism `E ⊗ E ≅ E`, such that
tensoring with `E` on either side is an equivalence. The unit constraints are then determined, and
they satisfy the triangle identity.

* `Published5.IdempotentUnit C`: these data.
* `Published5.IdempotentUnit.monoidalCategory`: the monoidal category in Mathlib's sense.
-/

namespace Published5

open CategoryTheory

universe v u

/-- A tensor product on `C` with an associativity constraint satisfying the pentagon, and an object
`unit` with `unit ⊗ unit ≅ unit` with which one can tensor fully faithfully on either side. -/
structure IdempotentUnit (C : Type u) [Category.{v} C] where
  /-- The tensor product. -/
  tensor : C ⥤ C ⥤ C
  /-- The associativity constraint. -/
  assoc (X Y Z : C) :
    (tensor.obj ((tensor.obj X).obj Y)).obj Z ≅ (tensor.obj X).obj ((tensor.obj Y).obj Z)
  /-- It is natural in the first object. -/
  assoc_left {X X' : C} (f : X ⟶ X') (Y Z : C) :
    (tensor.map ((tensor.map f).app Y)).app Z ≫ (assoc X' Y Z).hom =
      (assoc X Y Z).hom ≫ (tensor.map f).app ((tensor.obj Y).obj Z)
  /-- It is natural in the second object. -/
  assoc_middle (X : C) {Y Y' : C} (f : Y ⟶ Y') (Z : C) :
    (tensor.map ((tensor.obj X).map f)).app Z ≫ (assoc X Y' Z).hom =
      (assoc X Y Z).hom ≫ (tensor.obj X).map ((tensor.map f).app Z)
  /-- It is natural in the third object. -/
  assoc_right (X Y : C) {Z Z' : C} (f : Z ⟶ Z') :
    (tensor.obj ((tensor.obj X).obj Y)).map f ≫ (assoc X Y Z').hom =
      (assoc X Y Z).hom ≫ (tensor.obj X).map ((tensor.obj Y).map f)
  /-- The pentagon. -/
  pentagon (W X Y Z : C) :
    (tensor.map (assoc W X Y).hom).app Z ≫ (assoc W ((tensor.obj X).obj Y) Z).hom ≫
        (tensor.obj W).map (assoc X Y Z).hom =
      (assoc ((tensor.obj W).obj X) Y Z).hom ≫ (assoc W X ((tensor.obj Y).obj Z)).hom
  /-- The unit object. -/
  unit : C
  /-- It is isomorphic to its square. -/
  unitIso : (tensor.obj unit).obj unit ≅ unit
  /-- Tensoring with it on the left is fully faithful. -/
  fullyFaithfulLeft : (tensor.obj unit).FullyFaithful
  /-- Tensoring with it on the right is fully faithful. -/
  fullyFaithfulRight : (tensor.flip.obj unit).FullyFaithful

namespace IdempotentUnit

attribute [reassoc] assoc_left assoc_middle assoc_right

variable {C : Type u} [Category.{v} C] (T : IdempotentUnit C)

/-- The left unit constraint `l`, determined by `E ⊗ l_X = (E ⊗ (E ⊗ X) ≅ (E ⊗ E) ⊗ X ≅ E ⊗ X)`. -/
def leftUnitor (X : C) : (T.tensor.obj T.unit).obj X ≅ X :=
  T.fullyFaithfulLeft.preimageIso ((T.assoc T.unit T.unit X).symm ≪≫
    (T.tensor.mapIso T.unitIso).app X)

/-- The right unit constraint `r`, determined by `r_X ⊗ E = ((X ⊗ E) ⊗ E ≅ X ⊗ (E ⊗ E) ≅ X ⊗ E)`. -/
def rightUnitor (X : C) : (T.tensor.obj X).obj T.unit ≅ X :=
  T.fullyFaithfulRight.preimageIso (T.assoc X T.unit T.unit ≪≫ (T.tensor.obj X).mapIso T.unitIso)

theorem map_leftUnitor (X : C) :
    (T.tensor.obj T.unit).map (T.leftUnitor X).hom =
      (T.assoc T.unit T.unit X).inv ≫ (T.tensor.map T.unitIso.hom).app X :=
  T.fullyFaithfulLeft.map_preimage _

theorem map_rightUnitor (X : C) :
    (T.tensor.map (T.rightUnitor X).hom).app T.unit =
      (T.assoc X T.unit T.unit).hom ≫ (T.tensor.obj X).map T.unitIso.hom :=
  T.fullyFaithfulRight.map_preimage _

theorem leftUnitor_naturality {X Y : C} (f : X ⟶ Y) :
    (T.tensor.obj T.unit).map f ≫ (T.leftUnitor Y).hom = (T.leftUnitor X).hom ≫ f := by
  apply T.fullyFaithfulLeft.map_injective
  simp only [Functor.map_comp, map_leftUnitor, Category.assoc]
  rw [← cancel_epi (T.assoc T.unit T.unit X).hom, Iso.hom_inv_id_assoc, ← assoc_right_assoc,
    Iso.hom_inv_id_assoc, NatTrans.naturality]

theorem rightUnitor_naturality {X Y : C} (f : X ⟶ Y) :
    (T.tensor.map f).app T.unit ≫ (T.rightUnitor Y).hom = (T.rightUnitor X).hom ≫ f := by
  apply T.fullyFaithfulRight.map_injective
  simp only [Functor.flip_obj_map, Functor.map_comp, NatTrans.comp_app, map_rightUnitor,
    Category.assoc]
  rw [← Category.assoc, assoc_left, Category.assoc, ← NatTrans.naturality]

theorem leftUnitor_tensor_unit (X : C) :
    (T.leftUnitor ((T.tensor.obj T.unit).obj X)).hom =
      (T.tensor.obj T.unit).map (T.leftUnitor X).hom := by
  rw [← cancel_mono (T.leftUnitor X).hom, leftUnitor_naturality]

/-- The triangle identity when the second object is a multiple of the unit. -/
theorem triangle_unit (X Y : C) :
    (T.assoc X T.unit ((T.tensor.obj T.unit).obj Y)).hom ≫
        (T.tensor.obj X).map (T.leftUnitor ((T.tensor.obj T.unit).obj Y)).hom =
      (T.tensor.map (T.rightUnitor X).hom).app ((T.tensor.obj T.unit).obj Y) := by
  have h := T.pentagon X T.unit T.unit Y
  rw [← cancel_epi (T.assoc ((T.tensor.obj X).obj T.unit) T.unit Y).hom, ← assoc_left,
    map_rightUnitor, leftUnitor_tensor_unit, map_leftUnitor, Functor.map_comp, ← Category.assoc,
    ← h, Functor.map_comp, NatTrans.comp_app]
  simp only [Category.assoc]
  rw [← (T.tensor.obj X).map_comp_assoc, Iso.hom_inv_id, Functor.map_id, Category.id_comp,
    ← assoc_middle]

/-- The triangle identity. -/
theorem triangle (X Y : C) :
    (T.assoc X T.unit Y).hom ≫ (T.tensor.obj X).map (T.leftUnitor Y).hom =
      (T.tensor.map (T.rightUnitor X).hom).app Y := by
  rw [← cancel_epi ((T.tensor.obj ((T.tensor.obj X).obj T.unit)).map (T.leftUnitor Y).hom),
    ← Category.assoc, assoc_right, ← leftUnitor_tensor_unit, Category.assoc, NatTrans.naturality,
    ← triangle_unit, Category.assoc]

/-- The right unit constraint of the unit is its idempotency. -/
theorem rightUnitor_unit : (T.rightUnitor T.unit).hom = T.unitIso.hom := by
  apply T.fullyFaithfulRight.map_injective
  have h := T.triangle T.unit T.unit
  rw [map_leftUnitor, Iso.hom_inv_id_assoc] at h
  exact h.symm

/-- The left unit constraint of the unit is its idempotency. -/
theorem leftUnitor_unit : (T.leftUnitor T.unit).hom = T.unitIso.hom := by
  apply T.fullyFaithfulLeft.map_injective
  rw [← cancel_epi (T.assoc T.unit T.unit T.unit).hom, triangle, map_rightUnitor]

/-- The monoidal category that an associative tensor product and an idempotent unit define. -/
@[instance_reducible]
def monoidalCategory : MonoidalCategory C where
  tensorObj X Y := (T.tensor.obj X).obj Y
  whiskerLeft X _ _ f := (T.tensor.obj X).map f
  whiskerRight f Y := (T.tensor.map f).app Y
  tensorUnit := T.unit
  associator := T.assoc
  leftUnitor := T.leftUnitor
  rightUnitor := T.rightUnitor
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := by simp
  associator_naturality f₁ f₂ f₃ := by
    simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc, assoc_right, assoc_middle_assoc,
      assoc_left_assoc]
  leftUnitor_naturality := T.leftUnitor_naturality
  rightUnitor_naturality := T.rightUnitor_naturality
  pentagon := T.pentagon
  triangle := T.triangle

end IdempotentUnit

end Published5
