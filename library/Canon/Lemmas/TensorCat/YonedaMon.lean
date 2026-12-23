/-
The presheaf `Hom(-, A)` of a monoid object `A` of a monoidal category.
-/
import Mathlib.Algebra.Group.End
import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
import Mathlib.CategoryTheory.Monoidal.CommMon_
import Mathlib.CategoryTheory.Monoidal.Types.Coyoneda

/-!
# The representable presheaf of a monoid object

For a monoid object `A` of a monoidal category `C`, the presheaf `Hom(-, A) : Cᵒᵖ ⥤ Type` is lax
monoidal: `(f, g) ↦ (f ⊗ g) ≫ μ`, with unit `η`. For `C` braided and `A` commutative it is lax
braided. Stated in Mathlib's terms alone. The monoid of self-maps of `Bool`, a monoid object of the
cartesian category of types that is not commutative, is kept here for the tests.
-/

universe v u

open CategoryTheory MonoidalCategory Opposite

namespace CategoryTheory

section YonedaAlgebra

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (A : C) [MonObj A]

set_option backward.defeqAttrib.useBackward true in
attribute [local simp] types_tensorObj_def types_tensorUnit_def in
/-- `Hom(-, A)` is lax monoidal for a monoid object `A`: `(f, g) ↦ (f ⊗ g) ≫ μ`, unit `η`. -/
@[instance_reducible]
def yonedaMonLaxMonoidal : (yoneda.obj A).LaxMonoidal :=
  Functor.LaxMonoidal.ofTensorHom
    (ε := ↾fun _ ↦ (MonObj.one : 𝟙_ C ⟶ A))
    (μ := fun X Y ↦ ↾fun p ↦ (p.1 ⊗ₘ p.2) ≫ MonObj.mul)
    (μ_natural := fun f g => by
      ext ⟨a, b⟩
      simp [tensorHom_comp_tensorHom_assoc])
    (associativity := fun X Y Z => by
      ext ⟨⟨a, b⟩, c⟩
      simp only [yoneda_obj_obj, yoneda_obj_map] at a b c ⊢
      have h1 : ((a ⊗ₘ b) ≫ MonObj.mul ⊗ₘ c) = ((a ⊗ₘ b) ⊗ₘ c) ≫ (MonObj.mul ▷ A) := by
        rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]
      have h2 : (a ⊗ₘ (b ⊗ₘ c) ≫ MonObj.mul) = (a ⊗ₘ (b ⊗ₘ c)) ≫ (A ◁ MonObj.mul) := by
        rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
      simp
      rw [Iso.inv_comp_eq, h1, h2, Category.assoc, MonObj.mul_assoc, associator_naturality_assoc,
        Category.assoc])
    (left_unitality := fun X => by
      ext ⟨⟨⟩, a⟩
      simp)
    (right_unitality := fun X => by
      ext ⟨a, ⟨⟩⟩
      simp)

end YonedaAlgebra

section YonedaBraided

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  (A : C) [MonObj A] [IsCommMonObj A]

set_option backward.defeqAttrib.useBackward true in
attribute [local simp] types_tensorObj_def types_tensorUnit_def in
/-- `Hom(-, A)` is lax braided for a commutative monoid object `A`. -/
@[instance_reducible]
def yonedaMonLaxBraided : (yoneda.obj A).LaxBraided where
  toLaxMonoidal := yonedaMonLaxMonoidal A
  braided X Y := by
    ext ⟨a, b⟩
    simp only [yoneda_obj_obj] at a b
    change (β_ Y.unop X.unop).hom ≫ (a ⊗ₘ b) ≫ MonObj.mul = (b ⊗ₘ a) ≫ MonObj.mul
    rw [← BraidedCategory.braiding_naturality_assoc, IsCommMonObj.mul_comm]

end YonedaBraided

section EndBool

/-- The set of self-maps of `Bool`, an object of the cartesian category of types. -/
def endBoolObj : Type := Function.End Bool

/-- The self-maps of `Bool` under composition, a monoid object of the cartesian category of types
(not a commutative one: the constant maps do not commute). -/
instance monObjEndBoolObj : MonObj endBoolObj where
  one := ↾fun _ => (1 : Function.End Bool)
  mul := ↾fun p : Function.End Bool × Function.End Bool => p.1 * p.2
  one_mul := by
    ext ⟨⟨⟩, x⟩
    exact _root_.one_mul (M := Function.End Bool) x
  mul_one := by
    ext ⟨x, ⟨⟩⟩
    exact _root_.mul_one (M := Function.End Bool) x
  mul_assoc := by
    ext ⟨⟨x, y⟩, z⟩
    exact _root_.mul_assoc (G := Function.End Bool) x y z

end EndBool

end CategoryTheory
