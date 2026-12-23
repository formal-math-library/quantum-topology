/-
A monoidal structure with a constant tensor product on a codiscrete category.
-/
import Mathlib.CategoryTheory.CodiscreteCategory
import Mathlib.CategoryTheory.Monoidal.Category

/-!
# A constant tensor product on a codiscrete category

The codiscrete category on the natural numbers has exactly one morphism between any two
objects, so every diagram in it commutes.  `TensorCat.codiscreteZeroMonoidal` is the monoidal
structure on it whose tensor product of objects is constant with value `0` and whose unit
object is `0`.  Its tensor product is associative on the nose, with identities as
associativity isomorphisms, but the unit object is not a unit on the nose: `1 ⊗ 0` is `0`,
not `1`.
-/

namespace TensorCat

open CategoryTheory

/-- The monoidal structure on the codiscrete category on the natural numbers whose tensor
product of objects is constant with value `0` and whose unit object is `0`. -/
@[instance_reducible]
def codiscreteZeroMonoidal : MonoidalCategory (Codiscrete ℕ) where
  tensorObj _ _ := ⟨0⟩
  whiskerLeft _ _ _ _ := ⟨⟩
  whiskerRight _ _ := ⟨⟩
  tensorHom _ _ := ⟨⟩
  tensorUnit := ⟨0⟩
  associator _ _ _ := Iso.refl _
  leftUnitor _ := Codiscrete.iso _ _
  rightUnitor _ := Codiscrete.iso _ _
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
