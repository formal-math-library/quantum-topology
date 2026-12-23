import Canon.Other.Proofs.Category.ScalarEnd
import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.CategoryTheory.Preadditive.Basic
import Mathlib.CategoryTheory.ObjectProperty.Basic

/-!
# Gradings of the objects of a monoidal category and semisimple degrees

A grading of the objects of a rigid monoidal category by a commutative group puts classes of
objects in degrees that add under tensor products; a class of objects is semisimple if its objects
are sums of simple ones and distinct simple ones are orthogonal.

## Main definitions

* `Canon.IsObjectGrading`: a grading of the objects of a monoidal category.
* `Canon.IsSemisimpleSubcategory`: a semisimple class of objects.
-/

open CategoryTheory MonoidalCategory Limits

namespace Canon

universe w v u

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- A grading of a category by a commutative group `G`: a family of full subcategories indexed
by `G`, compatible with tensor products and duals, without nonzero morphisms between different
degrees.


-/
structure IsObjectGrading [MonoidalCategory C] [RightRigidCategory C] {G : Type*} [AddCommGroup G]
    (deg : G → ObjectProperty C) : Prop where
  /-- Degrees add under the tensor product. -/
  tensor : ∀ {g h : G} {V W : C}, deg g V → deg h W → deg (g + h) (V ⊗ W)
  /-- The dual has the opposite degree. -/
  rightDual : ∀ {g : G} {V : C}, deg g V → deg (-g) Vᘁ
  /-- Morphisms between objects of different degrees vanish. -/
  hom_eq_zero : ∀ {g h : G} {V W : C}, g ≠ h → deg g V → deg h W → ∀ f : V ⟶ W, f = 0

/-- A full subcategory, given by its class of objects, is semisimple: its objects are finite
direct sums of simple objects in the class, and there are no nonzero morphisms between two of its
simple objects that are not isomorphic.


-/
structure IsSemisimpleSubcategory (k : Type w) [Field k] [Linear k C] (P : ObjectProperty C) :
    Prop where
  /-- Every object is a finite direct sum of simple objects of the class. -/
  exists_decomposition : ∀ V, P V → ∃ (n : ℕ) (f : Fin n → C),
    (∀ i, HasScalarEnd_o k (f i) ∧ P (f i)) ∧
    ∃ b : Bicone f, Nonempty b.IsBilimit ∧ Nonempty (V ≅ b.pt)
  /-- Simple objects of the class that are not isomorphic have no nonzero morphisms. -/
  hom_eq_zero : ∀ {V W : C}, HasScalarEnd_o k V → HasScalarEnd_o k W → P V → P W →
    IsEmpty (V ≅ W) → ∀ f : V ⟶ W, f = 0

end Canon
