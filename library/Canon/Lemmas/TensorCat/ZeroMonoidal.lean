/-
The zero category as a braided monoidal category with duals: a multifusion category whose
unit object is zero.
-/
import Canon.Lemmas.TensorCat.SemisimpleSplitting
import Canon.Lemmas.TensorCat.ZeroBimodule
import Canon.TensorCat.Ribbon
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# The zero category as a braided monoidal category

The category `TensorCat.ZeroCat` with one object and one morphism has exactly one monoidal
structure, one braiding and one choice of duals.  With them it is a multifusion category over
every field (`TensorCat.ZeroCat.isMultifusion`): it has no simple object and its unit object
is a zero object.  The identity of its identity functor is a ribbon structure
(`TensorCat.ZeroCat.isRibbon_refl`).  It is the empty direct sum of fusion categories.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

namespace ZeroCat

/-- The only isomorphism between two objects of the zero category. -/
def iso (x y : ZeroCat.{v, u}) : x ≅ y where
  hom := PUnit.unit
  inv := PUnit.unit
  hom_inv_id := Subsingleton.elim _ _
  inv_hom_id := Subsingleton.elim _ _

/-- The monoidal structure of the zero category. -/
instance monoidalCategory : MonoidalCategory ZeroCat.{v, u} where
  tensorObj _ _ := default
  whiskerLeft _ _ _ _ := PUnit.unit
  whiskerRight _ _ := PUnit.unit
  tensorHom _ _ := PUnit.unit
  tensorUnit := default
  associator _ _ _ := iso _ _
  leftUnitor _ := iso _ _
  rightUnitor _ := iso _ _
  tensorHom_def := by intros; exact Subsingleton.elim _ _
  id_tensorHom_id := by intros; exact Subsingleton.elim _ _
  tensorHom_comp_tensorHom := by intros; exact Subsingleton.elim _ _
  whiskerLeft_id := by intros; exact Subsingleton.elim _ _
  id_whiskerRight := by intros; exact Subsingleton.elim _ _
  associator_naturality := by intros; exact Subsingleton.elim _ _
  leftUnitor_naturality := by intros; exact Subsingleton.elim _ _
  rightUnitor_naturality := by intros; exact Subsingleton.elim _ _
  pentagon := by intros; exact Subsingleton.elim _ _
  triangle := by intros; exact Subsingleton.elim _ _

/-- The braiding of the zero category. -/
instance braidedCategory : BraidedCategory ZeroCat.{v, u} where
  braiding _ _ := iso _ _
  braiding_naturality_right := by intros; exact Subsingleton.elim _ _
  braiding_naturality_left := by intros; exact Subsingleton.elim _ _
  hexagon_forward := by intros; exact Subsingleton.elim _ _
  hexagon_reverse := by intros; exact Subsingleton.elim _ _

/-- Any two objects of the zero category are in duality. -/
@[instance_reducible]
def exactPairing (x y : ZeroCat.{v, u}) : ExactPairing x y where
  coevaluation' := PUnit.unit
  evaluation' := PUnit.unit
  coevaluation_evaluation' := Subsingleton.elim _ _
  evaluation_coevaluation' := Subsingleton.elim _ _

/-- Every object of the zero category is its own right dual. -/
instance rightRigidCategory : RightRigidCategory ZeroCat.{v, u} where
  rightDual x := { rightDual := x, exact := exactPairing x x }

/-- Every object of the zero category is its own left dual. -/
instance leftRigidCategory : LeftRigidCategory ZeroCat.{v, u} where
  leftDual x := { leftDual := x, exact := exactPairing x x }

/-- The zero category is rigid. -/
instance rigidCategory : RigidCategory ZeroCat.{v, u} where

/-- The tensor product of the zero category is additive in each variable. -/
instance monoidalPreadditive : MonoidalPreadditive ZeroCat.{v, u} where
  whiskerLeft_zero := by intros; exact Subsingleton.elim _ _
  zero_whiskerRight := by intros; exact Subsingleton.elim _ _
  whiskerLeft_add := by intros; exact Subsingleton.elim _ _
  add_whiskerRight := by intros; exact Subsingleton.elim _ _

/-- The tensor product of the zero category is linear in each variable over every semiring. -/
instance monoidalLinear (k : Type w) [Semiring k] : MonoidalLinear k ZeroCat.{v, u} where
  whiskerLeft_smul := by intros; exact Subsingleton.elim _ _
  smul_whiskerRight := by intros; exact Subsingleton.elim _ _

/-- The zero category is a multifusion category over every field, with no simple object. -/
theorem isMultifusion (k : Type w) [Field k] : IsMultifusion k ZeroCat.{v, u} where
  toIsLocallyFinite := (isFiniteAbelian k).toIsLocallyFinite
  rigid := ⟨inferInstance⟩
  monoidalPreadditiveB := inferInstance
  monoidalLinear := inferInstance
  isSemisimpleObject x := isSemisimpleObject_of_isZero (isZero x)
  enoughProjectives := (isFiniteAbelian k).enoughProjectives
  finite_simples := (isFiniteAbelian k).finite_simples

/-- The identity of the identity functor of the zero category is a ribbon structure. -/
theorem isRibbon_refl : IsRibbon (Iso.refl (𝟭 ZeroCat.{v, u})) :=
  ⟨fun _ _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩

end ZeroCat

end TensorCat
