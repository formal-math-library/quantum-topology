/-
The category of vector spaces as a linear bicategory with one object.
-/
import Canon.CategoryTheory.Bicategory.Linear.BicategoryLinear
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Bicategory.SingleObj
import Mathlib.CategoryTheory.Limits.Preserves.Finite
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# The delooping of the category of vector spaces

The category of vector spaces over a field `k` is a `k`-linear bicategory with one object, whose
composition is the tensor product and is right exact in each variable.
-/

universe u

namespace Published3.Links.VectorSpaceDelooping

open CategoryTheory Bicategory MonoidalCategory Limits

variable (k : Type u) [Field k] (a b c : MonoidalSingleObj (ModuleCat.{u} k))

/-- The morphisms of vector spaces form abelian groups. -/
@[instance_reducible]
def preadditive : Preadditive (a ⟶ b) :=
  inferInstanceAs (Preadditive (ModuleCat.{u} k))

attribute [local instance] preadditive

/-- The morphisms of vector spaces form vector spaces. -/
@[instance_reducible]
def linear : Linear k (a ⟶ b) :=
  inferInstanceAs (Linear k (ModuleCat.{u} k))

attribute [local instance] linear

instance hasZeroObject : HasZeroObject (a ⟶ b) :=
  inferInstanceAs (HasZeroObject (ModuleCat.{u} k))

instance hasFiniteColimits : HasFiniteColimits (a ⟶ b) :=
  inferInstanceAs (HasFiniteColimits (ModuleCat.{u} k))

instance bicategoryLinear : BicategoryLinear k (MonoidalSingleObj (ModuleCat.{u} k)) where
  whiskerLeft_add _ _ _ _ _ := MonoidalPreadditive.whiskerLeft_add (C := ModuleCat.{u} k) _ _
  whiskerLeft_smul _ _ _ _ _ := MonoidalLinear.whiskerLeft_smul (C := ModuleCat.{u} k) _ _ _
  add_whiskerRight _ _ _ := MonoidalPreadditive.add_whiskerRight (C := ModuleCat.{u} k) _ _
  smul_whiskerRight _ _ _ := MonoidalLinear.smul_whiskerRight (C := ModuleCat.{u} k) _ _ _

instance preservesFiniteColimits_precomp (f : a ⟶ b) : PreservesFiniteColimits (precomp c f) :=
  inferInstanceAs (PreservesFiniteColimits (tensorLeft (C := ModuleCat.{u} k) f))

instance preservesFiniteColimits_postcomp (g : b ⟶ c) : PreservesFiniteColimits (postcomp a g) :=
  preservesFiniteColimits_of_natIso
    (F := tensorLeft (C := ModuleCat.{u} k) g) (G := tensorRight (C := ModuleCat.{u} k) g)
    (BraidedCategory.tensorLeftIsoTensorRight (C := ModuleCat.{u} k) g)

/-- The dimension of a tensor product of two vector spaces is the product of the dimensions. -/
theorem finrank_tensorObj (V W : ModuleCat.{u} k) :
    Module.finrank k (V ⊗ W : ModuleCat.{u} k) = Module.finrank k V * Module.finrank k W :=
  Module.finrank_tensorProduct (R := k) (S := k) (M := V) (M' := W)

end Published3.Links.VectorSpaceDelooping
