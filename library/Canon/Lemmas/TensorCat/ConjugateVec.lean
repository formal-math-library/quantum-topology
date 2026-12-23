import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Monoidal.Action.Basic
import Mathlib.LinearAlgebra.Complex.Module

/-!
# Complex vector spaces with the conjugate scalars

The category of finite-dimensional complex vector spaces with the scalars of its morphisms
conjugated, acted on by the vector spaces through the tensor product.

## Main definitions

* `TensorCat.ConjugateVec`: this category, a witness that linearity of a module functor counts.
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace TensorCat

/-- The complex vector spaces, in which a scalar acts as its conjugate. -/
def ConjugateVec : Type 1 := FGModuleCat.{0} ℂ

/-- The category structure of the copy. -/
instance ConjugateVec.category : Category.{0} ConjugateVec :=
  inferInstanceAs (Category.{0} (FGModuleCat.{0} ℂ))

/-- The additive structure of the copy. -/
instance ConjugateVec.preadditive : Preadditive ConjugateVec :=
  inferInstanceAs (Preadditive (FGModuleCat.{0} ℂ))

/-- The underlying vector space. -/
def ConjugateVec.toVec (X : ConjugateVec) : FGModuleCat.{0} ℂ := X

/-- The conjugate scalars. -/
instance ConjugateVec.linear : Linear ℂ ConjugateVec where
  homModule X Y := Module.compHom (X.toVec ⟶ Y.toVec) (starRingEnd ℂ)
  smul_comp X Y Z r f g :=
    Linear.smul_comp (C := FGModuleCat.{0} ℂ) X.toVec Y.toVec Z.toVec (starRingEnd ℂ r) f g
  comp_smul X Y Z f r g :=
    Linear.comp_smul (C := FGModuleCat.{0} ℂ) X.toVec Y.toVec Z.toVec f (starRingEnd ℂ r) g

/-- The tensor product as an action on the copy. -/
instance ConjugateVec.action : MonoidalLeftAction (FGModuleCat.{0} ℂ) ConjugateVec :=
  inferInstanceAs (MonoidalLeftAction (FGModuleCat.{0} ℂ) (FGModuleCat.{0} ℂ))

end TensorCat

end
