/-
The extension of scalars of a rigid linear monoidal category is rigid.
-/
import Canon.Lemmas.TensorCat.ScalarExt.Monoidal
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Duals in the extension of scalars of a linear monoidal category

Let `C` be a `k`-linear monoidal category with bilinear tensor product and `L` a commutative
`k`-algebra.  The images in the extension of scalars `TensorCat.ScalarExt k L C` of the
coevaluation and of the evaluation of an exact pairing of `C` form an exact pairing.  So an
object of the extension of scalars has a right (left) dual as soon as its underlying object has
one, and the extension of scalars of a rigid category is rigid.

## Main definitions and results

* `TensorCat.ScalarExt.exactPairing`: the image of an exact pairing.
* `TensorCat.ScalarExt.rigidCategory`: the extension of scalars of a rigid category is rigid.
-/

universe w w' v u

namespace TensorCat.ScalarExt

open CategoryTheory MonoidalCategory

variable {k : Type w} [CommRing k] {L : Type w'} [CommRing L] [Algebra k L] {C : Type u}
  [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The embedding into the extension of scalars carries left whiskerings to left
whiskerings. -/
theorem embedding_map_whiskerLeft (X : C) {Y Z : C} (f : Y ⟶ Z) :
    (embedding k L C).map (X ◁ f) = (embedding k L C).obj X ◁ (embedding k L C).map f :=
  (whiskerLeft_homMk _ 1 f).symm

/-- The embedding into the extension of scalars carries right whiskerings to right
whiskerings. -/
theorem embedding_map_whiskerRight {X Y : C} (f : X ⟶ Y) (Z : C) :
    (embedding k L C).map (f ▷ Z) = (embedding k L C).map f ▷ (embedding k L C).obj Z :=
  (homMk_whiskerRight 1 f _).symm

/-- The image in the extension of scalars of an exact pairing `(X, Y)` of `C`: the coevaluation
and the evaluation are the images of those of `(X, Y)`. -/
@[reducible]
noncomputable def exactPairing (X Y : C) [ExactPairing X Y] :
    ExactPairing ((embedding k L C).obj X) ((embedding k L C).obj Y) where
  coevaluation' := (embedding k L C).map (η_ X Y)
  evaluation' := (embedding k L C).map (ε_ X Y)
  coevaluation_evaluation' := by
    have h := congrArg (embedding k L C).map (ExactPairing.coevaluation_evaluation X Y)
    rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, embedding_map_whiskerLeft,
      embedding_map_whiskerRight] at h
    exact h
  evaluation_coevaluation' := by
    have h := congrArg (embedding k L C).map (ExactPairing.evaluation_coevaluation X Y)
    rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, embedding_map_whiskerLeft,
      embedding_map_whiskerRight] at h
    exact h

/-- An object of the extension of scalars whose underlying object has a right dual has a right
dual: the right dual of the underlying object. -/
noncomputable instance hasRightDual (X : ScalarExt k L C) [HasRightDual X.obj] :
    HasRightDual X where
  rightDual := ⟨(X.obj)ᘁ⟩
  exact := exactPairing X.obj (X.obj)ᘁ

/-- An object of the extension of scalars whose underlying object has a left dual has a left
dual: the left dual of the underlying object. -/
noncomputable instance hasLeftDual (X : ScalarExt k L C) [HasLeftDual X.obj] :
    HasLeftDual X where
  leftDual := ⟨ᘁ(X.obj)⟩
  exact := exactPairing (ᘁ(X.obj)) X.obj

/-- The extension of scalars of a right rigid category is right rigid. -/
noncomputable instance rightRigidCategory [RightRigidCategory C] :
    RightRigidCategory (ScalarExt k L C) where

/-- The extension of scalars of a left rigid category is left rigid. -/
noncomputable instance leftRigidCategory [LeftRigidCategory C] :
    LeftRigidCategory (ScalarExt k L C) where

/-- The extension of scalars of a rigid category is rigid. -/
noncomputable instance rigidCategory [RigidCategory C] : RigidCategory (ScalarExt k L C) where

end TensorCat.ScalarExt
