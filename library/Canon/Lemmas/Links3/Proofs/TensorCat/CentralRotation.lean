import Canon.Lemmas.Links3.Proofs.Category.GeneralizedIndicator
import Canon.Other.Proofs.Lemmas.Category.FSIndicator.Rotation
import Canon.Published3.TensorCat.CentralRotation

/-!
# Rotation around an object of the Drinfeld centre

The proofs on the generalized Frobenius–Schur indicators bend the first tensor factor of a morphism
around an object of the Drinfeld centre, and the last factor back.  These are the official
rotations, for the same pivotal structure.

## Main results

* `Published3.Links.CentralRotation.bend_eq`, `Published3.Links.CentralRotation.unbend_eq`: the
  rotation and its inverse.
* `Published3.Links.CentralRotation.conj_rotationUnit`: the rotation operator on the morphisms to a
  tensor power.
-/

open CategoryTheory MonoidalCategory

namespace Published3.Links.CentralRotation

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] (X : Center C)

/-- **The rotation**, which takes the first factor to the last place. -/
theorem bend_eq {V W : C} (f : X.1 ⟶ V ⊗ W) :
    letI := PivotalCategoryB.toOther C
    Canon.FSRotation.bend X.2 f = centralRotate X f :=
  letI := PivotalCategoryB.toOther C
  (Canon.FSRotation.slide_associator X.2 f).symm

/-- **The inverse rotation**, which takes the last factor to the first place. -/
theorem unbend_eq {V W : C} (g : X.1 ⟶ W ⊗ V) :
    letI := PivotalCategoryB.toOther C
    Canon.FSRotation.unbend X.2 g = centralRotateBack X g :=
  letI := PivotalCategoryB.toOther C
  (Canon.FSRotation.rightPartialTrace_associator_inv X.2 g).symm

/-- **The rotation operator** on the morphisms to a tensor power, along the identification of the
two versions of the tensor powers. -/
theorem conj_rotationUnit (k : Type w) [Field k] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C] (V : C) (n : ℕ) :
    letI := PivotalCategoryB.toOther C
    (GeneralizedIndicator.powerEquiv k X V (n + 1)).conj
      (Canon.FSRotation.rotationUnit k X V n : Module.End k _) = centralRotation k X V n :=
  GeneralizedIndicator.conj_rotateForward k X V (n + 1)

end Published3.Links.CentralRotation
