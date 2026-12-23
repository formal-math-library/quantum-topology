/-
Duals, pivotal structures and traces in full monoidal subcategories.
-/
import Canon.TensorCat.Pivotal
import Mathlib.CategoryTheory.Monoidal.Subcategory

/-!
# Rigid and pivotal structures on full monoidal subcategories

Let `P` be a class of objects of a monoidal category `C` that contains the unit object and is
closed under tensor products, so that Mathlib makes `P.FullSubcategory` a monoidal category.

* An exact pairing of the underlying objects is an exact pairing in the subcategory
  (`ObjectProperty.exactPairingFullSubcategory`).
* If `C` is right rigid and `P` contains the right dual of each of its objects, the subcategory
  is right rigid with the duals of `C` (`ObjectProperty.rightRigidFullSubcategory`).
* A pivotal structure of `C` then restricts to the subcategory
  (`ObjectProperty.pivotalFullSubcategory`), the traces of an endomorphism are the same
  in both categories, and the subcategory is spherical when `C` is.

These are definitions for use in instances on particular subcategories; no instance is declared
here.
-/

universe v u

namespace CategoryTheory

open MonoidalCategory

namespace ObjectProperty

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  (P : ObjectProperty C) [P.IsMonoidal]

/-- An exact pairing between the underlying objects of two objects of a full monoidal
subcategory is an exact pairing in the subcategory, with the same coevaluation and
evaluation. -/
@[instance_reducible]
def exactPairingFullSubcategory (X Y : P.FullSubcategory) [ExactPairing X.obj Y.obj] :
    ExactPairing X Y where
  coevaluation' := ObjectProperty.homMk (η_ X.obj Y.obj)
  evaluation' := ObjectProperty.homMk (ε_ X.obj Y.obj)
  coevaluation_evaluation' := by
    ext
    exact ExactPairing.coevaluation_evaluation X.obj Y.obj
  evaluation_coevaluation' := by
    ext
    exact ExactPairing.evaluation_coevaluation X.obj Y.obj

section RightRigid

variable [RightRigidCategory C] (h : ∀ X : C, P X → P (Xᘁ))

/-- A full monoidal subcategory of a right rigid category that contains the right dual of
each of its objects is right rigid, with the duals, coevaluations and evaluations of the
ambient category. -/
@[instance_reducible]
def rightRigidFullSubcategory : RightRigidCategory P.FullSubcategory where
  rightDual X :=
    { rightDual := ⟨(X.obj)ᘁ, h X.obj X.property⟩
      exact := P.exactPairingFullSubcategory X ⟨(X.obj)ᘁ, h X.obj X.property⟩ }

/-- The right dual of an object of the subcategory is the right dual of the underlying object. -/
theorem rightDual_obj (X : P.FullSubcategory) :
    letI := P.rightRigidFullSubcategory h
    (Xᘁ).obj = (X.obj)ᘁ :=
  rfl

/-- The right mate of a morphism of the subcategory is the right mate of the underlying
morphism. -/
theorem rightAdjointMate_hom {X Y : P.FullSubcategory} (f : X ⟶ Y) :
    letI := P.rightRigidFullSubcategory h
    (rightAdjointMate f).hom = rightAdjointMate f.hom :=
  rfl

/-- The comparison of double duals of a tensor product in the subcategory is the one of the
ambient category. -/
theorem doubleDualTensorHom_hom (X Y : P.FullSubcategory) :
    letI := P.rightRigidFullSubcategory h
    (doubleDualTensorHom X Y).hom = doubleDualTensorHom X.obj Y.obj :=
  rfl

end RightRigid

section Pivotal

variable [RightRigidCategory C] [PivotalCategoryB C] (h : ∀ X : C, P X → P (Xᘁ))

/-- The pivotal structure of a pivotal category restricts to a full monoidal subcategory that
contains the right dual of each of its objects: the pivotal isomorphism of an object of the
subcategory is that of the underlying object. -/
@[instance_reducible]
def pivotalFullSubcategory :
    letI := P.rightRigidFullSubcategory h
    PivotalCategoryB P.FullSubcategory :=
  letI := P.rightRigidFullSubcategory h
  { pivotalIso := fun X => P.isoMk (PivotalCategoryB.pivotalIso X.obj)
    pivotalIso_naturality := fun f => by
      ext
      exact PivotalCategoryB.pivotalIso_naturality f.hom
    pivotalIso_tensor := fun X Y => by
      ext
      exact PivotalCategoryB.pivotalIso_tensor X.obj Y.obj }

/-- The left trace of an endomorphism in the subcategory is its left trace in the ambient
category. -/
theorem leftTrace_hom {X : P.FullSubcategory} (f : X ⟶ X) :
    letI := P.rightRigidFullSubcategory h
    letI := P.pivotalFullSubcategory h
    (PivotalCategoryB.leftTrace f).hom = PivotalCategoryB.leftTrace f.hom :=
  rfl

/-- The right trace of an endomorphism in the subcategory is its right trace in the ambient
category. -/
theorem rightTrace_hom {X : P.FullSubcategory} (f : X ⟶ X) :
    letI := P.rightRigidFullSubcategory h
    letI := P.pivotalFullSubcategory h
    (PivotalCategoryB.rightTrace f).hom = PivotalCategoryB.rightTrace f.hom :=
  rfl

/-- The dimension of an object of the subcategory is the dimension of the underlying object. -/
theorem dim_hom (X : P.FullSubcategory) :
    letI := P.rightRigidFullSubcategory h
    letI := P.pivotalFullSubcategory h
    (PivotalCategoryB.dim X).hom = PivotalCategoryB.dim X.obj :=
  rfl

/-- A full monoidal subcategory of a spherical category that contains the right dual of each
of its objects is spherical for the restricted pivotal structure. -/
theorem isSpherical_fullSubcategory [IsSpherical C] :
    letI := P.rightRigidFullSubcategory h
    letI := P.pivotalFullSubcategory h
    IsSpherical P.FullSubcategory := by
  let _ := P.rightRigidFullSubcategory h
  let _ := P.pivotalFullSubcategory h
  refine ⟨fun {X} f => ?_⟩
  ext
  exact IsSpherical.leftTrace_eq_rightTrace f.hom

end Pivotal

end ObjectProperty

end CategoryTheory
