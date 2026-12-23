import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.CellCollage
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.CollageInverse
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.CollagePointHom
import Mathlib.CategoryTheory.Monoidal.Rigid.OfEquivalence
import Mathlib.CategoryTheory.Monoidal.Transport

/-!
# Every diagram on a point is that of a finite tensor category

A coded rigid tensor category with its objects lifted by one universe is a finite tensor category
whose code is equivalent to it, so every diagram of the Morita 3-category on `[0]` is equivalent to
that of a finite tensor category.

See more: Douglas, Schommer-Pries, Snyder, *Dualizable tensor categories*, Section 2.2.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory Simplicial

namespace Canon

universe w

variable {k : Type w} [Field k] (A : FiniteCode k)
  [MonoidalCategory A.Obj] [MonoidalPreadditive A.Obj] [MonoidalLinear k A.Obj]
  [RigidCategory A.Obj]

/-- The tensor structure of a code on its lift. -/
instance FiniteCode.carrierMonoidal : MonoidalCategory A.Carrier :=
  Monoidal.transport A.carrierEquivalence.symm

instance : A.down.Monoidal :=
  inferInstanceAs (Monoidal.equivalenceTransported A.carrierEquivalence.symm).inverse.Monoidal

/-- The finite tensor category of a coded rigid tensor category, one universe up. -/
def FiniteTensorCat.ofCode : FiniteTensorCat.{w, w, w + 1} k where
  carrier := A.Carrier
  monoidalPreadditive := monoidalPreadditive_of_faithful A.down
  monoidalLinear :=
    letI := monoidalPreadditive_of_faithful A.down
    MonoidalLinear.ofFaithful k A.down
  rigid := rigidCategoryOfEquivalence (F := A.down) A.down.asEquivalence.toAdjunction

/-- Forgetting the lift, on the finite tensor category of a code. -/
def FiniteTensorCat.downOfCode : (ofCode A).carrier ⥤ A.Obj :=
  A.down

instance : (FiniteTensorCat.downOfCode A).Monoidal :=
  inferInstanceAs (Monoidal.equivalenceTransported A.carrierEquivalence.symm).inverse.Monoidal

instance : (FiniteTensorCat.downOfCode A).IsEquivalence :=
  inferInstanceAs A.down.IsEquivalence

/-- The code of the finite tensor category of a code decodes to that code. -/
def FiniteTensorCat.decodeOfCode : (ofCode A).code.Obj ⥤ A.Obj :=
  (ofCode A).decode ⋙ downOfCode A

instance : (FiniteTensorCat.decodeOfCode A).Monoidal :=
  inferInstanceAs ((FiniteTensorCat.ofCode A).decode ⋙ FiniteTensorCat.downOfCode A).Monoidal

instance : (FiniteTensorCat.decodeOfCode A).IsEquivalence :=
  inferInstanceAs ((FiniteTensorCat.ofCode A).decode ⋙ FiniteTensorCat.downOfCode A).IsEquivalence

theorem FiniteTensorCat.isRightExactLinear_decodeOfCode :
    IsRightExactLinear k (decodeOfCode A) :=
  IsRightExactLinear.comp (ofCode A).isRightExactLinear_decode
    ⟨inferInstanceAs A.carrierEquivalence.functor.Additive,
      inferInstanceAs (A.carrierEquivalence.functor.Linear k),
      inferInstanceAs (PreservesFiniteColimits A.carrierEquivalence.functor)⟩

/-- Every diagram of the Morita 3-category on a point is equivalent to that of a finite tensor
category. -/
theorem exists_collageHom_point (B : CollageData k ⦋0⦌) (hB : B.IsMoritaDiagram) :
    ∃ S : FiniteTensorCat.{w, w, w + 1} k, Nonempty (CollageHom B S.collage) := by
  let := B.monoidal 0
  let := B.monoidalPreadditive 0
  have := B.monoidalLinear 0
  have : ∀ X : B.Cell 0 0 le_rfl, PreservesFiniteColimits (tensorLeft X) :=
    fun X ↦ (B.rightExactLinear_left le_rfl le_rfl X).preservesFiniteColimits
  have : ∀ X : B.Cell 0 0 le_rfl, PreservesFiniteColimits (tensorRight X) :=
    fun X ↦ (B.rightExactLinear_right le_rfl le_rfl X).preservesFiniteColimits
  let := (hB.rigid 0).some
  let S := FiniteTensorCat.ofCode (B.hom 0 0 le_rfl)
  let G := FiniteTensorCat.decodeOfCode (B.hom 0 0 le_rfl)
  let H : CollageHom S.collage (Collage.point (B.hom 0 0 le_rfl)) :=
    Collage.pointMap G (FiniteTensorCat.isRightExactLinear_decodeOfCode _)
  have : ∀ i j h, (H.app i j h).IsEquivalence := fun _ _ _ ↦ inferInstanceAs G.IsEquivalence
  refine ⟨S, ?_⟩
  rw [Collage.eq_point B]
  exact ⟨H.inverse⟩

end Canon

end
