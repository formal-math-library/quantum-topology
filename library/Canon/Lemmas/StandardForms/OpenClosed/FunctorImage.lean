/-
The images of the generators of 2Cob^ext in a symmetric monoidal category.
-/
import Canon.Bordism.OpenClosed.TQFT
import Canon.Lemmas.Frobenius.OpenClosed.FreeEquivalence
import Canon.Lemmas.OpenClosedTFT.Relations.WordGenerators

/-!
# The Frobenius objects of an open-closed theory

A symmetric monoidal functor out of `2Cob^ext` carries the circle and the interval, with their
generating morphisms, to a commutative and a symmetric Frobenius object joined by a central
homomorphism of monoids.

## Main results

* `StandardForms.OpenClosed.exists_frobeniusObj_image`.
* `StandardForms.OpenClosed.zipper_central`.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped CategoryTheory.Obj

attribute [local instance] Functor.obj.instComonObj FrobeniusObj.map

universe v u

namespace StandardForms.OpenClosed

open OpenClosedWord

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [SymmetricCategory V]
  (Z : OpenClosedTQFT V)

/-- The images of the generators make the closed states a commutative and the open states a
symmetric Frobenius object, and the image of the zipper a homomorphism of monoids between
them. -/
theorem exists_frobeniusObj_image :
    ∃ (fC : FrobeniusObj (Z.obj circle)) (fA : FrobeniusObj (Z.obj interval)),
      (fC.mul = μ Z.toFunctor circle circle ≫ Z.map pantsHom ∧
        fC.one = ε Z.toFunctor ≫ Z.map discHom ∧
        fC.comul = Z.map copantsHom ≫ δ Z.toFunctor circle circle ∧
        fC.counit = Z.map capHom ≫ η Z.toFunctor) ∧
      (fA.mul = μ Z.toFunctor interval interval ≫ Z.map mergeHom ∧
        fA.one = ε Z.toFunctor ≫ Z.map halfDiscHom ∧
        fA.comul = Z.map splitHom ≫ δ Z.toFunctor interval interval ∧
        fA.counit = Z.map halfDiscCapHom ≫ η Z.toFunctor) ∧
      IsCommMonObj (Z.obj circle) ∧ IsSymmetricFrobeniusObj (Z.obj interval) ∧
      IsMonHom (Z.map zipperHom) := by
  let P := planarGenerators.knowledgeable.imageObj Z.toFunctor
  refine ⟨P.frobC, P.frobA, ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, P.commC, P.symmA, ?_⟩
  exact P.isKnowledgeable.toIsMonHom

/-- The image of the zipper takes values in the centre of the open states: multiplying by it
from the left is multiplying by it from the right after the symmetry. -/
theorem zipper_central :
    Z.map zipperHom ▷ Z.obj interval ≫ μ Z.toFunctor interval interval ≫ Z.map mergeHom =
      (β_ (Z.obj circle) (Z.obj interval)).hom ≫ Z.obj interval ◁ Z.map zipperHom ≫
        μ Z.toFunctor interval interval ≫ Z.map mergeHom := by
  let P := planarGenerators.knowledgeable.imageObj Z.toFunctor
  have h := P.isKnowledgeable.knowledge
  rw [← BraidedCategory.braiding_naturality_left_assoc]
  exact h

end StandardForms.OpenClosed
