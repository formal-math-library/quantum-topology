import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.CategoryTheory.Monoidal.Subcategory

/-!
# Exact pairings in full monoidal subcategories

An exact pairing between objects of a full monoidal subcategory in the ambient category is one in
the subcategory.
-/

open CategoryTheory MonoidalCategory ObjectProperty

namespace Canon

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (P : ObjectProperty C) [P.IsMonoidal]

/-- The exact pairing in a full monoidal subcategory given by one in the ambient category. -/
@[implicit_reducible]
def fullSubcategoryExactPairing {X Y : P.FullSubcategory} [ExactPairing X.obj Y.obj] :
    ExactPairing X Y where
  evaluation' := homMk (ε_ X.obj Y.obj)
  coevaluation' := homMk (η_ X.obj Y.obj)
  evaluation_coevaluation' := by
    ext; exact ExactPairing.evaluation_coevaluation X.obj Y.obj
  coevaluation_evaluation' := by
    ext; exact ExactPairing.coevaluation_evaluation X.obj Y.obj

end Canon
