/-
Non-degenerate pairings as evaluations of exact pairings.
-/
import Canon.CategoryTheory.Monoidal.AlgebraObject.Commutative
import Canon.Lemmas.TensorCat.NondegeneratePairing

/-!
# Non-degenerate pairings of an object with itself

* `TensorCat.isNondegeneratePairing_iff_isEvaluation`: a pairing has invertible transpose
  exactly when it is the evaluation of an exact pairing of the object with itself.
-/

universe v u

namespace TensorCat

open CategoryTheory MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The transpose of a pairing is invertible exactly when the pairing is the evaluation of an
exact pairing of the object with itself. -/
theorem isNondegeneratePairing_iff_isEvaluation {F : C} [HasRightDual F]
    (ω : F ⊗ F ⟶ 𝟙_ C) :
    IsNondegeneratePairing ω ↔ MonoidalCategory.IsNondegeneratePairing ω :=
  isNondegeneratePairing_iff_exists_exactPairing ω

end TensorCat
