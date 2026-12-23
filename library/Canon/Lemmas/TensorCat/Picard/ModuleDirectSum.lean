/-
The direct sum of a semisimple module category with itself.
-/
import Canon.Lemmas.SemisimpleAbelian.Fusion
import Canon.Lemmas.SemisimpleAbelian.Indecomposable
import Canon.Lemmas.TensorCat.SquareAction
import Canon.TensorCat.Picard.ModuleCat

/-!
# The direct sum `M ⊕ M` of a module category

* `TensorCat.SemisimpleModuleCat.isSemisimple_square`: pairs in a semisimple category form a
  semisimple category.
* `TensorCat.SemisimpleModuleCat.square`: `M ⊕ M` with the componentwise action, again a finite
  semisimple module category.
-/

namespace TensorCat.SemisimpleModuleCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction

universe w v u

attribute [local instance] Square.preadditive Square.linear Square.leftAction

variable {k : Type w} [Field k] {C : FinTensorCat.{w, v, u} k} (M : SemisimpleModuleCat k C)

/-- Pairs in a finite semisimple category form a semisimple category. -/
theorem isSemisimple_square : IsSemisimple (M.carrier × M.carrier) := by
  have := M.isFiniteAbelian
  have : IsFiniteAbelian k (M.carrier × M.carrier) :=
      Square.isFiniteAbelian (k := k) (M := M.carrier)
  have := SemisimpleAbelian.isIdempotentComplete_of_isLocallyFinite k
    (C := M.carrier × M.carrier)
  refine SemisimpleAbelian.isSemisimple_of_regular k ?_ fun X =>
    IsLocallyFinite.finite_hom X X
  intro X Y f
  obtain ⟨g, hg⟩ := SemisimpleAbelian.exists_regular_of_isSemisimple k f.1
  obtain ⟨g', hg'⟩ := SemisimpleAbelian.exists_regular_of_isSemisimple k f.2
  exact ⟨(g, g'), Prod.ext hg hg'⟩

/-- The direct sum `M ⊕ M`, with `c ⊙ₗ (m, m') = (c ⊙ₗ m, c ⊙ₗ m')`. -/
abbrev square : SemisimpleModuleCat k C :=
  haveI := M.isFiniteAbelian
  { carrier := M.carrier × M.carrier
    isFiniteAbelian := Square.isFiniteAbelian (k := k) (M := M.carrier)
    isSemisimple := M.isSemisimple_square
    leftAction_bilinear :=
      Square.isRightExactBilinear_leftAction k C.carrier M.carrier M.leftAction_bilinear }

/-- The action on a direct sum is componentwise. -/
theorem square_actionObj (c : C.carrier) (m m' : M.carrier) :
    (c ⊙ₗ ((m, m') : M.square.carrier) : M.square.carrier) = (c ⊙ₗ m, c ⊙ₗ m') :=
  rfl

end TensorCat.SemisimpleModuleCat
