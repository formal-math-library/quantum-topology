/-
Evaluation of framed theories at the point is evaluation at a cell.
-/
import Canon.CobordismLurie.AnyUniverse

/-!
# Evaluation at the point as evaluation at a cell

A symmetric monoidal functor out of a bordism category can be evaluated at a cell of any
multi-index, by `HigherCat.symmMonoidalFun.evalAt`.  Evaluation of framed theories at the point,
as in `CobordismLurie.liftedEvalPoint`, is the case of the multi-index `(0, …, 0)` and of the point
with its standard framing.

## Main statements

* `SharedLemmasB.EvaluationAtPoint.liftedEvalPoint_eq_evalAt`.
-/

open CategoryTheory CobordismLurie HigherBord HigherCat Opposite

universe w

namespace SharedLemmasB.EvaluationAtPoint

/-- Evaluation of framed theories at the point is evaluation at the point as a cell of the
multi-index `(0, …, 0)` of the framed bordisms. -/
theorem liftedEvalPoint_eq_evalAt (n : ℕ) (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n) :
    liftedEvalPoint n C = symmMonoidalFun.evalAt (A := liftGamma.{w} (PBordFrGamma n n)) C
      (op (zeroIndex n)) (ULift.up (PBordFrGamma.point n)) :=
  symmMonoidalFun.evalObj_eq C _

end SharedLemmasB.EvaluationAtPoint
