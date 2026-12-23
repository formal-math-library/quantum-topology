import Canon.CobordismSingularities.Structured.Evaluation
import Canon.Lemmas.CobordismSingularities.LoopFibres
import Canon.StandardForms.AnySize.LoopTheories

/-!
# The arrows of theories with free boundary

The value of a theory with free boundary at the half-interval is an arrow out of the unit.  The
product of the half-interval with the link at a smoothed frame is the cone on the link.

## Main definitions

* `StandardForms.AnySize.halfInterval X`: the half-interval among the products with the cube.
* `StandardForms.AnySize.arrowAt X s`: the arrow at a vertex `s` of a family of arrows.
* `StandardForms.AnySize.arrowCell X C`: the cell under an arrow out of the unit.
* `StandardForms.AnySize.arrowOf X C`: the arrow of a theory.
-/

universe w

open CategoryTheory MonoidalCategory Simplicial Opposite
open HigherCat HigherBord CobordismLurie CobordismSingularities

namespace StandardForms.AnySize

variable {n k : ℕ} (X : StructuredSingularityDatum n (k + 1))

/-- The direction of the half-interval. -/
abbrev arrowDirection : Fin n := ⟨k, by have := X.length_le; omega⟩

/-- The half-interval among the products of manifolds with free boundary with the cube. -/
noncomputable abbrev halfInterval : ((boundarySuspension k (n - (k + 1)) X.length_eq).obj
    ((1 : ℕ), op (morphismIndex n (k + 1)))).X _⦋0⦌ :=
  ((halfIntervalSuspensionCell k (n - (k + 1)) X.length_eq).app
    ((1 : ℕ), op (morphismIndex n (k + 1)))).app (op ⦋0⦌)
      (LoopFibres.generator _ (LoopFibres.not_outOfUnit_id (arrowDirection X)))

/-- The product of the half-interval with the link at a smoothed frame is the cone on the link. -/
theorem productBdry_halfInterval (s : X.smoothFrames _⦋0⦌) :
    (X.productBdry ((1 : ℕ), op (morphismIndex n (k + 1)))).app (op ⦋0⦌) (halfInterval X, s) =
      X.cone s :=
  rfl

/-- The arrow at a vertex `s` of a family of arrows out of the unit over a small space. -/
noncomputable abbrev arrowAt {C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n} {S : SSet.{0}}
    (s : S _⦋0⦌) (η : ((ihom (liftSSet.{w} S)).obj (loopUnitArrows (arrowDirection X) C)) _⦋0⦌) :
    (loopUnitArrows (arrowDirection X) C) _⦋0⦌ :=
  Functor.HomObj.app η (op ⦋0⦌) (𝟙 _) (ULift.up s)

variable (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n)

/-- The cell under an arrow out of the unit. -/
noncomputable abbrev arrowCell : loopUnitArrows (arrowDirection X) C ⟶
    (C.obj (1 : ℕ)).obj (op (morphismIndex n (k + 1))) :=
  coherentNat.evalAt (G := Functor.uncurry.obj C)
    (((1 : ℕ), op (morphismIndex n (k + 1))) : SegalGamma × _)
    (LoopFibres.generator _ (LoopFibres.not_outOfUnit_id (arrowDirection X)))

/-- The arrow of a theory with free boundary: the cell under its value at the half-interval. -/
noncomputable abbrev arrowOf : (liftedBoundaryLoopTheories k (n - (k + 1)) X.length_eq C).X ⟶
    (C.obj (1 : ℕ)).obj (op (morphismIndex n (k + 1))) :=
  liftedEvalLoopHalfInterval k (n - (k + 1)) X.length_eq C ≫ arrowCell X C

/-- The arrow of a theory is its value at the lift of the half-interval. -/
theorem arrowOf_eq : arrowOf X C = coherentNat.evalAt
    (F := liftDiagram.{w} (boundarySuspension k (n - (k + 1)) X.length_eq))
    ((1 : ℕ), op (morphismIndex n (k + 1))) (ULift.up (halfInterval X)) :=
  coherentNat.precomp_evalAt (liftCell.{w}
    (halfIntervalSuspensionCell k (n - (k + 1)) X.length_eq)) _ _

end StandardForms.AnySize
