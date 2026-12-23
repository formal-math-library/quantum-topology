import Canon.Bordism.Higher.PointEvaluation
import Canon.Lemmas.CobordismLurie.LiftedStructureGroup.Values

/-!
# Two evaluations at the framed point

`CobordismLurie.liftedEvalFibPoint` evaluates theories on the lifted fibrewise bounded framed
bordisms, `HigherBord.PBordFrGamma.evalPoint` theories on the uniformly bounded ones. For small
targets the first is restriction to the uniformly bounded bordisms followed by the second.
-/

open CategoryTheory Opposite HigherCat CobordismLurie

namespace SharedLemmasB.FramedPoint

/-- The map from a small `Γ`-object to its lift in the lowest universe. -/
def toLift {n : ℕ} (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) : A ⟶ liftGamma.{0} A where
  app m := { app := fun K => { app := fun _ => ↾ULift.up } }

/-- For a small target, evaluation at the framed point of theories on the lifted fibrewise bounded
framed bordisms is restriction to the uniformly bounded ones followed by the evaluation there. -/
theorem liftedEvalFibPoint_eq (n : ℕ) (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) :
    liftedEvalFibPoint n C =
      (funPrecomp (PBordFrGamma.toFib n n ≫ toLift (PBordFrFibGamma n n)) C).app
          (op (zeroIndex n)) ≫ HigherBord.PBordFrGamma.evalPoint n C :=
  (evalObj_comp_funPrecomp (PBordFrGamma.toFib n n ≫ toLift (PBordFrFibGamma n n)) C
    (HigherBord.PBordFrGamma.point n)).symm

end SharedLemmasB.FramedPoint
