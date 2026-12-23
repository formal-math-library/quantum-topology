import Canon.Lemmas.CobordismProgram.CalabiYau.EmptinessLift
import Canon.Lemmas.CobordismProgram.CalabiYau.TwoPointTarget
import Canon.Lemmas.StandardForms.AnySize.CutPaths
import Canon.Lemmas.StandardForms.AnySize.EmptinessValues
import Canon.Lemmas.StandardForms.AnySize.SmallDiscPairs

/-!
# Two pairs of a theory and a family of 2-morphisms

The theory that records where the bordisms are empty has values in the 2-category of the unit and
`Z`, with its 2-morphisms going upwards, and gives a pair there.  In the contractible 2-category
with two objects there is a pair that has another value on the composable pairs of 1-manifolds than
on all other bordisms.

## Main definitions

* `StandardForms.AnySize.emptinessPair E`: the first pair.
* `StandardForms.AnySize.twoPointPair E hC`: the second pair.

## Main results

* `StandardForms.AnySize.pairsSmall_emptinessPair`, `StandardForms.AnySize.pairsSmall_twoPointPair`:
  they are the small pairs of `CobordismProgram`.
* `StandardForms.AnySize.evalAt_emptinessPair`: the first pair starts at another 1-morphism than the
  identity and ends at the identity.
* `StandardForms.AnySize.edgeTarget_twoPointPair_ne`: the value of the second pair on a disc ends at
  another point than its values on composable pairs of 1-manifolds.
-/

open CategoryTheory Simplicial Opposite HigherCat Bundle
open CobordismProgram (roundDiscs oneDimensional relabelHigh emptinessLift twoPointGamma
  twoPointLift twoPointTheory twoPointFaces)
open CobordismLurie (liftGamma)
open HigherCat.NUpleSimplicialSpace (truncation)

noncomputable section

namespace StandardForms.AnySize

variable {X : Type} [TopologicalSpace X] (E : X → Type) [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]

/-- The pair of the theory that records where the bordisms are empty. -/
def emptinessPair : (fillingPairs E (monotoneSquareGamma true)) _⦋0⦌ :=
  (evalFillings E (monotoneSquareGamma true)).app _ (symmMonoidalFun.ofNatTrans (emptinessLifted E))

/-- It is the small one. -/
theorem pairsSmall_emptinessPair : (pairsSmall E (monotoneSquareGamma true)
    (isSymmetricMonoidalComplete_monotoneSquareGamma true)).hom.app _ (emptinessPair E) =
      emptinessLift E :=
  congrArg (fun t => (ConcreteCategory.hom (t.app (op ⦋0⦌)))
    (symmMonoidalFun.ofNatTrans (emptinessLifted E))) (evalFillings_pairsSmall E _
      (isSymmetricMonoidalComplete_monotoneSquareGamma true))

/-- Its theory has on the circle of a disc (`j = 0`) an endomorphism of the unit other than the
identity, and on the empty 1-manifold (`j = 1`) the identity. -/
theorem evalAt_emptinessPair (k : (roundDiscs E : SSet.{0}) _⦋0⦌) (j : Fin 2) :
    (monotoneSquareNerve.square (up := true) (i := 1) (j := 0)
      ((symmMonoidalFun.evalAt (A := liftGamma.{0} (oneDimensional E))
        (monotoneSquareGamma true ⋙ truncation 1 1) (op fun _ => ⦋1⦌)
          (ULift.up (discArrow E j k))).app _ (emptinessPair E).1.1)).val 0 1 0 0 =
      decide (j = 1) := by
  have h : (emptinessPair E).1.1 = _ := theoryRestrict_ofNatTrans (emptinessLifted E)
  rw [h]
  exact (congrArg (fun p => (monotoneSquareNerve.square (up := true) (i := 1) (j := 0)
    p).val 0 1 0 0) (symmMonoidalFun.evalAt_ofNatTrans _ _ _)).trans (emptinessLifted_end k j)

variable (hC : IsSymmetricMonoidalComplete twoPointGamma)

/-- The pair that has the second of the two objects on the composable pairs of 1-manifolds and the
first one on all other bordisms. -/
def twoPointPair : (fillingPairs E twoPointGamma) _⦋0⦌ :=
  (pairsSmall E twoPointGamma hC).inv.app _ (twoPointLift E hC)

/-- It is the small one. -/
theorem pairsSmall_twoPointPair :
    (pairsSmall E twoPointGamma hC).hom.app _ (twoPointPair E hC) = twoPointLift E hC :=
  congrArg (fun t => (ConcreteCategory.hom (t.app (op ⦋0⦌))) (twoPointLift E hC))
    (pairsSmall E twoPointGamma hC).inv_hom_id

/-- Its theory. -/
theorem twoPointPair_theory :
    (twoPointPair E hC).1.1 = (theoriesSmall _ _).inv.app _ (twoPointTheory E) :=
  (congrArg (fun t => (ConcreteCategory.hom (t.app (op ⦋0⦌))) (twoPointPair E hC))
    (congrArg (· ≫ (theoriesSmall _ _).inv) (pairsSmall_theory E twoPointGamma hC)).symm).trans
      (congrArg ((theoriesSmall _ _).inv.app (op ⦋0⦌)) ((congrArg _
        (pairsSmall_twoPointPair E hC)).trans (CobordismProgram.theory_twoPointLift E hC)))

/-- Its family. -/
theorem twoPointPair_family :
    (twoPointPair E hC).1.2 =
      (familiesSmall _ _).inv.app _ (coherentNat.ofNatTrans (twoPointFaces E)) :=
  (congrArg (fun t => (ConcreteCategory.hom (t.app (op ⦋0⦌))) (twoPointPair E hC))
    (congrArg (· ≫ (familiesSmall _ _).inv) (pairsSmall_family E twoPointGamma hC)).symm).trans
      (congrArg ((familiesSmall _ _).inv.app (op ⦋0⦌)) ((congrArg _
        (pairsSmall_twoPointPair E hC)).trans (CobordismProgram.family_twoPointLift E hC)))

/-- Its value on a disc ends at another point than its value on any composable pair of
1-manifolds. -/
theorem edgeTarget_twoPointPair_ne (k : (roundDiscs E : SSet.{0}) _⦋0⦌)
    (T : (((oneDimensional E).obj (1 : ℕ)).obj (op fun _ => ⦋2⦌)) _⦋0⦌) :
    edgeTarget (pairLevels (twoPointGamma.obj (1 : ℕ)) _⦋1⦌)
        (((twoPointGamma.obj (1 : ℕ)).map (relabelHigh ⦋1⦌).op).app _
          ((discValue E twoPointGamma k discTop).app _ (twoPointPair E hC).1.2)) ≠
      edgeOf (pairLevels (twoPointGamma.obj (1 : ℕ)))
        (cutTriangle E twoPointGamma T (twoPointPair E hC).1.1) 2 2 := by
  intro h
  unfold cutTriangle at h
  rw [twoPointPair_theory, twoPointPair_family] at h
  exact Bool.false_ne_true (congrArg ULift.down (congrArg (fun p => (p.obj 0).as) h :))

/-- It also starts at another point than the composite of the values on any composable pair. -/
theorem edgeSource_twoPointPair_ne (k : (roundDiscs E : SSet.{0}) _⦋0⦌)
    (T : (((oneDimensional E).obj (1 : ℕ)).obj (op fun _ => ⦋2⦌)) _⦋0⦌) :
    edgeSource (pairLevels (twoPointGamma.obj (1 : ℕ)) _⦋1⦌)
        (((twoPointGamma.obj (1 : ℕ)).map (relabelHigh ⦋1⦌).op).app _
          ((discValue E twoPointGamma k discTop).app _ (twoPointPair E hC).1.2)) ≠
      (((pairLevels (twoPointGamma.obj (1 : ℕ))).δ 1).app (op ⦋0⦌)).app (op ⦋0⦌)
        (cutTriangle E twoPointGamma T (twoPointPair E hC).1.1) := by
  intro h
  unfold cutTriangle at h
  rw [twoPointPair_theory, twoPointPair_family] at h
  exact Bool.false_ne_true (congrArg ULift.down (congrArg (fun p => (p.obj 0).as) h :))

end StandardForms.AnySize
