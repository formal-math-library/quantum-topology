import Canon.Lemmas.CobordismLow.DimensionOne.DualizableSub
import Canon.Lemmas.CobordismProgram.CalabiYau.RingLift
import Canon.Lemmas.HigherCat.UnitCell
import Canon.Lemmas.StandardForms.AnySize.PairValues
import Canon.Lemmas.StandardForms.AnySize.RingValues

/-!
# Traces on the free module of rank one, in any universe

The theory constant at a unit gives a pair of a theory on 1-manifolds and a family of 2-morphisms.
In the 2-category of the free module of rank one over a ring the unit object is dualizable with
`dim = R`, and an element `r` is the trace `x ↦ r * x` on it.  On every disc it gives another family
of 2-morphisms out of the values of the trivial theory on circles.

## Main definitions

* `StandardForms.AnySize.unitPair E C u`: the pair of the theory constant at `u`.
* `StandardForms.AnySize.tracePair E r`: the pair of the trace `r`.
-/

universe w

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherBord Bundle CobordismProgram
open CobordismLurie (liftGamma liftSSet)
open HigherCat.NUpleSimplicialSpace (truncation)

noncomputable section

namespace StandardForms.AnySize

variable {X : Type} [TopologicalSpace X] (E : X → Type) [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]

/-- The pair of the theory constant at a unit. -/
abbrev unitPair (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} (1 + 1)) (u : (C.obj (0 : ℕ)).Obj) :
    (fillingPairs E C) _⦋0⦌ :=
  (evalFillings E C).app _
    (symmMonoidalFun.ofNatTrans (unitTransFrom (liftGamma.{w} (ncPart E)) C u))

/-- The values of the theory constant at a unit at the oriented points are dualizable. -/
theorem isDualizable_unitPair {C : SegalGamma ⥤ NUpleSimplicialSpace.{w} (1 + 1)}
    (hC : IsSymmetricMonoidalComplete C) (u : (C.obj (0 : ℕ)).Obj) (p : X)
    (b : OrthonormalBasis (Fin 2) ℝ (E p)) :
    CobordismLow.IsDualizable (isSymmetricMonoidalComplete_truncationOne hC).1
      ((liftedEvalOrientedPoint E C p b).app _ (unitPair E C u).1.1) := by
  have h := CobordismLow.DualLink.isDualizable_unitHom
    (isSymmetricMonoidalComplete_truncationOne hC).1
    (((C.obj (0 : ℕ)).map (toZero ((appendZeroFunctor 1 1).obj (zeroIndex 1))).op).app _ u)
  refine (congrArg (CobordismLow.IsDualizable _) ?_).mpr h
  refine (congrArg ((liftedEvalOrientedPoint E C p b).app (op ⦋0⦌))
    (theoryRestrict_ofNatTrans _)).trans ((symmMonoidalFun.evalObj_app_ofNatTrans _ _).trans ?_)
  exact unitTransFrom_app_app (liftGamma.{w} (ncPart E)) C u (1 : ℕ)
    (op ((appendZeroFunctor 1 1).obj (zeroIndex 1))) (ULift.up (oneDimensional.point E p b))

variable {M : Type w} [CommMonoid M]

/-- The horizontal faces of every trace are those of the unit. -/
theorem traceCellFaces_height (r : M) (j : Fin 2) (v : UnitalArrowShape) :
    (traceCellFaces r (K := liftSSet.{w} (roundDiscs E : SSet.{0}))).app ((some j : Ends), v) =
      (liftedDiscFaces E ≫ Functor.whiskerLeft unitalCellIndex (Functor.uncurry.map (unitTransFrom
        (liftGamma.{w} (ncPart E)) (CobordismProgram.ringTarget M) (ringTargetUnit M)))).app
          ((some j : Ends), v) := by
  obtain ⟨i, hi⟩ := exists_len_eq_zero ((some j : Ends), v) (Or.inl (by simp))
  exact NatTrans.ext (funext fun L => ConcreteCategory.hom_ext _ _ fun p =>
    CobordismProgram.ringTarget.eq_of_len_eq_zero hi _ _)

/-- The 2-morphism of the trace `r` on every disc is the endomorphism `r`. -/
theorem traceCellFaces_app_discTop (r : M) {K : SSet.{w}} (k : K _⦋0⦌) :
    ((traceCellFaces r (K := K)).app discTop).app _ k = traceCell r := by
  have htop : topHom discTop = 𝟙 cellTop := Prod.ext rfl (squareIndex.map_id _)
  show ((Functor.uncurry.obj (CobordismProgram.ringTarget M)).map (topHom discTop)).app _
    (traceCell r) = traceCell r
  rw [htop, CategoryTheory.Functor.map_id]
  rfl

/-- The value of the trace `r` on every disc is `r`. -/
theorem entry_traceCellFaces (r : M) {K : SSet.{w}} (k : K _⦋0⦌) :
    ringTarget.entry ((((CobordismProgram.ringTarget M).obj (1 : ℕ)).map (relabelHigh ⦋1⦌).op).app _
      (((traceCellFaces r (K := K)).app discTop).app _ k)) 0 1 0 1 = r := by
  rw [traceCellFaces_app_discTop]
  rfl

/-- The endomorphism `1` is the unit cell. -/
theorem traceCell_one : traceCell (1 : M) =
    unitCell (CobordismProgram.ringTarget M) (ringTargetUnit M) (1 : ℕ) cellTop.2 := by
  refine funext fun (n : Fin 1) => Subtype.ext (funext fun x => funext fun y => ?_)
  refine Eq.trans (b := (0 : Additive M)) ?_ ?_
  · show @Eq (Additive M) (if ∀ i, (GridVertex.map cellTopToSquare x) i <
      (GridVertex.map cellTopToSquare y) i then (Additive.ofMul (1 : M)) else 0) 0
    exact ite_self _
  · rfl

/-- The family of the trace `1` is that of the trivial theory. -/
theorem traceCellFaces_one :
    traceCellFaces (1 : M) (K := liftSSet.{w} (roundDiscs E : SSet.{0})) =
      liftedDiscFaces E ≫ Functor.whiskerLeft unitalCellIndex (Functor.uncurry.map (unitTransFrom
        (liftGamma.{w} (ncPart E)) (CobordismProgram.ringTarget M) (ringTargetUnit M))) := by
  refine NatTrans.ext (funext fun v => ?_)
  obtain ⟨b, ⟨g, a⟩, hv⟩ := v
  rcases b with _ | j
  · rcases a with _ | i
    · obtain rfl : g = 1 := by simpa using hv
      have htop : topHom ((none : Ends), ⟨(1, none), hv⟩) = 𝟙 cellTop :=
        Prod.ext rfl (squareIndex.map_id _)
      show SSet.const (((Functor.uncurry.obj (CobordismProgram.ringTarget M)).map
        (topHom ((none : Ends), ⟨(1, none), hv⟩))).app _ (traceCell (1 : M))) = _
      rw [htop, CategoryTheory.Functor.map_id, traceCell_one]
      exact (SSet.comp_const _ _).symm
    · obtain ⟨i, hi⟩ := exists_len_eq_zero ((none : Ends), ⟨(g, some i), hv⟩) (Or.inr (by simp))
      exact NatTrans.ext (funext fun L => ConcreteCategory.hom_ext _ _ fun p =>
        CobordismProgram.ringTarget.eq_of_len_eq_zero hi _ _)
  · exact traceCellFaces_height E 1 j ⟨(g, a), hv⟩

/-- The pair of a trace: the unit object and the endomorphism `r` on every disc. -/
def tracePair (r : M) : (fillingPairs E (CobordismProgram.ringTarget M)) _⦋0⦌ :=
  pairWith
    (unitTransFrom (liftGamma.{w} (ncPart E)) (CobordismProgram.ringTarget M) (ringTargetUnit M))
    (traceCellFaces r) (traceCellFaces_height E r)

/-- The trace `1` gives the pair of the trivial theory. -/
theorem tracePair_one :
    tracePair E (1 : M) = unitPair E (CobordismProgram.ringTarget M) (ringTargetUnit M) :=
  Subtype.ext (Prod.ext rfl ((congrArg coherentNat.ofNatTrans (traceCellFaces_one E)).trans
    (discValues_ofNatTrans _).symm))

end StandardForms.AnySize
