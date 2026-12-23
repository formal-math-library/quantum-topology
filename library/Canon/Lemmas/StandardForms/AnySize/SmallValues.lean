import Canon.Lemmas.StandardForms.AnySize.CounitSmall
import Canon.Lemmas.StandardForms.AnySize.SmallDiscPairs
import Canon.Lemmas.StandardForms.AnySize.StrictPairs

/-!
# Calabi–Yau objects of small targets

In the lowest universe the pairs of a theory and a family of 2-morphisms are the small ones, with
the same values on the discs with a cut circle, so the Calabi–Yau objects are the small pairs with
dualizable values at the points whose 2-morphism is a counit.

## Main results

* `StandardForms.AnySize.isCutDiscValue_pairsSmall_iff`: the values on the discs with a cut circle.
* `StandardForms.AnySize.isCounitOnDiscs_pairsSmall_iff`: the counit clause.
* `StandardForms.AnySize.mem_calabiYauSpace_pairsSmall_iff`: the Calabi–Yau objects.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherBord Bundle
open CobordismLurie (liftGamma liftSSet)
open CobordismProgram (ncPart oneDimensional circleLifts evalDiscs roundDiscs IsCircleCut cutValue
  isSymmetricMonoidalComplete_truncationOne IsCounitLift)

noncomputable section

namespace StandardForms.AnySize

variable {X : Type} [TopologicalSpace X] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
  {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + 1)} {hC : IsSymmetricMonoidalComplete C}

/-- The theory of the small pair of a pair. -/
theorem theory_pairsSmall (x : (fillingPairs E C) _⦋0⦌) :
    x.1.1 = (theoriesSmall _ _).inv.app _ ((circleLifts.theory E C hC).app _
      ((pairsSmall E C hC).hom.app _ x)) :=
  congrArg (fun t => (ConcreteCategory.hom (t.app (op ⦋0⦌))) x)
    (congrArg (· ≫ (theoriesSmall _ _).inv) (pairsSmall_theory E C hC)).symm

/-- The family of the small pair of a pair. -/
theorem family_pairsSmall (x : (fillingPairs E C) _⦋0⦌) :
    x.1.2 = (familiesSmall _ _).inv.app _ ((circleLifts.family E C hC).app _
      ((pairsSmall E C hC).hom.app _ x)) :=
  congrArg (fun t => (ConcreteCategory.hom (t.app (op ⦋0⦌))) x)
    (congrArg (· ≫ (familiesSmall _ _).inv) (pairsSmall_family E C hC)).symm

/-- In the lowest universe the values of pairs on cut discs are those of the small pairs. -/
theorem isCutDiscValue_pairsSmall_iff (x : (fillingPairs E C) _⦋0⦌)
    {k : (roundDiscs E : SSet.{0}) _⦋0⦌}
    {T : (((oneDimensional E).obj (1 : ℕ)).obj (op fun _ => ⦋2⦌)) _⦋0⦌} (hT : IsCircleCut E k T)
    (v : HoArrow (CobordismProgram.pairLevels (C.obj (1 : ℕ)) _⦋1⦌)) :
    CobordismProgram.IsCutDiscValue E C hC ((pairsSmall E C hC).hom.app _ x) k T v ↔
      ∃ u, HoArrow.IsComposite u (sourceArrow E C k x.1.2) (cutArrow E C T x.1.1) ∧
        HoArrow.IsComposite u (discCell E C k x.1.2) v := by
  rw [theory_pairsSmall (hC := hC) x, family_pairsSmall (hC := hC) x]
  exact and_iff_right hT

/-- So are the values on the halves of a cut circle. -/
theorem cutTriangle_pairsSmall (x : (fillingPairs E C) _⦋0⦌)
    (T : (((oneDimensional E).obj (1 : ℕ)).obj (op fun _ => ⦋2⦌)) _⦋0⦌) :
    cutTriangle E C T x.1.1 = cutValue E C hC ((pairsSmall E C hC).hom.app _ x) T := by
  rw [theory_pairsSmall (hC := hC) x]
  rfl

/-- In the lowest universe the counit clause is that of the small pairs. -/
theorem isCounitOnDiscs_pairsSmall_iff (x : (fillingPairs E C) _⦋0⦌) :
    IsCounitOnDiscs hC x.1.1 x.1.2 ↔ IsCounitLift E C hC ((pairsSmall E C hC).hom.app _ x) := by
  refine isCounitOnDiscs_iff.trans (forall₃_congr fun k T hT => ?_)
  rw [exists_comm, cutTriangle_pairsSmall (hC := hC)]
  refine exists_congr fun v => ?_
  rw [exists_comm]
  refine exists_congr fun q => ?_
  rw [exists_comm]
  refine exists_congr fun e => ?_
  rw [isCutDiscValue_pairsSmall_iff x hT, isCounitArrow_iff_small]
  simp only [← and_assoc, exists_and_right]

/-- In the lowest universe a pair is a Calabi–Yau object when its values at the oriented points are
dualizable and the small pair is a counit. -/
theorem mem_calabiYauSpace_pairsSmall_iff
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E] (hE : IsOrientationBundle 2 E)
    (x : (fillingPairs E C) _⦋0⦌) :
    x.1 ∈ (calabiYauSpace hE hC).obj (op ⦋0⦌) ↔
      (∀ (p : X) (b : OrthonormalBasis (Fin 2) ℝ (E p)),
        CobordismLow.IsDualizable (isSymmetricMonoidalComplete_truncationOne hC).1
          ((liftedEvalOrientedPoint E C p b).app _ x.1.1)) ∧
      IsCounitLift E C hC ((pairsSmall E C hC).hom.app _ x) :=
  (mem_calabiYauSpace_vertex_iff hE x).trans
    (and_congr Iff.rfl (isCounitOnDiscs_pairsSmall_iff x))

end StandardForms.AnySize
