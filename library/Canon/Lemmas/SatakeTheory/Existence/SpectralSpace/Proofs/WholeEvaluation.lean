import Canon.Lemmas.LanglandsTheory.RepresentationExistence.Proofs.PowerStack
import Canon.Lemmas.LanglandsTheory.Sections.Fibres.Positions
import Canon.Lemmas.SatakeTheory.Existence.SpectralSpace.ClassEvaluation
import Canon.Lemmas.SatakeTheory.Existence.SpectralSpace.Proofs.LabelEvaluation

/-!
# The points at all labels of one colour

The tuple with one colour whose operation has `n + 1` labels in one cluster has a point of `W` at
each label, so together a point of the power of `W`.

## Main definitions and results

* `SatakeTheory.wholePosition`: the operation of this tuple.
* `SatakeTheory.wholeEval`: the points over it as points of the power of `W`.
* `SatakeTheory.wholeEval_powerEval`: the factors are the points at the labels.
* `SatakeTheory.toWholeClassPoints_classEvaluation`: comparison with the points over the class.
-/

universe u

open CategoryTheory AlgebraicGeometry Opposite Limits Simplicial MonoidalCategory InfinityCat
  DerivedGeometry DerivedGeometry.Prestack LanglandsStatement LanglandsSpectral ClassicalLanglands
  CartesianMonoidalCategory SSet LanglandsTheory
open LanglandsTheory.Sections (positionPart positionOperation positionPoints
  const_positionPart_toOperation toParts)

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k) (n : ℕ)

/-- The position of the colour in the tuple with one colour. -/
abbrev wholeIndex (n : ℕ) :
    Fin (FactorisationOperad.toFinPtd.obj ((wholeVertex.{u} n).obj 0)).card :=
  (0 : Fin 1)

/-- The operation of the tuple with one colour, with `n + 1` labels in one cluster. -/
abbrev wholePosition (n : ℕ) : FactorisationOperation.{u + 1} :=
  positionOperation (wholeVertex n) (wholeIndex.{u} n)

/-- The points over this operation are over its part. -/
theorem wholePosition_condition :
    (SSet.const (nerveEquiv.symm (positionPart (wholeVertex.{u} n) (wholeIndex n))) :
        operationPoints (spectralSpace.toOperation X W) (wholePosition n) ⟶ _) ≫
          nerveMap (SubOperation.toOperation (wholeVertex.{u} n)) =
      (pullback.snd _ _ ≫ (spectralSpace X W).hom) ≫ (operationTuples X).hom ≫ fst _ _ := by
  refine (const_positionPart_toOperation _ _).trans ?_
  refine Eq.trans ?_ (pullback.condition.trans (Category.assoc _ _ _).symm)
  exact (SSet.comp_const _ _).symm

/-- The labels of the points over the colour. -/
def positionLabel (i : Fin (n + 1)) :
    operationPoints (spectralSpace.toOperation X W) (wholePosition n) ⟶ (labelsOver X).left :=
  wholeLabel _ _ (wholePosition_condition X W n) i

variable {X W n} in
/-- The label `i` has the number `i`. -/
theorem labelNumber_wholeLabel {K : SSet.{u + 1}}
    (p : K ⟶ nerve (SubOperation FactorisationOperad.toFinPtd.{u + 1} (wholeVertex.{u} n)))
    (t : K ⟶ (operationTuples X).left)
    (h : p ≫ nerveMap (SubOperation.toOperation (wholeVertex n)) =
      t ≫ (operationTuples X).hom ≫ fst _ _) (i : Fin (n + 1)) (x : K _⦋0⦌) :
    labelNumber ((wholeLabel p t h i).app _ x) = i := by
  have e : wholeLabel p t h i ≫ pullback.snd _ _ =
      wholeTuple p t h ≫ pullback.snd _ _ ≫ nerveMap (wholeLabelFunctor X n i) :=
    pullback.lift_snd _ _ _
  exact congrArg (fun e : (nerve (PresheafElements (tupleLabels X))) _⦋0⦌ =>
    (nerveEquiv e).elt.down.1.val) (ConcreteCategory.congr_hom (NatTrans.congr_app e (op ⦋0⦌)) x)

theorem isLabelAt_positionLabel (i : Fin (n + 1)) :
    IsLabelAt (wholePosition n) i (positionLabel X W n i) where
  hom_eq := (wholeLabel_hom _ _ _ _).symm
  labelNumber_eq := labelNumber_wholeLabel _ _ _ _

variable (hV : leftFibrations (lift (spectralSpace.toOperation X W) (spectralSpace.toAlgebras X W)))

/-- **The points of `W` at the labels** of the points over the colour. -/
def wholeEval : operationPrestack (spectralSpace.toOperation X W) (spectralSpace.toAlgebras X W) hV
    (wholePosition n) ⟶ prestackPower W (n + 1) :=
  ObjectProperty.homMk (powerLift fun i => (labelEval hV (isLabelAt_positionLabel X W n i)).hom)

/-- Its members. -/
theorem wholeEval_powerEval (i : Fin (n + 1)) :
    wholeEval X W n hV ≫ ObjectProperty.homMk (powerEval W (n + 1) i) =
      labelEval hV (isLabelAt_positionLabel X W n i) :=
  ObjectProperty.hom_ext _ (powerLift_powerEval _ i)

variable [CharZero k]

/-- The dg points over the colour, among those over its parts. -/
def toWholeClassPoints : (dgPoints (operationPrestack (spectralSpace.toOperation X W)
    (spectralSpace.toAlgebras X W) hV (wholePosition n)) : SSet.{u + 1}) ⟶ wholeClassPoints X W n :=
  (operationDGPointsIso hV (wholePosition n)).hom ≫ toParts _ (wholeVertex n) (wholeIndex n)

/-- The points of `W` at the labels, of the points over the colour among those over its parts. -/
theorem toWholeClassPoints_classEvaluation : toWholeClassPoints X W n hV ≫ classEvaluation X W n =
    dgPointsMap (wholeEval X W n hV) := by
  let P := operationPrestack (spectralSpace.toOperation X W) (spectralSpace.toAlgebras X W) hV
    (wholePosition n)
  let g := toWholeClassPoints X W n hV
  let q : (dgPoints P : SSet.{u + 1}) ⟶ P.points := (dgPoints P).ι ≫ fst _ _
  have hs : toParts (pullback.fst (spectralSpace.toAlgebras X W) (toAnimated k) ≫
      spectralSpace.toOperation X W) (wholeVertex n) (wholeIndex n) ≫ pullback.snd _ _ =
        pullback.snd _ _ := pullback.lift_snd _ _ _
  have hg : g ≫ wholeClassPoints.point X W n = q ≫ pullback.snd _ _ := by
    refine (Category.assoc _ _ _).trans ((congrArg ((operationDGPointsIso hV _).hom ≫ ·)
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ pullback.fst _ _) hs))).trans ?_)
    refine (congrArg ((operationDGPointsIso hV _).hom ≫ ·)
      (operationDGPointsForget_snd (wholePosition n)).symm).trans ?_
    exact operationDGPointsIso_hom_forget_assoc hV (wholePosition n) _
  have ha : g ≫ wholeClassPoints.algebra X W n = dgPoints.algebra P := by
    refine (Category.assoc _ _ _).trans ((congrArg ((operationDGPointsIso hV _).hom ≫ ·)
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ pullback.snd _ _) hs))).trans ?_)
    exact operationDGPointsIso_hom_base hV (wholePosition n)
  have hv : ∀ i, g ≫ wholeClassPoints.value X W n i =
      q ≫ Hom.points (labelEval hV (isLabelAt_positionLabel X W n i)) := by
    intro i
    have e : (q ≫ pullback.snd _ _) ≫ (spectralSpace X W).hom =
        (q ≫ positionLabel X W n i) ≫ (labelsOver X).hom :=
      (Category.assoc _ _ _).trans ((congrArg (q ≫ ·)
        (isLabelAt_positionLabel X W n i).hom_eq).trans (Category.assoc _ _ _).symm)
    have h : g ≫ wholeLabel _ _ (wholeClassPoints.condition X W n) i =
        q ≫ positionLabel X W n i := by
      refine labels_hom_ext ?_ fun x => ?_
      · exact (Category.assoc _ _ _).trans ((congrArg (g ≫ ·) (wholeLabel_hom _ _ _ i)).trans
          ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hg).trans e)))
      · exact (labelNumber_wholeLabel _ _ _ _ _).trans (labelNumber_wholeLabel _ _ _ _ _).symm
    exact (comp_labelPoint g (wholeClassPoints.point X W n) _ (wholeLabel_hom _ _ _ i).symm hg h
      e).trans (comp_labelPoint q _ _ (isLabelAt_positionLabel X W n i).hom_eq rfl rfl e).symm
  have hq : q ≫ P.proj = (g ≫ wholeClassPoints.algebra X W n) ≫ toAnimated k :=
    (Prestack.isPullback_dgPoints P).w.trans (congrArg (· ≫ toAnimated k) ha.symm)
  let T : Over (animatedAlgebras k : SSet.{u + 1}) :=
    Over.mk ((g ≫ wholeClassPoints.algebra X W n) ≫ toAnimated k)
  let b : T ⟶ P.obj := Over.homMk q hq
  have hT : powerLift (T := T) (fun i => Over.homMk (g ≫ wholeClassPoints.value X W n i)
      (comp_proj (wholeClassPoints.value_proj X W n i) g)) = b ≫ (wholeEval X W n hV).hom := by
    refine powerEval_hom_ext fun i => (powerLift_powerEval _ i).trans ?_
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine Eq.trans ?_ (congrArg (b ≫ ·) (powerLift_powerEval _ i).symm)
    exact Over.OverMorphism.ext (hv i)
  refine (comp_powerPoints _ _ _ g).trans ?_
  refine (cancel_mono (dgPoints (prestackPower W (n + 1))).ι).1 ?_
  refine (powerPoints_ι _ _ _).trans (Eq.trans ?_ (Subcomplex.lift_ι _ _).symm)
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · refine (lift_fst _ _).trans ((congrArg Over.Hom.left hT).trans ?_)
    exact (Category.assoc _ _ _).trans ((congrArg ((dgPoints P).ι ≫ ·)
      (whiskerRight_fst _ _).symm).trans (Category.assoc _ _ _).symm)
  · refine (lift_snd _ _).trans (ha.trans ?_)
    exact (congrArg ((dgPoints P).ι ≫ ·) (whiskerRight_snd _ _).symm).trans
      (Category.assoc _ _ _).symm

end SatakeTheory
