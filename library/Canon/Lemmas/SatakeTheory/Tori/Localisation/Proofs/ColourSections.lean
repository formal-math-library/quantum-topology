import Canon.Lemmas.SatakeTheory.Tori.Localisation.MarkedSections
import Canon.Lemmas.SatakeTheory.Tori.Localisation.Proofs.EvaluatedMarks

/-!
# Sheaves with marked points as sections of colours

A sheaf on the maps to a prestack from neighbourhoods of finite subsets of the curve, with `n` marks
in these subsets, restricts to the Hecke colours whose labels are under the `n` marks.  So it gives
a section of the family of representations over the non-empty finite sets of labels under those of
the module alone with `n` labels.  Evaluated on local systems this is the section of the sheaf that
is pulled back to local systems.

## Main definitions and results

* `SatakeTheory.markedColours`: the sections of a sheaf.
* `SatakeTheory.markedColours_evaluation`: their evaluation on local systems.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory InfinityCat
  DerivedGeometry LanglandsStatement

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k)))
  (W : Prestack k) (n : ℕ)

/-- The values of a sheaf with marks at the colours with labels under the marks. -/
def colourReading :
    (Prestack.QCoh (markedSpread X W (ULift.{u} (Fin n))) : SSet.{u + 1}) ⊗
        nerve (LabelledOperator.proj.{u + 1}.Fiber (PlainOperator.moduleObject n)) ⟶
      representationFamily X W :=
  reading (colourOperations X W) (colourAlgebras X W) (moduleFamilyProj k)
    (Prestack.dgPoints.algebra _) (LabelledOperator.underMarks n).colourMarks.hasOnePosition
    ((LabelledOperator.underMarks n).colourMarks.toRan X W
      (LabelledOperator.underMarks n).keepsLabels_colours)
    ((LabelledOperator.underMarks n).colourMarks.toRan_algebra X W _)

/-- These values over the labels of the colours. -/
def labelledColours :
    (Prestack.QCoh (markedSpread X W (ULift.{u} (Fin n))) : SSet.{u + 1}) ⊗
        nerve (LabelledOperator.proj.{u + 1}.Fiber (PlainOperator.moduleObject n)) ⟶
      pullback (nerveMap LabelledOperator.coloursLast.{u + 1}) (representationFamily.proj X W) :=
  pullback.lift (snd _ _ ≫ nerveMap Functor.Fiber.fiberInclusion) (colourReading X W n)
    (Category.assoc _ _ _)

/-- Their labels. -/
theorem labelledColours_fst : labelledColours X W n ≫ pullback.fst _ _ =
    snd _ _ ≫ nerveMap Functor.Fiber.fiberInclusion :=
  pullback.lift_fst _ _ _

/-- **The sections of colours of a sheaf** on the maps from neighbourhoods of finite subsets with
`n` marks, over the non-empty finite sets of labels under the marks. -/
def markedColours :
    (Prestack.QCoh (markedSpread X W (ULift.{u} (Fin n))) : SSet.{u + 1}) ⟶
      fibre (SectionFamily.proj (nerveMap LabelledOperator.proj)
        (pullback.fst (nerveMap LabelledOperator.coloursLast.{u + 1})
          (representationFamily.proj X W))) (nerveEquiv.symm (PlainOperator.moduleObject n)) :=
  SectionFamily.overFiber ((β_ _ _).hom ≫ labelledColours X W n) ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (labelledColours_fst X W n)).trans rfl))

variable {X} (x₀ : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)

/-- The evaluated values are those of the sheaf that is pulled back to local systems. -/
theorem labelledColours_evaluation : labelledColours X W n ≫ evaluation x₀ W =
    Prestack.underlyingPullback (markedEvaluation X W (ULift.{u} (Fin n))) ▷ _ ≫
      markedReading X W n := by
  refine (reading_span (g := Functor.Fiber.fiberInclusion) LabelledOperator.lastPositions
    (evaluatedDGPoints x₀ W) (evaluatedDGPoints_toOperation x₀ W) (evaluatedDGPoints_snd x₀ W)
    (LabelledOperator.underMarks n).colourMarks.hasOnePosition
    (LabelledOperator.underMarks n).hasOnePosition
    ((LabelledOperator.underMarks n).colourMarks.toRan_algebra X W _)).trans (Eq.trans ?_
      (whiskerRight_reading (moduleFamilyProj k) (LabelledOperator.underMarks n).hasOnePosition
        (Prestack.underlyingPullback (markedEvaluation X W (ULift.{u} (Fin n)))) rfl
        ((LabelledOperator.underMarks n).toRan X W (LabelledOperator.keepsLabels_underModule n))
        ((LabelledOperator.underMarks n).toRan_algebra X W _)
        (c := Prestack.dgPointsMap (markedEvaluation X W (ULift.{u} (Fin n)))) ?_).symm)
  · have e := evaluatedImage_toRan x₀ W (LabelledOperator.underMarks.{u} n)
    congr 1
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Prestack.dgPointsMap_algebra _)).trans
      ((LabelledOperator.underMarks n).toRan_algebra X W _))

/-- **The sections of colours of a sheaf, evaluated on local systems**, are the sections of the
sheaf that is pulled back to local systems. -/
theorem markedColours_evaluation :
    markedColours X W n ≫ fibreMap
        (SectionFamily.map (relabelledEvaluation x₀ W) (relabelledEvaluation_snd x₀ W))
        (SectionFamily.map_proj _ _) _ =
      Prestack.underlyingPullback (markedEvaluation X W (ULift.{u} (Fin n))) ≫
        markedSections X W n := by
  have h := toRelabelled_snd (fst _ _ ≫ nerveMap Functor.Fiber.fiberInclusion)
    ((β_ _ _).hom ≫ markedReading X W n) rfl
  refine Eq.trans ?_ (SectionFamily.comp_overFiber _ h
    (Prestack.underlyingPullback (markedEvaluation X W (ULift.{u} (Fin n)))) rfl
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h))).symm
  refine SectionFamily.overFiber_map _ _ _ (relabelledSystems_hom_ext ?_ ?_) _
  · refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h)).symm
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (relabelledEvaluation_snd x₀ W)).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (labelledColours_fst X W n))))
  · refine Eq.trans ?_ ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (toRelabelled_fst _ _ _))).symm
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (relabelledEvaluation_fst x₀ W)).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (labelledColours_evaluation W n x₀))))

end SatakeTheory

end
