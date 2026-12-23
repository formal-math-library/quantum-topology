import Canon.Lemmas.InfinityCat.CartesianEquivalenceOver
import Canon.Lemmas.MainEquivalence.SlotReadings.Proofs.SlotColours
import Canon.Lemmas.MainEquivalence.StepActions.Proofs.PointTuples
import Canon.Lemmas.MainEquivalence.StepActions.Proofs.SheafWords
import Canon.Lemmas.MainEquivalence.StepActions.Proofs.StepReadings
import Canon.Lemmas.MainEquivalence.StepActions.StepModules

/-!
# The colours of modules with steps

The reading of a module with steps on local systems with a point is mapped to that of its colours,
restricted to the neighbourhood of the point, by a natural transformation that forgets the module.

## Main definitions and results

* `SatakeTheory.MainEquivalence.commonStepColours`: the colours over steps, with their common label.
* `SatakeTheory.MainEquivalence.exists_forgetStepModule`: the natural transformation.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Limits DerivedGeometry DerivedGeometry.Prestack
  InfinityCat LanglandsStatement SSet LanglandsSpectral LanglandsSpectral.RankOne
  SatakeTheory.CoarseFunctor
open LanglandsTheory.RanTuples (Labels)
open InfinityCat.SegalFibration (mapHo mapHo_comp mapHo_comp_indexFunctor)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)

/-- The colours over steps, with their common label. -/
def commonStepColours : stepColours (representationFamily.proj X W) ⟶
    pullback (nerveMap (CommonLabels.forget.{u + 1} (Fin (0 + 1))))
      (representationFamily.proj X W) :=
  pullback.lift (pullback.snd _ _ ≫ nerveMap (StepShape.slots ⋙ CommonSlots.colours))
    (pullback.fst _ _) ((Category.assoc _ _ _).trans pullback.condition.symm)

variable {X W} [CharZero k] {A : SSet.{u + 1}} {Q : A ⟶ nerve HeckeActionOperad.{u + 1}}
  {colours : A ⟶ representationFamily X W}
  {hcol' : (pullback.fst Q (nerveMap PlainOperator.toHecke) ≫ colours) ≫
    representationFamily.proj X W = plainProj Q ≫ nerveMap PlainOperator.colours}
  {Φ : plainPart Q ⟶ plainPart (spectralFamily.proj X W)}
  (hΦ : Φ ≫ plainProj (spectralFamily.proj X W) = plainProj Q)
  (hcol : AreNaturallyEquivalentOver (representationFamily.proj X W)
    (Φ ≫ pullback.fst _ _ ≫ spectralFamily.keepColours X W) (pullback.fst _ _ ≫ colours))

include hcol in
/-- The colours of modules with steps are those of their values. -/
theorem areNaturallyEquivalent_stepColours : AreNaturallyEquivalent
    (stepSlots hΦ ≫ slotColours X W 0) (stepPartColours hcol' ≫ commonStepColours X W) := by
  refine (hcol.baseChangeOver (IsPullback.of_hasPullback (nerveMap (CommonLabels.forget.{u + 1}
    (Fin (0 + 1)))) (representationFamily.proj X W)).flip
      (isCoCartesianFibration_representationFamily X W)
        (i := pullback.fst (plainProj Q) _) ?_ ?_ ?_).areNaturallyEquivalent
  · rw [Category.assoc, slotColours, pullback.lift_snd, stepSlots, pullback.lift_snd_assoc]
    simp only [Category.assoc]
  · rw [Category.assoc, commonStepColours, pullback.lift_snd, stepPartColours, pullback.lift_fst]
  · rw [Category.assoc, Category.assoc, slotColours, pullback.lift_fst, stepSlots,
      pullback.lift_fst_assoc, commonStepColours, pullback.lift_fst, stepPartColours,
      pullback.lift_snd_assoc, Category.assoc]
    rfl

variable [SSet.Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)}
  (h : IsPullbackFunctor (mapHo (pullback.fst (representationFamily.proj X W) _))
    (indexFunctor (pullback.snd _ (nerveMap (StepShape.operators ⋙ PlainOperator.colours))))
      (StepShape.operators ⋙ PlainOperator.colours) (indexFunctor (representationFamily.proj X W)))

/-- The readings of the colours of steps. -/
theorem stepReading_eq : stepReading (representationReading X W hm) h =
    mapHo (commonStepColours X W ≫ readTuples X W 0) := by
  have hr := isCoCartesianFibration_representationFamily X W
  have e : labelledSteps h ⋙ baseChangeHo _ hr = mapHo (commonStepColours X W) := by
    refine comp_baseChangeHo _ hr ?_ ?_
    · exact ((mapHo_comp_indexFunctor _ _).trans ((congrArg indexFunctor
        (pullback.lift_fst _ _ _)).trans (indexFunctor_comp_nerveMap
          (StepShape.slots ⋙ CommonSlots.colours) (pullback.snd _ _)))).symm
    · exact ((mapHo_comp _ _).symm.trans (congrArg mapHo (pullback.lift_snd _ _ _))).symm
  exact (congrArg (· ⋙ mapHo (readTuples X W 0)) e).trans (mapHo_comp _ _).symm

include hcol in
/-- **The module is forgotten.**  The readings of modules with steps are mapped to those of their
colours, which are restricted to the neighbourhood of the point. -/
theorem exists_forgetStepModule (x₀ : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)
    (hQ : IsCoCartesianFibration Q) :
    ∃ (N : ((truncation 2).obj (stepPart (plainProj Q))).HomotopyCategory ⥤
          ((truncation 2).obj (constantFamily (systemAlgebras X W 1)
            (moduleFamilyProj k))).HomotopyCategory)
      (ν : mapHo (stepModules x₀ hΦ) ⟶ N)
      (_ : N ≅ mapHo (stepPartColours hcol') ⋙ stepReading (representationReading X W hm) h ⋙
        (pullPointTuples hm (restrictToTuple X W (Labels.{u} 0))).functor),
      ∀ x, (indexFunctor (constantFamily.proj _ _)).IsStronglyCocartesian
        ((CommonSlots.colourPositions (Fin 1)).forgetOthers.app (StepShape.slots.obj
          ((indexFunctor (pullback.snd _ _)).obj x))) (ν.app x) := by
  obtain ⟨ν, hν⟩ := exists_forgetModule x₀ W 0
  have hS : IsCoCartesianFibration (pullback.snd (plainProj Q) (nerveMap StepShape.operators)) :=
    .of_isPullback (.of_hasPullback _ _) (.of_isPullback (.of_hasPullback _ _) hQ)
  have := hS.1
  have : Quasicategory (stepPart (plainProj Q)) :=
    quasicategory_of_innerFibration (pullback.snd (plainProj Q) (nerveMap StepShape.operators))
  have hR := (isCoCartesianFibration_representationFamily X W).of_isPullback
    (IsPullback.of_hasPullback (nerveMap (CommonLabels.forget.{u + 1} (Fin (0 + 1)))) _).flip
  have := hR.1
  have := quasicategory_of_innerFibration (pullback.fst (nerveMap (CommonLabels.forget.{u + 1}
    (Fin (0 + 1)))) (representationFamily.proj X W))
  obtain ⟨i⟩ := (areNaturallyEquivalent_stepColours (hcol' := hcol') hΦ
    hcol).nonempty_iso_hoFunctor
  let r := readTuples X W 0
  let p := constantFamily.pullback (spreadAlgebras X W 0) (moduleFamilyProj k)
    (dgPointsMap (restrictToTuple X W (Labels.{u} 0))) (dgPointsMap_algebra _)
  rw [stepModules, mapHo_comp, stepReading_eq]
  refine ⟨mapHo (stepSlots hΦ) ⋙ mapHo (slotColours X W 0 ≫ r ≫ p), Functor.whiskerLeft _ ν,
    eqToIso ?_ ≪≫ Functor.isoWhiskerRight i (mapHo (r ≫ p)) ≪≫ eqToIso ?_, fun x => ?_⟩
  · exact (mapHo_comp _ _).symm.trans ((congrArg mapHo (Category.assoc _ _ _).symm).trans
      (mapHo_comp _ _))
  · refine (mapHo_comp _ _).symm.trans ((congrArg mapHo (Category.assoc _ _ _)).trans
      ((mapHo_comp _ _).trans (congrArg (mapHo (stepPartColours hcol') ⋙ ·) ?_)))
    exact (congrArg mapHo (Category.assoc _ _ _).symm).trans (mapHo_comp _ _)
  · have e : (indexFunctor (pullback.fst (nerveMap (CommonSlots.forget (Fin 1)))
        (spectralFamily.proj X W))).obj ((mapHo (stepSlots hΦ)).obj x) =
        StepShape.slots.obj ((indexFunctor (pullback.snd _ _)).obj x) :=
      Functor.congr_obj ((mapHo_comp_indexFunctor _ _).trans ((congrArg indexFunctor
        (pullback.lift_fst _ _ _)).trans (indexFunctor_comp_nerveMap StepShape.slots _))) x
    exact e ▸ hν ((mapHo (stepSlots hΦ)).obj x)

end SatakeTheory.MainEquivalence

end
