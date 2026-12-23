import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.AloneModules
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.RestrictedReadings
import Canon.Lemmas.SatakeTheory.Tori.Fibres.SheavesWithoutTuple
import Canon.Lemmas.SatakeTheory.Tori.Localisation.PullbackObjects
import Canon.Lemmas.SatakeTheory.Tori.Localisation.RestrictMarked
import Canon.Lemmas.SatakeTheory.Tori.Orbit.TransportAlong

/-!
# Values of sheaves on local systems with new labels alone

The pullbacks of a sheaf on local systems to those with tuples, for all sets of new labels, are
natural in the stack in which the local systems take values.  They are transported from the sheaf
itself, and over one set of labels they are its pullback to the local systems with such a tuple.

## Main results

* `SatakeTheory.CoarseFunctor.whiskerLeft_aloneSheaves`: change of the stack.
* `SatakeTheory.CoarseFunctor.lift_const_aloneSheaves`: the pullback over one set of labels.
* `SatakeTheory.CoarseFunctor.isRestrictedTo_aloneSheaves`: all of them are transported.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits SSet MonoidalCategory CartesianMonoidalCategory
  InfinityCat DerivedGeometry LanglandsStatement DerivedGeometry.Prestack MainEquivalence
open LanglandsTheory.ModuleLabels

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) {W W' : Prestack k}
  (r : W ⟶ W')

/-- The map of local systems with tuples lies over the one without. -/
theorem localSystemsWithTuplesMap_forgetTuple (ι : Type u) :
    localSystemsWithTuplesMap X r ι ≫ forgetTuple X W' ι =
      forgetTuple X W ι ≫ localSystemsMap X r :=
  ObjectProperty.hom_ext _ (Over.OverMorphism.ext (pullback.lift_fst _ _ _))

variable [CharZero k]

/-- The pullbacks are read at modules with new labels. -/
theorem aloneSheaves_fst (W : Prestack k) :
    aloneSheaves X W ≫ pullback.fst _ _ ≫ pullback.fst _ _ = (β_ _ _).hom ≫
      underlyingPullback (forgetTuple X W (ULift.{u} (Fin 0))) ▷ _ ≫ noMarks.tupleReading X W :=
  (pullback.lift_fst_assoc _ _ _ _).trans (pullback.lift_fst _ _ _)

/-- They lie over their labels. -/
theorem aloneSheaves_snd (W : Prestack k) : aloneSheaves X W ≫ pullback.snd _ _ = fst _ _ :=
  pullback.lift_snd _ _ _

/-- **The pullbacks to all new labels** are natural in the stack. -/
theorem whiskerLeft_aloneSheaves : _ ◁ underlyingPullback (localSystemsMap X r) ≫ aloneSheaves X W =
    aloneSheaves X W' ≫ pulledMap (plainRestriction X r) (pullback.lift_snd _ _ _) _ := by
  refine (isPullback_aloneModules X W).hom_ext ?_ ?_
  · have h : pulledMap (plainRestriction X r) (pullback.lift_snd _ _ _) _ ≫ pullback.fst _ _ ≫
        pullback.fst _ _ = pullback.fst (plainProj (spectralFamily.proj X W')) (nerveMap
          (NewLabels.over (PlainOperator.moduleObject.{u + 1} 0) ⋙ LabelledOperator.relabel)) ≫
            pullback.fst _ _ ≫ spectralRestriction X r :=
      (pullback.lift_fst_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans
        (congrArg (pullback.fst _ _ ≫ ·) (pullback.lift_fst _ _ _)))
    rw [Category.assoc, Category.assoc, aloneSheaves_fst, h, ← Category.assoc (pullback.fst _ _),
      ← Category.assoc (aloneSheaves X W'), aloneSheaves_fst, Category.assoc, Category.assoc,
      tupleReading_spectralRestriction, ← comp_whiskerRight_assoc, ← underlyingPullback_comp,
      localSystemsWithTuplesMap_forgetTuple, underlyingPullback_comp, comp_whiskerRight_assoc,
      BraidedCategory.braiding_naturality_right_assoc]
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (aloneSheaves_snd X W)).trans
      ((whiskerLeft_fst _ _).trans ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
        (pullback.lift_snd _ _ _)).trans (aloneSheaves_snd X W'))).symm))

variable (W) in
/-- **Over one set of new labels** they are pullbacks to the local systems with tuples. -/
theorem lift_const_aloneSheaves (J : AloneLabels.{u + 1}) :
    lift (SSet.const (nerveEquiv.symm J)) (𝟙 _) ≫ aloneSheaves X W ≫ pullback.fst _ _ ≫
        pullback.fst _ _ =
      underlyingPullback (forgetTuple X W (ULift.{u} (Fin (J.card + 1)))) ≫
        fromTupleSheaves X W (J.card + 1) ≫ (fibre _ _).ι := by
  let φ : ULift.{u} (Fin 0) → ULift.{u} (Fin (J.card + 1)) := fun i => i.down.elim0
  have h₁ : identityPoints (LanglandsTheory.SpectralFibration.dgOperations X W) J
      (labelRoot.{u} (J.card + 1)) ≫ noMarks.toTuples X W =
        labelPointsToDgPoints X W (J.card + 1) ≫ dgPointsMap (tupleChange X W φ) :=
    (noMarks.identityPoints_toTuples (X := X) (W := W) J (outputSlot_labelIdentity _)
      (moduleLabels (J.card + 1))).trans (congrArg₂ (· ≫ ·)
        (moduleTuples_labelIdentity X W (J.card + 1))
          (congrArg (fun f => dgPointsMap (tupleChange X W f)) (funext fun i => i.down.elim0)))
  have h₂ : (labelPointsToDgPoints X W (J.card + 1) ≫ dgPointsMap (tupleChange X W φ)) ≫
      dgPoints.algebra _ = pullback.snd _ _ ≫ LanglandsTheory.SpectralFibration.dgAlgebrasOf X W := by
    rw [Category.assoc, dgPointsMap_algebra, labelPointsToDgPoints_algebra]
  have h₃ : lift (𝟙 _) (SSet.const (nerveEquiv.symm J)) ≫ noMarks.tupleReading X W =
      underlyingPullback (tupleChange X W φ) ≫ fromTupleSheaves X W (J.card + 1) ≫
        (fibre _ _).ι := by
    refine (lift_const_reading noMarks.hasOnePosition (noMarks.toTuples_algebra X W) J
      (eq_labelRoot.{u} (J.card + 1))).trans (Eq.trans ?_ ((underlyingPullback_ofSections
        (eq_labelRoot.{u} (J.card + 1)) _ _ (labelPointsToDgPoints_algebra X W (J.card + 1))
          h₂).symm.trans (congrArg (_ ≫ ·) (Subcomplex.lift_ι _
            (correspondenceFamily.range_ofSections_le _ _ _ _ _ _ _)).symm)))
    congr 1
  rw [aloneSheaves_fst, lift_braiding_hom_assoc, ← tupleChange_forgetTuple X W φ,
    underlyingPullback_comp, Category.assoc, ← h₃, lift_whiskerRight_assoc, comp_lift_assoc,
    Category.id_comp, Category.comp_id]
  rfl

/-- The module without labels, with new labels over it. -/
abbrev aloneFibre : AloneLabels.{u + 1} ⥤
    LabelledOperator.proj.{u + 1}.Fiber (PlainOperator.moduleObject 0) :=
  Functor.Fiber.inducedFunctor (F := NewLabels.over (PlainOperator.moduleObject.{u + 1} 0)) rfl

/-- Sheaves read at new labels alone are read at modules with no marked label. -/
theorem whiskerLeft_tupleReading_zero (W : Prestack k) :
    _ ◁ nerveMap (aloneFibre.{u} ⋙ LabelledOperator.toMarked 0) ≫ tupleReading X W 0 =
      noMarks.tupleReading X W := by
  refine (whiskerLeft_reading (moduleFamilyProj k) (LabelledOperator.moduleMarks 0).hasOnePosition
    ((LabelledOperator.moduleMarks 0).toTuples_algebra X W)
      (aloneFibre ⋙ LabelledOperator.toMarked 0) noMarks.hasOnePosition).trans ?_
  have e : (LabelledOperator.moduleMarks.{u} 0).precomp
      (aloneFibre.{u} ⋙ LabelledOperator.toMarked 0) = noMarks.{u} := by
    have key : ∀ m : ModuleMarks (NewLabels.over.{u + 1} (PlainOperator.moduleObject 0) ⋙
        LabelledOperator.relabel ⋙ PlainOperator.toHecke) (ULift.{u} (Fin 0)), m = noMarks := by
      rintro ⟨_, _, m, _⟩
      obtain rfl : m = fun _ i => i.down.elim0 := funext fun _ => funext fun i => i.down.elim0
      rfl
    exact key _
  have h := (LabelledOperator.moduleMarks.{u} 0).imagePointsMap_toTuples
    (aloneFibre.{u} ⋙ LabelledOperator.toMarked 0) X W
  rw [e] at h
  congr 1

variable {X} in
/-- **The pullbacks to all new labels** are transported from the sheaves. -/
theorem isRestrictedTo_aloneSheaves
    {j : (QCoh (localSystems X W) : SSet.{u + 1}) ⟶ fibre (plainProj (spectralFamily.proj X W))
      (nerveEquiv.symm (PlainOperator.moduleObject 0))}
    (hj : j ≫ (fibre _ _).ι ≫ pullback.fst _ _ = spectralFamily.fromSheaves X W ≫ (fibre _ _).ι) :
    IsRestrictedTo (plainProj (spectralFamily.proj X W)) j (aloneSheaves X W) := by
  refine ⟨aloneSheaves_snd X W, ?_⟩
  have h := (isTransportOf_markedReading X W 0).comp_left
    (nerveMap aloneFibre ⊗ₘ underlyingPullback (forgetTuple X W (ULift.{u} (Fin 0))))
  refine .of_isPullback (IsPullback.of_hasPullback _ _)
    (.whiskerLeft (α := Functor.whiskerRight LabelledOperator.toRelabel PlainOperator.toHecke)
      (h.of_eq ?_ ?_ ?_)) ?_ ?_
  · rfl
  · rw [tensorHom_snd_assoc, Category.assoc, Category.assoc, hj, fromSheaves_eq, Category.assoc]
  · rw [Category.assoc, aloneSheaves_fst, ← whiskerLeft_tupleReading_zero]
    have h₁ := (MonoidalCategory.whiskerLeft_comp_assoc _ (nerveMap aloneFibre)
      (nerveMap (LabelledOperator.toMarked 0)) (tupleReading X W 0)).trans
        (congrArg (_ ≫ ·) (whiskerLeft_tupleReading X W 0))
    rw [BraidedCategory.braiding_naturality_right_assoc, BraidedCategory.braiding_naturality_assoc,
      MonoidalCategory.tensorHom_def, Category.assoc]
    exact congrArg (fun g => (β_ _ _).hom ≫ _ ▷ _ ≫ g) h₁.symm
  · refine (Category.assoc _ _ _).trans ((congrArg (snd _ _ ≫ ·) ((Category.assoc _ _ _).trans
      ((congrArg (j ≫ ·) (fibre_ι_comp _ _)).trans (SSet.comp_const _ _)))).trans ?_)
    rfl
  · rw [Category.assoc, pullback.condition, ← Category.assoc, aloneSheaves_snd]

end SatakeTheory.CoarseFunctor

end
