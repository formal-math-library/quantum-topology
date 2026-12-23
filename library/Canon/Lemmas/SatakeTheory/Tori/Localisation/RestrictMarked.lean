import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.SatakeTheory.Tori.Localisation.MarkedModules
import Canon.Lemmas.SatakeTheory.Tori.Localisation.MarkedSections
import Canon.Lemmas.SatakeTheory.Tori.Localisation.ReadingTransport
import Canon.Lemmas.SatakeTheory.Tori.Localisation.SectionPairs
import Canon.Lemmas.SatakeTheory.Tori.Orbit.OrbitColimits

/-!
# Restriction of sheaves with tuples to further labels

A sheaf on local systems with `n` points of the curve is an object of the spectral family over the
module alone with `n` labels.  Its pullbacks to further labels are the sections of its pullback to
the local systems with a finite subset of the curve and `n` marks in it.

## Main definitions and results

* `SatakeTheory.tupleReading`: the values of the sheaf at modules with marked labels.
* `SatakeTheory.isTransportOf_markedReading`: those at further labels are transports.
* `SatakeTheory.exists_restrict_markedSections`: the pullbacks as sections.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat CartesianMonoidalCategory LanglandsStatement SSet LanglandsSpectral
open LanglandsTheory.SpectralFibration LanglandsTheory.ModuleLabels

noncomputable section

namespace SatakeTheory

open LabelledOperator (markedModule markedSelf moduleMarks toMarked underMarks)

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k)))
  (W : Prestack k) (n : ℕ)

/-- The values of a sheaf on local systems with tuples at the modules with marked labels. -/
def tupleReading :
    (Prestack.QCoh (localSystemsWithTuples X W (ULift.{u} (Fin n))) : SSet.{u + 1}) ⊗
      nerve (LabelledOperator.MarkedModule.{u} n) ⟶ spectralFamily X W :=
  reading (dgOperations X W) (dgAlgebrasOf X W) (moduleFamilyProj k) (Prestack.dgPoints.algebra _)
    (moduleMarks n).hasOnePosition ((moduleMarks n).toTuples X W)
    ((moduleMarks n).toTuples_algebra X W)

/-- **At the module itself** a sheaf has its value in the fibre of the spectral family. -/
theorem lift_const_tupleReading :
    lift (𝟙 _) (SSet.const (nerveEquiv.symm (markedSelf.{u} n))) ≫ tupleReading X W n =
      fromTupleSheaves X W n ≫ (fibre _ _).ι := by
  refine Eq.trans ?_ (Subcomplex.lift_ι (correspondenceFamily.ofSections (eq_labelRoot.{u} n) _ _
    (moduleFamilyProj k) _ (labelPointsToDgPoints X W n) (labelPointsToDgPoints_algebra X W n))
    (correspondenceFamily.range_ofSections_le _ _ _ _ _ _ _)).symm
  refine (lift_const_reading (moduleMarks.{u} n).hasOnePosition
    ((moduleMarks n).toTuples_algebra X W) (markedSelf.{u} n) (eq_labelRoot.{u} n)).trans ?_
  have h : identityPoints (dgOperations X W) (markedSelf.{u} n) (labelRoot.{u} n) ≫
      (moduleMarks n).toTuples X W = labelPointsToDgPoints X W n := by
    refine ((moduleMarks.{u} n).identityPoints_toTuples (markedSelf.{u} n)
      (outputSlot_labelIdentity n) (moduleLabels n)).trans ?_
    have e : moduleLabels.{u} n ∘ (moduleMarks.{u} n).markAt (markedSelf.{u} n)
      (labelRoot.{u} n) = id := rfl
    exact (congrArg (_ ≫ ·) ((congrArg (fun f => Prestack.dgPointsMap (tupleChange X W f)) e).trans
      ((congrArg Prestack.dgPointsMap (tupleChange_id X W)).trans
        (Prestack.dgPointsMap_id _)))).trans
          ((Category.comp_id _).trans (moduleTuples_labelIdentity X W n))
  congr 1

/-- **At further labels** a sheaf has the values of its pullback to finite subsets with marks. -/
theorem whiskerLeft_tupleReading :
    _ ◁ nerveMap (toMarked.{u} n) ≫ tupleReading X W n =
      Prestack.underlyingPullback (withMarks X W (ULift.{u} (Fin n))) ▷ _ ≫
        markedReading X W n := by
  have hT := LabelledOperator.keepsLabels_underModule.{u} n
  refine (whiskerLeft_reading (moduleFamilyProj k) (moduleMarks n).hasOnePosition
    ((moduleMarks n).toTuples_algebra X W) (toMarked n) (underMarks n).hasOnePosition).trans ?_
  refine Eq.trans ?_ (whiskerRight_reading (moduleFamilyProj k) (underMarks n).hasOnePosition
    (c := Prestack.dgPointsMap (withMarks X W (ULift.{u} (Fin n))))
    (Prestack.underlyingPullback (withMarks X W (ULift.{u} (Fin n)))) rfl
      ((underMarks n).toRan X W hT) ((underMarks n).toRan_algebra X W hT) ?_).symm
  · have h : imagePointsMap (markedModule n) (dgOperations X W) (toMarked.{u} n) ≫
        (moduleMarks n).toTuples X W = (underMarks n).toRan X W hT ≫
          Prestack.dgPointsMap (withMarks X W (ULift.{u} (Fin n))) := by
      rw [ModuleMarks.toRan_withMarks, ModuleMarks.imagePointsMap_toTuples,
        LabelledOperator.moduleMarks_precomp]
      rfl
    congr 1
  · rw [ModuleMarks.toRan_withMarks]
    exact (underMarks n).toTuples_algebra X W

/-- **The values at further labels** are transports of the value at the module itself. -/
theorem isTransportOf_markedReading :
    IsTransportOf (spectralFamily.proj X W)
      (Functor.whiskerRight LabelledOperator.toRelabel PlainOperator.toHecke)
      (fst (nerve (LabelledOperator.proj.{u + 1}.Fiber (PlainOperator.moduleObject n))) _ ≫
        nerveMap Functor.Fiber.fiberInclusion)
      (snd _ _ ≫ fromTupleSheaves X W n ≫ (fibre _ _).ι)
      (_ ◁ Prestack.underlyingPullback (withMarks X W (ULift.{u} (Fin n))) ≫ (β_ _ _).hom ≫
        markedReading X W n) := by
  have hm := isCoCartesianFamily_moduleFamilyProj k
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have h := (isTransportOf_reading (p := moduleFamilyProj k) (moduleMarks.{u} n).hasOnePosition
    ((moduleMarks n).toTuples_algebra X W) (leftFibrations_dgPointsOver X W)
    (liftsAlongOutputs_localSystemPoints X W) hm.1
    (hasPartitionExtensions_of_isCoCartesianFamily hm)
    (LabelledOperator.fromSelf n)).comp_left (β_ _ _).hom
  obtain ⟨e, he⟩ := LabelledOperator.whiskerRight_fromSelf.{u} n
  rw [he] at h
  exact (h.of_eqToHom e).of_whiskerLeft.of_eq rfl
    (congrArg (snd _ _ ≫ ·) (lift_const_tupleReading X W n))
    (congrArg ((β_ _ _).hom ≫ ·) (whiskerLeft_tupleReading X W n))

variable {X W n}

/-- **The pullbacks to further labels** of a sheaf on local systems with tuples are the sections of
its pullback to the local systems with finite subsets and marks. -/
theorem exists_restrict_markedSections {R : SSet.{u + 1}}
    {r : R ⟶ nerve FactorisationOperad.{u + 1}}
    {col : pullback (spectralFamily.proj X W) (nerveMap PlainOperator.toHecke.{u + 1}) ⟶ R}
    (Y : ColourEmbedding (pullback.snd _ _) r col) :
    ∃ j : (Prestack.QCoh (localSystemsWithTuples X W (ULift.{u} (Fin n))) : SSet.{u + 1}) ⟶
        fibre (pullback.snd (spectralFamily.proj X W) (nerveMap PlainOperator.toHecke))
          (nerveEquiv.symm (PlainOperator.moduleObject n)),
      IsEquivalence j ∧ AreNaturallyEquivalent
        (j ≫ fibreMap (SectionFamily.lift Y.restrict Y.restrict_comp)
          (SectionFamily.lift_proj _ _) _)
        (Prestack.underlyingPullback (withMarks X W (ULift.{u} (Fin n))) ≫
          markedSections X W n) := by
  have sq := IsPullback.of_hasPullback (spectralFamily.proj X W) (nerveMap PlainOperator.toHecke)
  have hr := IsPullback.of_hasPullback (pullback.snd (spectralFamily.proj X W)
    (nerveMap PlainOperator.toHecke)) (nerveMap LabelledOperator.relabel.{u + 1})
  have hq := (isCoCartesianFibration_spectralFamily X W).of_isPullback sq
  have := hq.1
  obtain ⟨i, hi⟩ := exists_fibre_iso_of_isPullback sq
    (s := nerveEquiv.symm (PlainOperator.moduleObject.{u + 1} n))
    (v := nerveEquiv.symm (HeckeActionOperad.moduleObject.{u + 1} n)) (ComposableArrows.ext₀ rfl)
  have he := isEquivalence_fromTupleSheaves X W n
  have := he.2.1
  have hj : (fromTupleSheaves X W n ≫ i.inv) ≫ (fibre _ _).ι ≫ pullback.fst _ _ =
      fromTupleSheaves X W n ≫ (fibre _ _).ι :=
    (Category.assoc _ _ _).trans (congrArg (fromTupleSheaves X W n ≫ ·)
      ((Iso.inv_comp_eq i).2 hi.symm))
  refine ⟨fromTupleSheaves X W n ≫ i.inv, he.comp (isEquivalence_of_isIso i.inv), ?_⟩
  generalize fromTupleSheaves X W n ≫ i.inv = j at hj
  let s := _ ◁ Prestack.underlyingPullback (withMarks X W (ULift.{u} (Fin n))) ≫ toRelabelled
    (fst (nerve (LabelledOperator.proj.{u + 1}.Fiber (PlainOperator.moduleObject n))) _ ≫
      nerveMap Functor.Fiber.fiberInclusion) ((β_ _ _).hom ≫ markedReading X W n) rfl
  have hs : s ≫ pullback.snd _ _ = fst _ _ ≫ nerveMap Functor.Fiber.fiberInclusion :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans rfl)
  have hs' : s ≫ pullback.fst _ _ ≫ pullback.fst _ _ =
      _ ◁ Prestack.underlyingPullback (withMarks X W (ULift.{u} (Fin n))) ≫ (β_ _ _).hom ≫
        markedReading X W n :=
    (Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
      ((pullback.lift_fst_assoc _ _ _ _).trans (pullback.lift_fst _ _ _)))
  have h₁ := Y.isTransportOf_restrict.comp_left (SectionFamily.fiberPairs j)
  have h₂ : IsTransportOf (pullback.snd (spectralFamily.proj X W) (nerveMap PlainOperator.toHecke))
      LabelledOperator.toRelabel (fst _ _ ≫ nerveMap Functor.Fiber.fiberInclusion)
      (snd _ _ ≫ j ≫ (fibre _ _).ι) (s ≫ pullback.fst _ _) :=
    .of_isPullback sq ((isTransportOf_markedReading X W n).of_eq rfl
      (congrArg (snd _ _ ≫ ·) hj.symm) hs'.symm) (SectionFamily.comp_fibre_eq_fiberInclusion j) (by
        rw [Category.assoc, pullback.condition, reassoc_of% hs, Category.assoc])
  have h₃ := h₁.equivalent hq h₂ (CatTransfer.areNaturallyEquivalentOver_rfl _)
  have hY : (SectionFamily.fiberPairs j ≫ Y.restrict) ≫ pullback.snd _ _ =
      fst _ _ ≫ nerveMap Functor.Fiber.fiberInclusion :=
    (Category.assoc _ _ _).trans (congrArg (SectionFamily.fiberPairs j ≫ ·) Y.restrict_comp)
  have h₄ := SectionFamily.areNaturallyEquivalent_overFiber hY (hq.of_isPullback hr) hs
    (areNaturallyEquivalentOver_of_isPullback hr hq (hY.trans hs.symm)
      ((congrArg (AreNaturallyEquivalentOver _ · _) (Category.assoc _ _ _)).mpr h₃))
  rw [SectionFamily.comp_fibreMap_lift hY j Y.restrict_comp rfl]
  exact (congrArg (AreNaturallyEquivalent _) (SectionFamily.comp_overFiber _ _ _ rfl hs)).mpr h₄

end SatakeTheory

end
