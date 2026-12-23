import Canon.Lemmas.SatakeTheory.Tori.Localisation.NewColours
import Canon.Lemmas.SatakeTheory.Tori.Localisation.Proofs.EvaluatedMarks
import Canon.Lemmas.SatakeTheory.Tori.Localisation.RelabelledSystems

/-!
# Evaluation over a module with further labels

Over a module alone with further labels the colours are the sheaves on the prestack spread over the
tuples with these labels, and the modules are the sheaves on local systems with such a tuple.
Evaluation is the restriction of local systems to the formal neighbourhoods of the tuples.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.2.

## Main definitions and results

* `SatakeTheory.ModuleMarks.colourReading`, `SatakeTheory.ModuleMarks.tupleReading`: sheaves read at
  marked labels, with `SatakeTheory.ModuleMarks.colourReading_evaluation`.
* `SatakeTheory.exists_isEquivalence_labelColours`, `SatakeTheory.exists_isEquivalence_labelModules`:
  the colours and the modules over further labels.
* `SatakeTheory.comp_fibreMap_relabelledEvaluation`: evaluation over further labels.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat CartesianMonoidalCategory LanglandsStatement SSet LanglandsTheory.ModuleLabels
open LanglandsTheory.RanTuples (Labels wholeObj)
open LanglandsTheory.SpectralFibration (dgOperations dgAlgebrasOf)

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k]

namespace ModuleMarks

variable {D : Type (u + 1)} [Category.{0} D] {g : D ⥤ LabelledOperator.{u + 1}} {ι : Type u}
  (m : ModuleMarks (g ⋙ LabelledOperator.relabel ⋙ PlainOperator.toHecke) ι)

/-- Sheaves on the prestack spread over tuples, read at the colours for the new labels. -/
def colourReading (X : Over (Spec (CommRingCat.of k))) (W : Prestack k) :
    (Prestack.QCoh (spreadPrestack X W ι) : SSet.{u + 1}) ⊗ nerve D ⟶
      pullback (nerveMap LabelledOperator.coloursLast) (representationFamily.proj X W) :=
  pullback.lift (snd _ _ ≫ nerveMap g) (reading (colourOperations X W) (colourAlgebras X W)
    (moduleFamilyProj k) (Prestack.dgPoints.algebra _) m.colourMarks.hasOnePosition
      (m.colourMarks.toTuples X W) (m.colourMarks.toTuples_algebra X W)) (Category.assoc _ _ _)

/-- Sheaves on local systems with tuples, read at the modules with new labels. -/
def tupleReading (X : Over (Spec (CommRingCat.of k))) (W : Prestack k) :
    (Prestack.QCoh (localSystemsWithTuples X W ι) : SSet.{u + 1}) ⊗ nerve D ⟶ spectralFamily X W :=
  reading (dgOperations X W) (dgAlgebrasOf X W) (moduleFamilyProj k) (Prestack.dgPoints.algebra _)
    m.hasOnePosition (m.toTuples X W) (m.toTuples_algebra X W)

/-- **Evaluation of the colours** is the restriction of local systems to the formal neighbourhoods
of the tuples. -/
theorem colourReading_evaluation {X : Over (Spec (CommRingCat.of k))}
    (x₀ : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) (W : Prestack k) :
    m.colourReading X W ≫ evaluation x₀ W =
      Prestack.underlyingPullback (restrictToTuple X W ι) ▷ nerve D ≫ m.tupleReading X W := by
  refine (reading_span LabelledOperator.lastPositions (evaluatedDGPoints x₀ W)
    (evaluatedDGPoints_toOperation x₀ W) (evaluatedDGPoints_snd x₀ W) m.colourMarks.hasOnePosition
      m.hasOnePosition (m.colourMarks.toTuples_algebra X W)).trans ?_
  have hb : (m.toTuples X W ≫ Prestack.dgPointsMap (restrictToTuple X W ι)) ≫
      Prestack.dgPoints.algebra _ = pullback.snd _ _ ≫ dgAlgebrasOf X W := by
    rw [Category.assoc, Prestack.dgPointsMap_algebra, m.toTuples_algebra]
  refine Eq.trans ?_ (whiskerRight_reading (moduleFamilyProj k) m.hasOnePosition
    (Prestack.underlyingPullback (restrictToTuple X W ι)) rfl _ _ hb).symm
  congr 1
  exact evaluatedImage_toTuples x₀ W m

end ModuleMarks

/-- **Sheaves on the spread prestack as representations** over a tuple that is one Hecke colour. -/
theorem fromSpreadSheaves_eq_ofSections (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)
    {m : ℕ} {P : FactorisationOperad.{u + 1}} (hP : P = wholeObj m)
    {r : Fin (FactorisationOperad.toFinPtd.obj P).card} (hr : ∀ s, s = r)
    (hκ : ∀ i j, (P.colour r).cluster i j) (hs : (P.colour r).isHecke = true)
    (e : (P.colour r).Label ≃ Labels.{u} m) (he : ∀ i, (e i).down.val = i.val) :
    fromSpreadSheaves X W m ≫ (fibre _ _).ι = correspondenceFamily.ofSections hr
      (colourOperations X W) (colourAlgebras X W) (moduleFamilyProj k) (Prestack.dgPoints.algebra _)
        (colourSpread X W (κ := InfinityCat.Operation.identity P r) hκ hs e)
          (colourSpread_algebra X W (κ := InfinityCat.Operation.identity P r) hκ hs e) := by
  subst hP
  obtain rfl := hr (0 : Fin 1)
  obtain rfl : e = oneLabels m true := Equiv.ext fun i => ULift.ext _ _ (Fin.ext (he i))
  refine (SSet.Subcomplex.lift_ι _ (correspondenceFamily.range_ofSections_le
    (π := FactorisationOperad.toFinPtd) _ _ _ _ _ _ _)).trans ?_
  congr 1
  exact (colourSpread_oneOperation X W m).symm

/-- The category with one object and its identity. -/
abbrev OneObject : Type (u + 1) :=
  InducedCategory (Discrete PUnit.{1}) fun _ : PUnit.{u + 2} => ⟨⟨⟩⟩

/-- Its object. -/
def oneObject : OneObject.{u} :=
  PUnit.unit

variable {s m : ℕ} (l : Fin s → Fin (m + 1))

/-- A module alone with further labels. -/
abbrev aloneOver : LabelledOperator.{u + 1} :=
  ⟨PlainOperator.moduleObject s, m, l⟩

/-- All labels of a module with further labels, as marks. -/
noncomputable def allLabels : ModuleMarks ((Functor.const OneObject.{u}).obj (aloneOver.{u} l) ⋙
    LabelledOperator.relabel ⋙ PlainOperator.toHecke) (Labels.{u} m) where
  card_points _ := rfl
  card_scalars _ := rfl
  mark _ i := i.down
  label_mark _ i := congrFun (congrArg HeckeActionOperad.Hom.label
    ((LabelledOperator.relabel ⋙ PlainOperator.toHecke).map_id (aloneOver.{u} l))) i.down

/-- The further labels give one Hecke colour. -/
theorem coloursLast_aloneOver :
    LabelledOperator.coloursLast.obj (aloneOver.{u} l) = wholeObj m :=
  congrArg (FactorisationOperad.mk (FinPtd.of 1))
    (funext fun i => (allLabels.{u} l).colour_eq oneObject i)

/-- It is the only one. -/
theorem eq_furtherColour (i : Fin (FactorisationOperad.toFinPtd.obj
    (LabelledOperator.coloursLast.obj (aloneOver.{u} l))).card) : i = (0 : Fin 1) :=
  Subsingleton.elim (α := Fin 1) i 0

/-- The labels of this colour. -/
def furtherLabels :
    ((LabelledOperator.coloursLast.obj (aloneOver.{u} l)).colour (0 : Fin 1)).Label ≃
      Labels.{u} m :=
  (finCongr (congrArg (fun c => c.size + 1)
    ((allLabels.{u} l).colour_eq oneObject (0 : Fin 1)))).trans Equiv.ulift.symm

variable (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)

/-- Sheaves on the prestack spread over the tuples with the further labels, as their colours. -/
def labelColours : (Prestack.QCoh (spreadPrestack X W (Labels.{u} m)) : SSet.{u + 1}) ⟶
    pullback (nerveMap LabelledOperator.coloursLast) (representationFamily.proj X W) :=
  CartesianMonoidalCategory.lift (𝟙 _) (SSet.const (nerveEquiv.symm oneObject.{u})) ≫
    (allLabels.{u} l).colourReading X W

/-- Sheaves on local systems with tuples with the further labels, as modules. -/
def labelModules : (Prestack.QCoh (localSystemsWithTuples X W (Labels.{u} m)) : SSet.{u + 1}) ⟶
    spectralFamily X W :=
  CartesianMonoidalCategory.lift (𝟙 _) (SSet.const (nerveEquiv.symm oneObject.{u})) ≫
    (allLabels.{u} l).tupleReading X W

/-- The labels of the colours. -/
theorem labelColours_fst : labelColours l X W ≫ pullback.fst _ _ =
    SSet.const (nerveEquiv.symm (aloneOver.{u} l)) := by
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
    ((lift_snd_assoc _ _ _).trans ((const_comp _ _).trans (congrArg SSet.const ?_))))
  exact ComposableArrows.ext₀ rfl

/-- The colours are given by the points of the spread prestack. -/
theorem labelColours_snd : labelColours l X W ≫ pullback.snd _ _ =
    correspondenceFamily.ofSections (eq_furtherColour.{u} l) (colourOperations X W)
      (colourAlgebras X W) (moduleFamilyProj k) (Prestack.dgPoints.algebra _)
      (colourSpread X W (κ := InfinityCat.Operation.identity _ _)
        ((allLabels.{u} l).colourMarks.cluster oneObject _)
        ((allLabels.{u} l).colourMarks.isHecke oneObject _) (furtherLabels l))
      (colourSpread_algebra X W (κ := InfinityCat.Operation.identity _ _) _ _ _) := by
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_)
  refine (lift_const_reading (ζ := (allLabels.{u} l).colourMarks.toTuples X W)
    (allLabels.{u} l).colourMarks.hasOnePosition
      ((allLabels.{u} l).colourMarks.toTuples_algebra X W) oneObject
        (eq_furtherColour.{u} l)).trans ?_
  have h := (allLabels.{u} l).colourMarks.identityPoints_toTuples (X := X) (W := W) oneObject
    (0 : Fin 1) (furtherLabels l)
  rw [show furtherLabels l ∘ (allLabels.{u} l).colourMarks.mark oneObject (0 : Fin 1) = id from
    funext fun _ => rfl, spreadDiagonal_id, Prestack.dgPointsMap_id, Category.comp_id] at h
  congr 1

/-- They are the representations over the colour. -/
theorem labelColours_eq : labelColours l X W ≫ pullback.snd _ _ =
    fromSpreadSheaves X W m ≫ (fibre (representationFamily.proj X W) _).ι :=
  (labelColours_snd l X W).trans (fromSpreadSheaves_eq_ofSections X W (coloursLast_aloneOver l)
    (eq_furtherColour.{u} l) ((allLabels.{u} l).colourMarks.cluster oneObject (0 : Fin 1))
    ((allLabels.{u} l).colourMarks.isHecke oneObject (0 : Fin 1)) (furtherLabels l)
    fun _ => rfl).symm

/-- The modules are given by the points of the local systems with tuples. -/
theorem labelModules_eq :
    labelModules l X W = fromTupleSheaves X W (m + 1) ≫ (fibre (spectralFamily.proj X W) _).ι := by
  refine (lift_const_reading (ζ := (allLabels.{u} l).toTuples X W) (allLabels.{u} l).hasOnePosition
    ((allLabels.{u} l).toTuples_algebra X W) oneObject (eq_labelRoot.{u} (m + 1))).trans
      (Eq.trans ?_ (SSet.Subcomplex.lift_ι _ (correspondenceFamily.range_ofSections_le
        (π := HeckeActionOperad.toFinPtd) _ _ _ _ _ _ _)).symm)
  have h : moduleTuples X W (outputSlot_labelIdentity (m + 1)) (moduleLabels (m + 1)) ≫
      Prestack.dgPointsMap (tupleChange X W id) = labelPointsToDgPoints X W (m + 1) := by
    rw [tupleChange_id, Prestack.dgPointsMap_id, Category.comp_id, moduleTuples_labelIdentity]
  congr 1
  exact ((allLabels.{u} l).identityPoints_toTuples (X := X) (W := W) oneObject
    (outputSlot_labelIdentity (m + 1)) (moduleLabels (m + 1))).trans h

/-- **Over the further labels the colours are the sheaves on the spread prestack.** -/
theorem exists_isEquivalence_labelColours :
    ∃ E : (Prestack.QCoh (spreadPrestack X W (Labels.{u} m)) : SSet.{u + 1}) ⟶
        fibre (pullback.fst (nerveMap LabelledOperator.coloursLast)
          (representationFamily.proj X W)) (nerveEquiv.symm (aloneOver.{u} l)),
      IsEquivalence E ∧ E ≫ (fibre _ _).ι = labelColours l X W := by
  obtain ⟨i, hi⟩ := exists_fibre_iso_of_isPullback (IsPullback.of_hasPullback
    (nerveMap LabelledOperator.coloursLast) (representationFamily.proj X W)).flip
    (s := nerveEquiv.symm (aloneOver.{u} l)) (v := nerveEquiv.symm (wholeObj.{u} m))
    (ComposableArrows.ext₀ (coloursLast_aloneOver l))
  have := (LanglandsSpectral.isCoCartesianFibration_representationFamily X W).1
  have hE := isEquivalence_fromSpreadSheaves X W m
  have := hE.2.1
  refine ⟨fromSpreadSheaves X W m ≫ i.inv, hE.comp (isEquivalence_of_isIso i.inv),
    pullback.hom_ext ?_ ?_⟩
  · exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (fibre_ι_comp _ _)).trans
      (comp_const _ _))).trans (labelColours_fst l X W).symm
  · rw [Category.assoc, Category.assoc, ← hi, i.inv_hom_id_assoc]
    exact (labelColours_eq l X W).symm

omit [CharZero k] in
/-- The modules with new labels are a base change of the spectral family. -/
theorem isPullback_relabelledSystems :
    IsPullback (pullback.fst (pullback.snd (spectralFamily.proj X W)
        (nerveMap PlainOperator.toHecke.{u + 1})) (nerveMap LabelledOperator.relabel) ≫
          pullback.fst _ _) (pullback.snd _ _) (spectralFamily.proj X W)
      (nerveMap (LabelledOperator.relabel ⋙ PlainOperator.toHecke)) :=
  (IsPullback.of_hasPullback _ _).paste_horiz (IsPullback.of_hasPullback _ _)

/-- **Over the further labels the modules are the sheaves on local systems with tuples.** -/
theorem exists_isEquivalence_labelModules :
    ∃ F : (Prestack.QCoh (localSystemsWithTuples X W (Labels.{u} m)) : SSet.{u + 1}) ⟶
        fibre (pullback.snd _ _ : relabelledSystems X W ⟶ _) (nerveEquiv.symm (aloneOver.{u} l)),
      IsEquivalence F ∧
        F ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ _ = labelModules l X W := by
  obtain ⟨i, hi⟩ := exists_fibre_iso_of_isPullback (isPullback_relabelledSystems X W)
    (s := nerveEquiv.symm (aloneOver.{u} l))
    (v := nerveEquiv.symm (HeckeActionOperad.moduleObject.{u + 1} (m + 1)))
    (ComposableArrows.ext₀ rfl)
  have := (LanglandsTheory.SpectralFibration.isCoCartesianFibration_spectralFamily X W).1
  have hE := isEquivalence_fromTupleSheaves X W (m + 1)
  have := hE.2.1
  refine ⟨fromTupleSheaves X W (m + 1) ≫ i.inv, hE.comp (isEquivalence_of_isIso i.inv), ?_⟩
  rw [Category.assoc, ← hi, i.inv_hom_id_assoc, labelModules_eq]

variable {X W l}

/-- **Over the further labels evaluation is restriction** to the formal neighbourhoods of the
tuples. -/
theorem comp_fibreMap_relabelledEvaluation (x₀ : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)
    {E : (Prestack.QCoh (spreadPrestack X W (Labels.{u} m)) : SSet.{u + 1}) ⟶
      fibre (pullback.fst (nerveMap LabelledOperator.coloursLast)
        (representationFamily.proj X W)) (nerveEquiv.symm (aloneOver.{u} l))}
    (hE : E ≫ (fibre _ _).ι = labelColours l X W)
    {F : (Prestack.QCoh (localSystemsWithTuples X W (Labels.{u} m)) : SSet.{u + 1}) ⟶
      fibre (pullback.snd _ _ : relabelledSystems X W ⟶ _) (nerveEquiv.symm (aloneOver.{u} l))}
    (hF : F ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ _ = labelModules l X W) :
    E ≫ InfinityCat.fibreMap (relabelledEvaluation x₀ W) (relabelledEvaluation_snd x₀ W) _ =
      Prestack.underlyingPullback (restrictToTuple X W _) ≫ F := by
  refine (cancel_mono (fibre _ _).ι).1 (relabelledSystems_hom_ext ?_ ?_)
  · exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (fibre_ι_comp _ _)).trans
      (comp_const _ _))).trans ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (fibre_ι_comp _ _)).trans (comp_const _ _))).symm
  · have h₁ : InfinityCat.fibreMap (relabelledEvaluation x₀ W) (relabelledEvaluation_snd x₀ W)
        (nerveEquiv.symm (aloneOver.{u} l)) ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ _ =
          (fibre _ _).ι ≫ evaluation x₀ W :=
      (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ pullback.fst _ _ ≫ pullback.fst _ _)
        (Straightening.fibreMap_ι _ _ _)).trans ((Category.assoc _ _ _).trans
          (congrArg (_ ≫ ·) (relabelledEvaluation_fst x₀ W))))
    refine (Category.assoc _ _ _).trans ((congrArg (E ≫ ·) h₁).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ evaluation x₀ W) hE).trans
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
          ((allLabels.{u} l).colourReading_evaluation x₀ W)).trans ?_)))))
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hF)).symm
    refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
    exact congrArg (· ≫ (allLabels.{u} l).tupleReading X W)
      (CartesianMonoidalCategory.hom_ext _ _ rfl rfl)

end SatakeTheory

end
