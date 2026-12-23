import Canon.Lemmas.SatakeTheory.Tori.Localisation.Proofs.ColourSections
import Canon.Lemmas.SatakeTheory.Tori.Localisation.Proofs.LabelSquares
import Canon.Lemmas.SatakeTheory.Tori.Localisation.PullbackObjects

/-!
# Values of sheaves with marked points

A sheaf on local systems with a finite subset of the curve and `n` marks in it gives a section of
the spectral family over the labels under the `n` marks.  Its value at a map to further labels is
the restriction of the sheaf to the tuples with these labels.  The same holds for the sheaves on the
maps to a prestack from neighbourhoods of finite subsets, and their sections of colours.

## Main results

* `SatakeTheory.markedSections_value`: the values of the sections of a sheaf on local systems.
* `SatakeTheory.markedColours_value`: those of the sections of colours.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory DerivedGeometry
  InfinityCat CartesianMonoidalCategory LanglandsStatement SSet LanglandsTheory.ModuleLabels
open LanglandsTheory.RanTuples (Labels)
open LanglandsTheory.SpectralFibration (dgOperations dgAlgebrasOf)

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {W : Prestack k} {n m : ℕ} (l : Fin n → Fin (m + 1))

/-- The labels of the module alone under further labels. -/
abbrev labelsUnder (i : ULift.{u} (Fin n)) : Labels.{u} m :=
  ⟨l i.down⟩

/-- A module with further labels, over the module alone. -/
abbrev aloneFiber : LabelledOperator.proj.{u + 1}.Fiber (PlainOperator.moduleObject n) :=
  ⟨aloneOver l, rfl⟩

variable (X W) in
/-- The modules with further labels, by points of local systems with tuples. -/
theorem labelModules_ofSections : labelModules l X W =
    correspondenceFamily.ofSections (eq_labelRoot.{u} (m + 1)) (dgOperations X W)
      (dgAlgebrasOf X W) (moduleFamilyProj k) (Prestack.dgPoints.algebra _)
      (labelPointsToDgPoints X W (m + 1)) (labelPointsToDgPoints_algebra X W (m + 1)) :=
  (labelModules_eq l X W).trans (SSet.Subcomplex.lift_ι _
    (correspondenceFamily.range_ofSections_le (π := HeckeActionOperad.toFinPtd) _ _ _ _ _ _ _))

omit [CharZero k] in
/-- The marked points over the identity of a module with further labels. -/
theorem identityPoints_underMarks :
    identityPoints (dgOperations X W) (aloneFiber.{u} l) (labelRoot.{u} (m + 1)) ≫
        (LabelledOperator.underMarks n).toRan X W (LabelledOperator.keepsLabels_underModule n) =
      labelPointsToDgPoints X W (m + 1) ≫
        Prestack.dgPointsMap (withTuplesMarked X W (labelsUnder l)) := by
  refine ((LabelledOperator.underMarks.{u} n).identityPoints_toRan (aloneFiber.{u} l)
      (outputSlot_labelIdentity (m + 1)) (moduleLabels (m + 1)) _).trans ?_
  have e : moduleLabels.{u} (m + 1) ∘ (LabelledOperator.underMarks.{u} n).markAt (aloneFiber.{u} l)
      (labelRoot.{u} (m + 1)) = labelsUnder l := funext fun i => ULift.ext _ _ (Fin.ext rfl)
  exact congrArg₂ (· ≫ ·) (moduleTuples_labelIdentity X W (m + 1))
    (congrArg (fun u => Prestack.dgPointsMap (withTuplesMarked X W u)) e)

variable (X W) in
/-- The restriction of sheaves to tuples with further labels, by points over finite subsets. -/
theorem underlyingPullback_labelModules :
    Prestack.underlyingPullback (withTuplesMarked X W (labelsUnder.{u} l)) ≫ labelModules l X W =
      CartesianMonoidalCategory.lift (𝟙 _) (SSet.const (nerveEquiv.symm (aloneFiber.{u} l))) ≫
        markedReading X W n := by
  refine Eq.trans ?_ (lift_const_reading (LabelledOperator.underMarks.{u} n).hasOnePosition
    ((LabelledOperator.underMarks n).toRan_algebra X W _) (aloneFiber.{u} l)
      (eq_labelRoot.{u} (m + 1))).symm
  have h := identityPoints_underMarks (X := X) (W := W) l
  have h' : (labelPointsToDgPoints X W (m + 1) ≫
      Prestack.dgPointsMap (withTuplesMarked X W (labelsUnder l))) ≫ Prestack.dgPoints.algebra _ =
        pullback.snd _ _ ≫ dgAlgebrasOf X W := by
    rw [Category.assoc, Prestack.dgPointsMap_algebra, labelPointsToDgPoints_algebra]
  refine (congrArg (Prestack.underlyingPullback _ ≫ ·) (labelModules_ofSections X W l)).trans
    ((underlyingPullback_ofSections (eq_labelRoot.{u} (m + 1))
      (withTuplesMarked X W (labelsUnder.{u} l)) _ (labelPointsToDgPoints_algebra X W (m + 1))
      h').trans ?_)
  congr 1
  exact h.symm

/-- **The value of the sections of a sheaf** at further labels is its restriction to the tuples
with these labels. -/
theorem markedSections_value
    {F : (Prestack.QCoh (localSystemsWithTuples X W (Labels.{u} m)) : SSet.{u + 1}) ⟶
      fibre (pullback.snd _ _ : relabelledSystems X W ⟶ _) (nerveEquiv.symm (aloneOver.{u} l))}
    (hF : F ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ _ = labelModules l X W) :
    markedSections X W n ≫ SectionFamily.fibreValue (SectionFamily.fiberVertex (aloneFiber l)) =
      Prestack.underlyingPullback (withTuplesMarked X W (labelsUnder l)) ≫ F := by
  refine (cancel_mono (fibre _ _).ι).1 (relabelledSystems_hom_ext ?_ ?_)
  · exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (fibre_ι_comp _ _)).trans
      (comp_const _ _))).trans ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (fibre_ι_comp _ _)).trans (comp_const _ _))).symm
  · refine ((congrArg (· ≫ pullback.fst _ _ ≫ pullback.fst _ _) ((Category.assoc _ _ _).trans
      (SectionFamily.overFiber_value _ _ (aloneFiber l)))).trans ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (toRelabelled_fst _ _ _)))).trans ?_
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hF).trans
      (underlyingPullback_labelModules X W l))).symm
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ markedReading X W n)
      (CartesianMonoidalCategory.hom_ext _ _ rfl rfl))

omit [CharZero k] in
/-- The marked points over the identity of a colour with further labels. -/
theorem identityPoints_underColours :
    identityPoints (g := Functor.Fiber.fiberInclusion ⋙ LabelledOperator.coloursLast)
        (colourOperations X W) (aloneFiber.{u} l) (0 : Fin 1) ≫
        (LabelledOperator.underMarks n).colourMarks.toRan X W
          (LabelledOperator.underMarks n).keepsLabels_colours =
      colourSpread X W (κ := InfinityCat.Operation.identity _ _)
          ((allLabels.{u} l).colourMarks.cluster oneObject _)
          ((allLabels.{u} l).colourMarks.isHecke oneObject _) (furtherLabels l) ≫
        Prestack.dgPointsMap (spreadMarked X W (labelsUnder l)) := by
  refine ((LabelledOperator.underMarks.{u} n).colourMarks.identityPoints_toRan (aloneFiber.{u} l)
      (0 : Fin 1) (furtherLabels l) _).trans ?_
  have e : furtherLabels.{u} l ∘ (LabelledOperator.underMarks.{u} n).colourMarks.mark
      (aloneFiber.{u} l) (0 : Fin 1) = labelsUnder l := funext fun i => ULift.ext _ _ (Fin.ext rfl)
  exact congrArg₂ (· ≫ ·) rfl (congrArg (fun u => Prestack.dgPointsMap (spreadMarked X W u)) e)

variable (X W) in
/-- The restriction of sheaves to colours with further labels, by points over finite subsets. -/
theorem underlyingPullback_labelColours :
    Prestack.underlyingPullback (spreadMarked X W (labelsUnder.{u} l)) ≫ labelColours l X W =
      CartesianMonoidalCategory.lift (𝟙 _) (SSet.const (nerveEquiv.symm (aloneFiber.{u} l))) ≫
        labelledColours X W n := by
  refine pullback.hom_ext ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (labelColours_fst l X W)).trans
      ((comp_const _ _).trans (Eq.symm ?_)))
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (labelledColours_fst X W n)).trans
      ((lift_snd_assoc _ _ _).trans ((const_comp _ _).trans (congrArg SSet.const ?_))))
    exact ComposableArrows.ext₀ rfl
  · have h := identityPoints_underColours (X := X) (W := W) l
    have h' : (colourSpread X W (κ := InfinityCat.Operation.identity _ _)
          ((allLabels.{u} l).colourMarks.cluster oneObject _)
          ((allLabels.{u} l).colourMarks.isHecke oneObject _) (furtherLabels l) ≫
        Prestack.dgPointsMap (spreadMarked X W (labelsUnder l))) ≫ Prestack.dgPoints.algebra _ =
          pullback.snd _ _ ≫ colourAlgebras X W := by
      rw [Category.assoc, Prestack.dgPointsMap_algebra, colourSpread_algebra]
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (labelColours_snd l X W)).trans
      ((underlyingPullback_ofSections (eq_furtherColour.{u} l)
        (spreadMarked X W (labelsUnder.{u} l)) _ (colourSpread_algebra X W _ _ _) h').trans
          (Eq.symm ?_)))
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
      ((lift_const_reading (LabelledOperator.underMarks.{u} n).colourMarks.hasOnePosition
        ((LabelledOperator.underMarks n).colourMarks.toRan_algebra X W _) (aloneFiber.{u} l)
          (eq_furtherColour.{u} l)).trans ?_))
    congr 1

/-- **The value of the sections of colours of a sheaf** at further labels is its restriction to the
tuples with these labels. -/
theorem markedColours_value
    {E : (Prestack.QCoh (spreadPrestack X W (Labels.{u} m)) : SSet.{u + 1}) ⟶
      fibre (pullback.fst (nerveMap LabelledOperator.coloursLast)
        (representationFamily.proj X W)) (nerveEquiv.symm (aloneOver.{u} l))}
    (hE : E ≫ (fibre _ _).ι = labelColours l X W) :
    markedColours X W n ≫ SectionFamily.fibreValue (SectionFamily.fiberVertex (aloneFiber l)) =
      Prestack.underlyingPullback (spreadMarked X W (labelsUnder l)) ≫ E := by
  refine (cancel_mono (fibre _ _).ι).1 ?_
  refine ((Category.assoc _ _ _).trans
      (SectionFamily.overFiber_value _ _ (aloneFiber l))).trans ?_
  refine Eq.trans ?_ ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hE).trans
      (underlyingPullback_labelColours X W l))).symm
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ labelledColours X W n)
      (CartesianMonoidalCategory.hom_ext _ _ rfl rfl))

end SatakeTheory

end
