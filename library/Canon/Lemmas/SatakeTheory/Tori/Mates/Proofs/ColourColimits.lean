import Canon.Bridge.Proofs.DerivedGeometry.BaseChange.AffineSource
import Canon.Bridge.Proofs.DerivedGeometry.IndProper.QCohHomotopy
import Canon.Lemmas.FurtherTheory.RelativeTensor.Universal
import Canon.Lemmas.InfinityCat.Operators.TensorComm
import Canon.Lemmas.InfinityCat.Proofs.TensorInvariance
import Canon.Lemmas.SatakeTheory.Existence.TupleColimits
import Canon.Lemmas.SatakeTheory.Tori.Fibres.EquivalenceCancel
import Canon.Lemmas.SatakeTheory.Tori.Mates.ColourMates
import Canon.Lemmas.SatakeTheory.Tori.Mates.Proofs.ColourWords
import Canon.Lemmas.SatakeTheory.Tori.Orbit.RepresentationPairs

/-!
# Colimits and the action of a sheaf on universal colours

Colours beside a module are determined by the kept colours and by the new colour alone.  Hence
letting a sheaf act on the universal colours of a module is the tensor product of the sheaf with
these colours, and preserves small colimits in the sheaf and in the module as soon as the universal
colours preserve them.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.2.

## Main results

* `SatakeTheory.ColourEmbedding.areNaturallyEquivalent_of_kept`: colours beside a module are
  determined by two parts.
* `SatakeTheory.ColourEmbedding.preservesColimitsInEachVariable_of_carries`: colimits in the sheaf
  and in the module.
-/

universe w u

open CategoryTheory AlgebraicGeometry SSet Simplicial MonoidalCategory CartesianMonoidalCategory
  Opposite Limits InfinityCat DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  LanglandsSpectral LanglandsTheory InfinityCat.SymmetricMonoidalInfinityCategory
  InfinityCat.Operators
open LanglandsTheory.RanTuples (Labels)

noncomputable section

namespace SatakeTheory.ColourEmbedding

open LabelledOperator

section

variable {E R : SSet.{w}} {q : E ⟶ nerve PlainOperator.{w}} {r : R ⟶ nerve FactorisationOperad.{w}}
  {col : E ⟶ R} (Y : ColourEmbedding q r col) (hr : IsCoCartesianFibration r)

include hr

/-- The kept part of the universal colours of a module are its colours. -/
theorem areNaturallyEquivalent_adjoint_keptMap
    (hcol : col ≫ r = q ≫ nerveMap PlainOperator.colours) (s : nerve LabelledOperator.{w} _⦋0⦌) :
    AreNaturallyEquivalent
      (fibreMap Y.adjoint Y.isOver.2.1 s ≫ fibreMap Y.keptMap Y.keptMap_comp s)
      (fibreMap (moduleColours hcol) (moduleColours_comp hcol) s) := by
  have h : (Y.adjoint ≫ Y.keptMap) ≫ pullback.snd _ _ = pullback.snd q (nerveMap relabel) := by
    rw [Category.assoc, Y.keptMap_comp]
    exact Y.isOver.2.1
  have hk : Y.keptMap ≫ pullback.fst _ _ = Y.kept := pullback.lift_fst _ _ _
  have hc : moduleColours hcol ≫ pullback.fst _ _ = pullback.fst _ _ ≫ col :=
    pullback.lift_fst _ _ _
  exact AreNaturallyEquivalentOver.fibreMap (hF := h) (hG := moduleColours_comp hcol)
    (areNaturallyEquivalentOver_of_isPullback (.of_hasPullback _ _) hr
      (h.trans (moduleColours_comp hcol).symm) (by
        rw [Category.assoc, hk, hc]
        exact Y.adjoint_kept)) s

/-- **Colours beside a module are determined** by the kept ones and by the new one alone. -/
theorem areNaturallyEquivalent_of_kept
    (hR : ∀ X : LabelledOperator.{w},
      ∃ (T : (fibre r (nerveEquiv.symm (LabelledOperator.colours.obj X)) : SSet.{w}) ⟶
            fibre r (nerveEquiv.symm X.operator.points))
        (T' : (fibre r (nerveEquiv.symm (LabelledOperator.colours.obj X)) : SSet.{w}) ⟶
            fibre r (nerveEquiv.symm (LabelledOperator.colours.obj X.moduleAlone))),
        IsAssociatedFunctor r (nerve.edgeMk (forgetFirst X.operator.points X.card)) T ∧
          IsAssociatedFunctor r (nerve.edgeMk (LabelledOperator.colours.map X.toModuleAlone)) T' ∧
            IsEquivalence (lift T T'))
    {X : LabelledOperator.{w}} {K : SSet.{w}}
    {w w' : K ⟶ fibre (pullback.snd r (nerveMap LabelledOperator.colours)) (nerveEquiv.symm X)}
    (h : AreNaturallyEquivalent (w ≫ fibreMap Y.keptMap Y.keptMap_comp _)
      (w' ≫ fibreMap Y.keptMap Y.keptMap_comp _))
    {n : K ⟶ fibre (pullback.snd r (nerveMap LabelledOperator.colours))
      (nerveEquiv.symm X.moduleAlone)}
    (hw : Carries (pullback.snd r (nerveMap LabelledOperator.colours)) X.toModuleAlone w n)
    (hw' : Carries (pullback.snd r (nerveMap LabelledOperator.colours)) X.toModuleAlone w' n) :
    AreNaturallyEquivalent w w' := by
  have sM := IsPullback.of_hasPullback r (nerveMap LabelledOperator.colours.{w})
  have hM := IsCoCartesianFibration.of_isPullback sM hr
  obtain ⟨T, T', hT, hT', hTT'⟩ := hR X
  obtain ⟨a, ha⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hM
    (nerve.edgeMk X.toModuleAlone)
  have hE := isEquivalence_lift_kept (θ := Functor.whiskerRight LabelledOperator.act
    PlainOperator.colours) hr sM (.of_hasPullback r (nerveMap (relabel ⋙ PlainOperator.colours)))
      Y.keptMap_comp (by
        have hκ : Y.keptMap ≫ pullback.fst _ _ = Y.kept := pullback.lift_fst _ _ _
        rw [hκ]
        exact Y.isTransportOf_kept) X.toModuleAlone hT hT' hTT' ha
  have := hM.1
  have := quasicategory_fibre (pullback.snd r (nerveMap LabelledOperator.colours))
    (nerveEquiv.symm X.moduleAlone)
  have := hE.1
  refine hE.cancel_right ?_
  rw [comp_lift, comp_lift]
  exact h.prod_lift
    (((carries_comp ha w).unique hM hw).trans ((carries_comp ha w').unique hM hw').symm)

end

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} {W : Prestack k}
  {E : SSet.{u + 1}} {q : E ⟶ nerve PlainOperator.{u + 1}} {col : E ⟶ representationFamily X W}
  (Y : ColourEmbedding q (representationFamily.proj X W) col) {m : ℕ}

/-- **The action of a sheaf on universal colours preserves small colimits** in each variable. -/
theorem preservesColimitsInEachVariable_of_carries (hq : IsCoCartesianFibration q)
    (hcol : col ≫ representationFamily.proj X W = q ≫ nerveMap PlainOperator.colours)
    (hcc : ∀ e, IsCoCartesianEdge q e →
      IsCoCartesianEdge (representationFamily.proj X W) (col.app _ e))
    (hid : ∀ {X : PlainOperator.{u + 1}} {n : ℕ} (f : X ⟶ PlainOperator.moduleObject n),
      (∀ a, HeckeActionOperad.Hom.act f a = none) →
      Function.Bijective (HeckeActionOperad.Hom.label f) →
      ∃ F : (fibre q (nerveEquiv.symm X) : SSet.{u + 1}) ⟶
          fibre q (nerveEquiv.symm (PlainOperator.moduleObject n)),
        IsAssociatedFunctor q (nerve.edgeMk f) F ∧ IsEquivalence (lift (colourMap hcol _) F))
    {P : (QCoh (spreadPrestack X W (Labels.{u} m)) : SSet.{u + 1}) ⟶
      fibre (pullback.snd (representationFamily.proj X W)
        (nerveMap (relabel ⋙ PlainOperator.colours)))
          (nerveEquiv.symm (labelled (withModule ⟨FinPtd.of 0, Fin.elim0⟩ m) m))}
    (hP : P ≫ (fibre _ _).ι ≫ pullback.fst _ _ = fromSpreadSheaves X W m ≫ (fibre _ _).ι)
    {B : SSet.{u + 1}} [Quasicategory B] {M : B ⟶ fibre (pullback.snd q (nerveMap relabel))
      (nerveEquiv.symm (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m))}
    (hM : SSet.PreservesSmallColimits.{u} (M ≫ fibreMap Y.adjoint Y.isOver.2.1 _))
    {a : (QCoh (spreadPrestack X W (Labels.{u} m)) : SSet.{u + 1}) ⊗ B ⟶
      fibre (pullback.snd q (nerveMap relabel))
        (nerveEquiv.symm (labelled (withModule ⟨FinPtd.of 0, Fin.elim0⟩ m) m))}
    (ha : AreNaturallyEquivalent (a ≫ fibreMap (moduleColours hcol) (moduleColours_comp hcol) _)
      (fst _ _ ≫ P))
    (ha' : Carries (pullback.snd q (nerveMap relabel))
      (toModuleAlone (labelled (withModule.{u + 1} ⟨FinPtd.of 0, Fin.elim0⟩ m) m)) a (snd _ _ ≫ M))
    {c : (QCoh (spreadPrestack X W (Labels.{u} m)) : SSet.{u + 1}) ⊗ B ⟶
      fibre (pullback.snd (representationFamily.proj X W) (nerveMap LabelledOperator.colours))
        (nerveEquiv.symm (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m))}
    (hc : Carries (pullback.snd (representationFamily.proj X W) (nerveMap LabelledOperator.colours))
      (actOn ⟨FinPtd.of 0, Fin.elim0⟩ m) (a ≫ fibreMap Y.adjoint Y.isOver.2.1 _) c) :
    PreservesColimitsInEachVariable.{u} c := by
  have := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  have hr := isCoCartesianFibration_representationFamily X W
  have hR := exists_isEquivalence_lift_representations X W
  have hpr : IsCoCartesianFibration
      (pullback.snd (representationFamily.proj X W) (nerveMap LabelledOperator.colours)) :=
    .of_isPullback (IsPullback.of_hasPullback _ _) hr
  have := hpr.1
  have := (IsCoCartesianFibration.of_isPullback (IsPullback.of_hasPullback
    (representationFamily.proj X W) (nerveMap (relabel ⋙ PlainOperator.colours))) hr).1
  have := quasicategory_fibre (pullback.snd (representationFamily.proj X W)
    (nerveMap (relabel ⋙ PlainOperator.colours)))
      (nerveEquiv.symm (labelled (withModule.{u + 1} ⟨FinPtd.of 0, Fin.elim0⟩ m) m))
  obtain ⟨J, hJ, hJ'⟩ : ∃ J : (QCoh (spreadPrestack X W (Labels.{u} m)) : SSet.{u + 1}) ⟶
      fibre (pullback.snd (representationFamily.proj X W) (nerveMap LabelledOperator.colours))
        (nerveEquiv.symm (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m)), IsEquivalence J ∧
      J ≫ (fibre _ _).ι ≫ pullback.fst _ _ = fromSpreadSheaves X W m ≫ (fibre _ _).ι :=
    exists_newColours_of_spreadSheaves X W (id : Fin (m + 1) → Fin (m + 1))
  have := hJ.1
  have := hJ.2.1
  obtain ⟨-, -, G, hG, hG'⟩ := id hJ
  have hGe : IsEquivalence G := ⟨hJ.2.1, hJ.1, J, hG'.symm, hG.symm⟩
  -- the universal colours of modules, as sheaves
  let U : B ⟶ (QCoh (spreadPrestack X W (Labels.{u} m)) : SSet.{u + 1}) :=
    (M ≫ fibreMap Y.adjoint Y.isOver.2.1 _) ≫ G
  have hU : SSet.PreservesSmallColimits.{u} U :=
    PresentableObj.preservesSmallColimits_comp hM hGe.preservesSmallColimits
  have hUJ : AreNaturallyEquivalent (U ≫ J) (M ≫ fibreMap Y.adjoint Y.isOver.2.1 _) :=
    (congrArg₂ AreNaturallyEquivalent (Category.assoc _ _ _).symm (Category.comp_id _)).mp
      (hG'.comp_left (M ≫ fibreMap Y.adjoint Y.isOver.2.1 _))
  -- what the sheaf and the universal colour give is their tensor product
  obtain ⟨T, hT⟩ := Operators.exists_tensorProduct
    (qcohMonoidal hm (spreadPrestack X W (Labels.{u} m)))
  obtain ⟨_, _, _, hN⟩ := exists_isPointwiseTensorOf_pair hT
    (areNaturallyEquivalent_tensor_comm hT (snd _ _ ≫ U) (fst _ B))
  obtain ⟨w, hw, hforget, hact⟩ := Y.exists_twoColours hN.isTensorOfSheaves Y.keptMap_comp hP hJ'
  have hw' : AreNaturallyEquivalent (a ≫ fibreMap Y.adjoint Y.isOver.2.1 _) w :=
    Y.areNaturallyEquivalent_of_kept hr hR
      ((((Y.areNaturallyEquivalent_adjoint_keptMap hr hcol _).comp_left a).trans ha).trans hw.symm)
      ((Y.keeps_toModuleAlone hq hr hcol hcc hid hR _).1.carries Y.isOver.2.1 ha')
      (hforget.of_target ((congrArg₂ AreNaturallyEquivalent (Category.assoc _ _ _).symm
        (Category.assoc _ _ _).symm).mp (hUJ.comp_left (snd _ _))))
  exact (((preservesColimitsInEachVariable_qcoh_of_field hm _ hT).whiskerLeft_comp hU).comp
    hJ.preservesSmallColimits).of_areNaturallyEquivalent
      (fun K hK => hasColimitsOfShape_of_isCocomplete
        (FurtherTheory.hasSmallColimits_of_isEquivalence hJ (isCocomplete_qcoh _)) hK)
      ((hact.of_source hw').unique hpr hc)

end SatakeTheory.ColourEmbedding
