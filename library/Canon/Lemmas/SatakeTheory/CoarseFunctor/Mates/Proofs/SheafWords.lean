import Canon.Lemmas.SatakeTheory.CoarseFunctor.Mates.EquivalentSections
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Mates.Proofs.SheafFunctor
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.SheafSections

/-!
# Words of sheaves at a label of a module

Sheaves on a prestack act on a module at one of its labels.  Their words have natural and
associative products, those of the tensor products.  The word of a sheaf is that of its pullback to
the prestack spread over the curve.

## Main results

* `SatakeTheory.CoarseFunctor.IsSheafAtLabel.exists_iso`: objects over one label and their sheaves.
* `SatakeTheory.CoarseFunctor.exists_sheafWords`: the words of sheaves.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  DerivedGeometry.Prestack InfinityCat LanglandsStatement SSet LanglandsSpectral SegalAction
open CategoryTheory.IsHomLift (comp_eqToHom_lift_iff)
open LanglandsTheory.RanTuples (Labels wholeObj)
open LanglandsTheory.UnitAssociative (steps)
open InfinityCat.SegalFibration (mapHo)

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} {W : Prestack k}

/-- **An object over one label given by a sheaf** is that of the pullback of the sheaf to the
prestack spread over the curve. -/
theorem IsSheafAtLabel.exists_iso {E : (QCoh W : SSet.{u + 1}) _⦋0⦌}
    {O : (representationFamily X W) _⦋0⦌} (hO : IsSheafAtLabel X E O)
    {D : (QCoh (spreadPrestack X W (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌}
    (hD : sheafClass D = pullbackClass (Tori.entryValue X W ⟨0⟩) (sheafClass E)) :
    ∃ O' : (fibre (representationFamily.proj X W) (nerveEquiv.symm (wholeObj.{u} 0)) :
      SSet.{u + 1}) _⦋0⦌, O'.1 = O ∧
        Nonempty (hoObj O' ≅ hoObj ((fromSpreadSheaves X W 0).app _ D)) := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have hp := isCoCartesianFibration_moduleFamilyProj k
  obtain ⟨σ, s, hs⟩ := O
  obtain ⟨h, e⟩ := hO
  obtain rfl : σ = wholeVertex 0 := h
  obtain ⟨t, ht, h⟩ := exists_sectionSimplex_eq ((fromSpreadSheaves X W 0).app _ D)
  refine ⟨sectionSimplex (σ₀ := wholeVertex 0) hs, rfl, ?_⟩
  have ht' : t = wholeIdentity X W 0 ≫ colourPoints.toDgPoints X W 0 ≫ sectionMap _ D :=
    Eq.trans (congrArg Subtype.val (eq_of_heq (Sigma.mk.inj (congrArg Subtype.val h)).2))
      (fromSpreadSheaves_section D)
  rw [← h]
  refine nonempty_iso_sectionSimplex (σ₀ := wholeVertex 0) hs ht
    (CatTransfer.areNaturallyEquivalentOver_trans hp ((congrArg
      (AreNaturallyEquivalentOver (moduleFamilyProj k) · _) (Category.id_comp s)).mp e) ?_)
  rw [ht', sectionMap_pullback, markedEvaluation_eq, Category.assoc, Category.assoc]
  refine CatTransfer.areNaturallyEquivalentOver_comp_left _
    (CatTransfer.areNaturallyEquivalentOver_comp_left _ ?_)
  rw [← sectionMap_pullback, ← sectionMap_pullback]
  refine areNaturallyEquivalentOver_sectionMap ?_
  rw [hD, ← spreadValues_powerEval, ← pullbackClass_pullbackClass, pullbackClass_sheafClass,
    pullbackClass_sheafClass]

open LabelledOperator

/-- **Sheaves act at a label of a module** by words whose products are those of the tensor products:
the word of a sheaf is that of its pullback along the value at the label. -/
theorem exists_sheafWords {m : ℕ} (j : Fin (m + 1)) :
    ∃ M : MonoidalWords (indexFunctor (pullback.snd (representationFamily.proj X W)
        (nerveMap (relabel ⋙ PlainOperator.colours)))) (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m)
          (ForgetsColours m) (sheafColours W),
      ∀ {P : (QCoh (spreadPrestack X W (Labels.{u} 0)) : SSet.{u + 1}) ⟶
          fibre (pullback.snd (representationFamily.proj X W)
            (nerveMap (relabel ⋙ PlainOperator.colours)))
              (nerveEquiv.symm (labelled (steps.{u + 1} 1) m))}
        (_ : P ≫ (fibre _ _).ι ≫ pullback.fst _ _ = fromSpreadSheaves X W 0 ≫ (fibre _ _).ι)
        (ht : ForgetsColours m (toModuleAlone (labelled (steps.{u + 1} 1) m))) {V : sheafColours W}
        {D : (QCoh (spreadPrestack X W (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌}
        (_ : sheafClass D = pullbackClass (Tori.entryValue X W ⟨0⟩) (toSkeleton V)),
          Nonempty (M.word.obj V ≅ ((mapHo P ⋙ fibreToFiber _ _) ⋙
            fibreWord (actUpTo j (Fin.last 1)) ht).obj (hoObj D)) := by
  have hR := isCoCartesianFibration_representationFamily X W
  have := hR.1
  have := quasicategory_of_innerFibration (representationFamily.proj X W)
  let p := pullback.snd (representationFamily.proj X W) (nerveMap (relabel ⋙ PlainOperator.colours))
  have hp : IsCoCartesianFibration p := .of_isPullback (.of_hasPullback _ _) hR
  have := hp.1
  have := quasicategory_of_innerFibration p
  have hpb := isPullbackFunctor_homotopy (representationFamily.proj X W)
    (relabel ⋙ PlainOperator.colours)
  obtain ⟨F, hF⟩ := exists_sheafFunctor X W
  obtain ⟨M, hM⟩ := exists_monoidalWords j F (hasTuples_representationFamily X W).hasStepTuples hpb
  refine ⟨M, fun {P} hP ht {V D} hD => ?_⟩
  obtain ⟨x, hx⟩ := hM V
  obtain ⟨E, hE⟩ := exists_sheafClass_eq (toSkeleton V : SheafClasses W)
  obtain ⟨O, hO, hO'⟩ := hF V E hE
  obtain ⟨O', rfl, ⟨i⟩⟩ := hO'.exists_iso (D := D) (hE ▸ hD)
  have hD' : (pullback.fst (representationFamily.proj X W) (nerveMap
      (relabel ⋙ PlainOperator.colours))).app _ (P.app (op ⦋0⦌) D).1 =
        ((fromSpreadSheaves X W 0).app (op ⦋0⦌) D).1 :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hP (op ⦋0⦌)) D
  let y : ObjectOver (mapHo (pullback.fst (representationFamily.proj X W)
      (nerveMap (relabel ⋙ PlainOperator.colours)))) (indexFunctor p)
        (labelled (steps.{u + 1} 1) m) (hoObj ((fromSpreadSheaves X W 0).app (op ⦋0⦌) D).1) :=
    ⟨(fibreToFiber p (nerveEquiv.symm (labelled (steps.{u + 1} 1) m))).obj
      (hoObj (P.app (op ⦋0⦌) D)), congrArg hoObj hD'⟩
  let i' := (fibreToFiber (representationFamily.proj X W)
    (nerveEquiv.symm (wholeObj.{u} 0))).mapIso i
  obtain ⟨e⟩ := x.nonempty_iso hpb y (eqToIso hO ≪≫ Functor.Fiber.fiberInclusion.mapIso i')
    ((comp_eqToHom_lift_iff _ _ _ hO).2 i'.hom.2)
  have key : ∀ {t : labelled (steps.{u + 1} 1) m ⟶ labelled ⟨FinPtd.of 0, Fin.elim0⟩ m}
      (h : ForgetsColours m t), t = toModuleAlone (labelled (steps.{u + 1} 1) m) →
        Nonempty ((fibreWord (actUpTo j (Fin.last 1)) h).obj x.obj ≅
          (fibreWord (actUpTo j (Fin.last 1)) ht).obj y.obj) := by
    rintro _ h rfl
    exact ⟨(fibreWord (actUpTo j (Fin.last 1)) h).mapIso e⟩
  rw [hx]
  exact key _ (actUpTo_zero j)

end SatakeTheory.CoarseFunctor
