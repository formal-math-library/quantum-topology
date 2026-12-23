import Canon.Lemmas.SatakeTheory.CoarseFunctor.Existence.Proofs.ForgetMarks
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Existence.Proofs.SheafSections
import Canon.Lemmas.SatakeTheory.Tori.Orbit.SplitSections

/-!
# Sections of colours as sheaves over the Ran space

Sections of colours over the module without labels have values at all non-empty finite sets of
labels.  If these are joined by coCartesian edges along surjections, they are the sections of a
sheaf over the Ran space.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.2.

## Main results

* `SatakeTheory.ranSections_overFiber`: the sections of a sheaf over the Ran space.
* `SatakeTheory.exists_ranSheaves`, `SatakeTheory.exists_ranSheaves_of_colours`: all families of
  sections with coCartesian values.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat CartesianMonoidalCategory LanglandsStatement SSet LanglandsSpectral
open FurtherNotions (LabelSet)

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)

/-- The sections of colours over the module without labels, with the new colour last. -/
abbrev lastSections : SSet.{u + 1} :=
  fibre (SectionFamily.proj (nerveMap LabelledOperator.proj)
    (pullback.fst (nerveMap LabelledOperator.coloursLast.{u + 1}) (representationFamily.proj X W)))
      (nerveEquiv.symm (PlainOperator.moduleObject 0))

/-- The values of coCartesian sections over the sets of labels. -/
def labelSections :
    nerve (LabelledOperator.proj.{u + 1}.Fiber (PlainOperator.moduleObject 0)) ⊗
      MarkedPair.sectionsOver (representationFamily.proj X W) (nerveMap LabelSet.toColour.{u}) ⟶
        pullback (nerveMap LabelledOperator.coloursLast.{u + 1}) (representationFamily.proj X W) :=
  pullback.lift (fst _ _ ≫ nerveMap Functor.Fiber.fiberInclusion)
    (nerveMap fiberLabels ▷ _ ≫ MarkedPair.familyOver _ _) (by
      rw [Category.assoc, Category.assoc, MarkedPair.sectionFamily_comp, MarkedPair.baseAt_fst,
        whiskerRight_fst_assoc]
      exact congrArg (fst _ _ ≫ nerveMap ·) fiberLabels_toColour.symm)

omit [CharZero k] in
/-- They lie over their arguments. -/
theorem labelSections_fst : labelSections X W ≫ pullback.fst _ _ =
    fst _ _ ≫ nerveMap Functor.Fiber.fiberInclusion :=
  pullback.lift_fst _ _ _

omit [CharZero k] in
/-- The colours of these values. -/
private theorem labelSections_snd : labelSections X W ≫ pullback.snd _ _ =
    nerveMap fiberLabels ▷ _ ≫ MarkedPair.familyOver _ _ :=
  pullback.lift_snd _ _ _

private theorem nerveMap_fiberLabels : nerveMap fiberLabels ≫ nerveMap labelFiber.{u} = 𝟙 _ :=
  congrArg nerveMap fiberLabels_labelFiber

/-- **The sections of a sheaf over the Ran space** are the sections of colours of its pullback. -/
theorem ranSections_overFiber :
    FurtherNotions.ranSections X W ≫ SectionFamily.overFiber (labelSections X W)
        (labelSections_fst X W) =
      Prestack.underlyingPullback (markedSpread.toSpread X W (ULift.{u} (Fin 0))) ≫
        markedColours X W 0 := by
  let u := Prestack.underlyingPullback (markedSpread.toSpread X W (ULift.{u} (Fin 0)))
  have h₁ : (_ ◁ u ≫ (β_ _ _).hom ≫ labelledColours X W 0) ≫ pullback.fst _ _ =
      fst _ _ ≫ nerveMap Functor.Fiber.fiberInclusion := by
    rw [Category.assoc, Category.assoc, labelledColours_fst, braiding_hom_snd_assoc,
      whiskerLeft_fst_assoc]
  have e : _ ◁ FurtherNotions.ranSections X W ≫ labelSections X W =
      _ ◁ u ≫ (β_ _ _).hom ≫ labelledColours X W 0 := by
    refine pullback.hom_ext ?_ ?_
    · rw [h₁, Category.assoc, labelSections_fst, whiskerLeft_fst_assoc]
    · have h₂ : labelledColours X W 0 ≫ pullback.snd _ _ = _ := pullback.lift_snd _ _ _
      rw [Category.assoc, labelSections_snd, Category.assoc, Category.assoc, h₂,
        whisker_exchange_assoc, FurtherNotions.ranSections_family, ← colourReading_labelFiber,
        BraidedCategory.braiding_naturality_left_assoc, whisker_exchange_assoc,
        ← MonoidalCategory.whiskerLeft_comp_assoc, nerveMap_fiberLabels,
        MonoidalCategory.whiskerLeft_id, Category.id_comp,
        BraidedCategory.braiding_naturality_right_assoc]
  exact (SectionFamily.comp_overFiber _ _ _ e h₁).trans
    (SectionFamily.comp_overFiber _ _ u rfl h₁).symm

variable {X W} {N : SSet.{u + 1}} {f : N ⟶ lastSections X W}
  (hf : ∀ (x : N _⦋0⦌) (a : (nerve (NewLabels.{u + 1} 0)) _⦋1⦌),
    IsCoCartesianEdge (representationFamily.proj X W)
      ((pullback.snd (nerveMap LabelledOperator.coloursLast.{u + 1})
        (representationFamily.proj X W)).app _ ((SectionFamily.fibreEval _ _ _).app _
          ((lastSections X W).σ 0 (f.app _ x),
            (NewLabels.toFibre (PlainOperator.moduleObject 0)).app _ a))))

include hf

omit [CharZero k] in
/-- Sections with coCartesian values are coCartesian sections over the sets of labels. -/
private theorem exists_comp_overFiber_eq :
    ∃ s, s ≫ SectionFamily.overFiber (labelSections X W) (labelSections_fst X W) = f := by
  let f₀ := f ≫ (fibre _ _).ι
  have hf₀ : f₀ ≫ SectionFamily.proj _ _ =
      SSet.const (nerveEquiv.symm (PlainOperator.moduleObject 0)) :=
    (Category.assoc _ _ _).trans
      ((congrArg (f ≫ ·) (fibre_ι_comp _ _)).trans (SSet.comp_const _ _))
  let v := SectionFamily.fiberValues f₀ hf₀
  have hv : v ≫ pullback.fst _ _ = fst _ _ ≫ nerveMap Functor.Fiber.fiberInclusion :=
    SectionFamily.fiberValues_comp f₀ hf₀
  obtain ⟨h, hh⟩ := MarkedPair.exists_hom_sectionsAt (q := representationFamily.proj X W)
    (g := fst (nerve LabelSet.{u}) (Δ[0] : SSet.{u + 1}) ≫ nerveMap LabelSet.toColour)
    (t := stdSimplex.obj₀Equiv.symm 0) (nerveMap labelFiber ▷ N ≫ v ≫ pullback.snd _ _)
    (by
      rw [Category.assoc, Category.assoc, ← pullback.condition, reassoc_of% hv,
        whiskerRight_fst_assoc, MarkedPair.baseAt_fst]
      exact congrArg (fst _ _ ≫ nerveMap ·) labelFiber_coloursLast)
    fun a y => by
      have e : f.app _ (N.σ 0 y) = (lastSections X W).σ 0 (f.app _ y) :=
        σ_naturality_apply f 0 y
      let a' := (NewLabels.toFibre (PlainOperator.moduleObject 0)).app _
        ((nerveMap newLabels).app _ a)
      exact (congrArg (fun b => IsCoCartesianEdge (representationFamily.proj X W)
        ((pullback.snd (nerveMap LabelledOperator.coloursLast.{u + 1})
          (representationFamily.proj X W)).app (op ⦋1⦌) b)) (SectionFamily.eval_congr (y := a'.1)
            (congrArg Subtype.val e) rfl (SectionFamily.app_fibre_eq _ a')
              (SectionFamily.app_fibre_eq _ a'))).mpr (hf y ((nerveMap newLabels).app _ a))
  have e : h ≫ SectionFamily.ofFiber (labelSections X W) (labelSections_fst X W) = f₀ := by
    refine SectionFamily.eq_of_fiberValues_eq (o := PlainOperator.moduleObject 0) ?_ hf₀ ?_
    · exact rfl
    rw [SectionFamily.fiberValues_comp_ofFiber]
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, labelSections_fst, whiskerLeft_fst_assoc]
      exact hv.symm
    · rw [Category.assoc, labelSections_snd, whisker_exchange_assoc, hh,
        ← comp_whiskerRight_assoc, nerveMap_fiberLabels, id_whiskerRight, Category.id_comp]
  exact ⟨h, (cancel_mono (fibre _ _).ι).1 ((Category.assoc _ _ _).trans
    ((congrArg (h ≫ ·) (Subcomplex.lift_ι _ _)).trans e))⟩

/-- **Sections of colours with coCartesian values** are those of sheaves over the Ran space. -/
theorem exists_ranSheaves : ∃ μ : N ⟶ Prestack.QCoh (ranSpread X W), AreNaturallyEquivalent
    (μ ≫ Prestack.underlyingPullback (markedSpread.toSpread X W (ULift.{u} (Fin 0))) ≫
      markedColours X W 0) f := by
  obtain ⟨s, rfl⟩ := exists_comp_overFiber_eq hf
  obtain ⟨_, _, G, -, h⟩ := FurtherNotions.isEquivalence_ranSections X W
  refine ⟨s ≫ G, ?_⟩
  rw [← ranSections_overFiber]
  have h₁ := (h.comp_left s).comp_right
    (SectionFamily.overFiber (labelSections X W) (labelSections_fst X W))
  rw [Category.comp_id] at h₁
  simpa only [Category.assoc] using h₁

omit hf in
/-- The same for sections with the new colour first. -/
theorem exists_ranSheaves_of_colours
    {t : newColours (representationFamily.proj X W) ⟶ representationFamily X W}
    (ht : t ≫ representationFamily.proj X W =
      pullback.snd _ _ ≫ nerveMap LabelledOperator.coloursLast)
    (ht' : IsTransportOf (representationFamily.proj X W) LabelledOperator.coloursIso.hom
      (pullback.snd _ _) (pullback.fst _ _) t)
    {V : N ⟶ colourSectionsOver (representationFamily.proj X W) (PlainOperator.moduleObject 0)}
    (hV : ∀ (x : N _⦋0⦌) (a : (nerve (NewLabels.{u + 1} 0)) _⦋1⦌),
      IsCoCartesianEdge (representationFamily.proj X W)
        ((colourSectionValues (representationFamily.proj X W) (PlainOperator.moduleObject 0)).app _
          (a, (colourSectionsOver _ (PlainOperator.moduleObject 0)).σ 0 (V.app _ x)))) :
    ∃ μ : N ⟶ Prestack.QCoh (ranSpread X W), AreNaturallyEquivalent
      (μ ≫ Prestack.underlyingPullback (markedSpread.toSpread X W (ULift.{u} (Fin 0))) ≫
        markedColours X W 0) (V ≫ fibreMap (SectionFamily.map (toLast ht) (pullback.lift_fst _ _ _))
          (SectionFamily.map_proj _ _) _) := by
  refine exists_ranSheaves fun x a => ?_
  let y := (NewLabels.toFibre (PlainOperator.moduleObject 0)).app _ a
  let z := (SectionFamily.fibreEval _ _ _).app _ ((colourSectionsOver
    (representationFamily.proj X W) (PlainOperator.moduleObject 0)).σ 0 (V.app _ x), y)
  have hz : IsCoCartesianEdge (representationFamily.proj X W) (t.app _ z) := by
    obtain ⟨P, -, h₀, rfl, hP⟩ := ht'
    refine isCoCartesianEdge_app_end (isCoCartesianFibration_representationFamily X W).1 P z ?_ hP
    rw [h₀]
    exact hV x a
  refine (congrArg (IsCoCartesianEdge (representationFamily.proj X W)) ?_).mpr hz
  let F := fibreMap (SectionFamily.map (t := nerveMap LabelledOperator.proj) (toLast ht)
    (pullback.lift_fst _ _ _)) (SectionFamily.map_proj _ _)
      (nerveEquiv.symm (PlainOperator.moduleObject.{u + 1} 0))
  refine (congrArg (fun x => (pullback.snd (nerveMap LabelledOperator.coloursLast.{u + 1})
    (representationFamily.proj X W)).app (op ⦋1⦌) ((SectionFamily.fibreEval _ _ _).app _ (x, y)))
      (σ_naturality_apply F 0 (V.app _ x)).symm).trans ?_
  refine (congrArg ((pullback.snd (nerveMap LabelledOperator.coloursLast.{u + 1})
    (representationFamily.proj X W)).app (op ⦋1⦌)) (SectionFamily.fibreEval_map _ y _)).trans ?_
  have h : toLast ht ≫ pullback.snd _ _ = t := pullback.lift_snd _ _ _
  exact congrArg (fun f : newColours _ ⟶ _ => f.app (op ⦋1⦌) z) h

end SatakeTheory

end
