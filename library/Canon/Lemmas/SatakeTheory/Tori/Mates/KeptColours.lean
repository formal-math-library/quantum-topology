import Canon.Lemmas.SatakeTheory.Tori.Mates.ActingColour

/-!
# The colours beside a module as words

Modules with new labels and colours with a further one are pairs of the colours beside them and a
module, or colour, alone.  So the colours beside them are words that act on both.

See more: Lurie, *Higher algebra*, Section 7.3.2.

## Main definitions and results

* `SatakeTheory.relabelledColours`: the colours beside a module with new labels.
* `SatakeTheory.moduleColours`, `SatakeTheory.ColourEmbedding.keptMap`: those of a module, and those
  beside a further colour.
* `SatakeTheory.ForgetsColours`: the operations that forget them.
* `SatakeTheory.isTensored_moduleColours`, `SatakeTheory.ColourEmbedding.isTensored_keptMap`: both are
  families of pairs.
-/

universe w

open CategoryTheory Functor SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  Limits InfinityCat LanglandsStatement LanglandsTheory SegalAction
open InfinityCat.SegalFibration (mapHo)

noncomputable section

namespace SatakeTheory

open LabelledOperator

variable {E R : SSet.{w}} {q : E ⟶ nerve PlainOperator.{w}} {r : R ⟶ nerve FactorisationOperad.{w}}
  {col : E ⟶ R}

/-- The colours beside a module with new labels. -/
@[reducible] def relabelledColours (r : R ⟶ nerve FactorisationOperad.{w}) : SSet.{w} :=
  pullback r (nerveMap (relabel ⋙ PlainOperator.colours))

/-- The colours of a module with new labels. -/
def moduleColours (hcol : col ≫ r = q ≫ nerveMap PlainOperator.colours) :
    relabelled q ⟶ relabelledColours r :=
  pullback.lift (pullback.fst _ _ ≫ col) (pullback.snd _ _) (by
    rw [Category.assoc, hcol, pullback.condition_assoc]
    rfl)

/-- The colours beside the new one. -/
def ColourEmbedding.keptMap (Y : ColourEmbedding q r col) : newColours r ⟶ relabelledColours r :=
  pullback.lift Y.kept (pullback.snd _ _) Y.isTransportOf_kept.comp_eq

/-- The operations that forget all colours beside a module with labels. -/
def ForgetsColours (m : ℕ) ⦃X : LabelledOperator.{w}⦄
    (t : X ⟶ labelled ⟨FinPtd.of 0, Fin.elim0⟩ m) : Prop :=
  ∃ P, (⟨X, t⟩ : Σ X, X ⟶ labelled ⟨FinPtd.of 0, Fin.elim0⟩ m) =
    ⟨labelled P m, (labelled P m).toModuleAlone⟩

variable (hq : IsCoCartesianFibration q) (hr : IsCoCartesianFibration r)
  (hcol : col ≫ r = q ≫ nerveMap PlainOperator.colours)
  (hcc : ∀ e, IsCoCartesianEdge q e → IsCoCartesianEdge r (col.app _ e))
  (hid : ∀ {X : PlainOperator.{w}} {n : ℕ} (f : X ⟶ PlainOperator.moduleObject n),
    (∀ a, HeckeActionOperad.Hom.act f a = none) →
    Function.Bijective (HeckeActionOperad.Hom.label f) →
    ∃ F : (fibre q (nerveEquiv.symm X) : SSet.{w}) ⟶
        fibre q (nerveEquiv.symm (PlainOperator.moduleObject n)),
      IsAssociatedFunctor q (nerve.edgeMk f) F ∧ IsEquivalence (lift (colourMap hcol _) F))

theorem moduleColours_comp : moduleColours hcol ≫ pullback.snd _ _ = pullback.snd _ _ :=
  pullback.lift_snd _ _ _

theorem ColourEmbedding.keptMap_comp (Y : ColourEmbedding q r col) :
    Y.keptMap ≫ pullback.snd _ _ = pullback.snd _ _ :=
  pullback.lift_snd _ _ _

include hq hcc in
/-- Colours of modules keep coCartesian edges. -/
theorem isCoCartesianEdge_moduleColours {e : (relabelled q) _⦋1⦌}
    (he : IsCoCartesianEdge (pullback.snd q (nerveMap relabel)) e) :
    IsCoCartesianEdge (pullback.snd r (nerveMap (relabel ⋙ PlainOperator.colours)))
      ((moduleColours hcol).app _ e) := by
  have h : IsCoCartesianEdge r ((pullback.fst q (nerveMap relabel) ≫ col).app _ e) :=
    hcc _ (hq.isCoCartesianEdge_app_of_isPullback (.of_hasPullback _ _) he)
  have hγ : moduleColours hcol ≫ pullback.fst _ _ = pullback.fst _ _ ≫ col :=
    pullback.lift_fst _ _ _
  rw [← hγ] at h
  exact .of_isPullback (.of_hasPullback _ _) h

include hq hr hcc hid in
/-- **Modules are pairs** of their colours and a module alone. -/
theorem isTensored_moduleColours (m : ℕ) :
    IsTensored (indexFunctor (pullback.snd r (nerveMap (relabel ⋙ PlainOperator.colours))))
      (mapHo (moduleColours hcol)) (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m) (ForgetsColours m) := by
  have sM : IsPullback (pullback.fst q (nerveMap relabel)) (moduleColours hcol ≫ pullback.snd _ _)
      q (nerveMap relabel) := (moduleColours_comp hcol).symm ▸ .of_hasPullback _ _
  have hM := IsCoCartesianFibration.of_isPullback sM hq
  have sC := IsPullback.of_hasPullback r (nerveMap (relabel.{w} ⋙ PlainOperator.colours))
  refine SegalFibration.isTensored (T := ForgetsColours m)
    (o := nerveEquiv.symm (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m)) hM (.of_isPullback sC hr)
    (fun e he => ?_) fun d t ht => ?_
  · rw [moduleColours_comp hcol] at he
    exact isCoCartesianEdge_moduleColours hq hcol hcc he
  · obtain ⟨P, hP⟩ := ht
    obtain ⟨F, hF, hcF⟩ :=
      hid (relabel.map (labelled P m).toModuleAlone) (fun _ => rfl) Function.bijective_id
    obtain ⟨b, hb⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hM
      (nerve.edgeMk (labelled P m).toModuleAlone)
    exact ⟨nerveEquiv.symm _, nerve.edgeMk _, _, b, hP, rfl, hb,
      isEquivalence_lift_colours_baseChange hq hr hcol sM sC rfl (pullback.lift_fst _ _ _)
        (labelled P m).toModuleAlone hF hcF hb⟩

namespace ColourEmbedding

variable (Y : ColourEmbedding q r col)

include hr in
/-- The colours beside the new one keep coCartesian edges. -/
theorem isCoCartesianEdge_keptMap {e : (newColours r) _⦋1⦌}
    (he : IsCoCartesianEdge (pullback.snd r (nerveMap LabelledOperator.colours)) e) :
    IsCoCartesianEdge (pullback.snd r (nerveMap (relabel ⋙ PlainOperator.colours)))
      (Y.keptMap.app _ e) := by
  obtain ⟨H, hH, hH₀, hH₁, hHe⟩ := Y.isTransportOf_kept
  have h := isCoCartesianEdge_app_end hr.1 H e
    (by rw [hH₀]; exact hr.isCoCartesianEdge_app_of_isPullback (.of_hasPullback _ _) he) hHe
  have hκ : Y.keptMap ≫ pullback.fst _ _ = Y.kept := pullback.lift_fst _ _ _
  rw [hH₁, ← hκ] at h
  exact .of_isPullback (.of_hasPullback _ _) h

include hr in
/-- **Colours are pairs** of the new one and the others. -/
theorem isTensored_keptMap (hR : ∀ X : LabelledOperator.{w},
      ∃ (T : (fibre r (nerveEquiv.symm (LabelledOperator.colours.obj X)) : SSet.{w}) ⟶
            fibre r (nerveEquiv.symm X.operator.points))
        (T' : (fibre r (nerveEquiv.symm (LabelledOperator.colours.obj X)) : SSet.{w}) ⟶
            fibre r (nerveEquiv.symm (LabelledOperator.colours.obj X.moduleAlone))),
        IsAssociatedFunctor r (nerve.edgeMk (forgetFirst X.operator.points X.card)) T ∧
          IsAssociatedFunctor r (nerve.edgeMk (LabelledOperator.colours.map X.toModuleAlone)) T' ∧
            IsEquivalence (lift T T')) (m : ℕ) :
    IsTensored (indexFunctor (pullback.snd r (nerveMap (relabel ⋙ PlainOperator.colours))))
      (mapHo Y.keptMap) (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m) (ForgetsColours m) := by
  have sM : IsPullback (pullback.fst r (nerveMap LabelledOperator.colours))
      (Y.keptMap ≫ pullback.snd _ _) r (nerveMap LabelledOperator.colours) :=
    Y.keptMap_comp.symm ▸ .of_hasPullback _ _
  have hM := IsCoCartesianFibration.of_isPullback sM hr
  have sC := IsPullback.of_hasPullback r (nerveMap (relabel.{w} ⋙ PlainOperator.colours))
  refine SegalFibration.isTensored (T := ForgetsColours m)
    (o := nerveEquiv.symm (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m)) hM (.of_isPullback sC hr)
    (fun e he => ?_) fun d t ht => ?_
  · rw [Y.keptMap_comp] at he
    exact Y.isCoCartesianEdge_keptMap hr he
  · obtain ⟨P, hP⟩ := ht
    obtain ⟨T₁, T₂, hT₁, hT₂, hT₁₂⟩ := hR (labelled P m)
    obtain ⟨a, ha⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hM
      (nerve.edgeMk (labelled P m).toModuleAlone)
    exact ⟨nerveEquiv.symm _, nerve.edgeMk _, _, a, hP, rfl, ha, isEquivalence_lift_kept
      (θ := Functor.whiskerRight LabelledOperator.act PlainOperator.colours) hr sM sC rfl (by
        have hκ : Y.keptMap ≫ pullback.fst _ _ = Y.kept := pullback.lift_fst _ _ _
        rw [hκ, Y.keptMap_comp]
        exact Y.isTransportOf_kept) (labelled P m).toModuleAlone hT₁ hT₂ hT₁₂ ha⟩

end ColourEmbedding

end SatakeTheory
