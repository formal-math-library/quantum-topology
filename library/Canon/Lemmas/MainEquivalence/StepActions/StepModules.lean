import Canon.Lemmas.MainEquivalence.StepActions.StepShape

/-!
# Modules with steps

Modules with one label beside steps are pairs of the steps and a module alone.  So the steps are
words that act on modules.

See more: Lurie, *Higher algebra*, Section 7.3.2.

## Main results

* `SatakeTheory.MainEquivalence.isTensored_stepPartColours`: modules with steps are pairs.
-/

universe w

open CategoryTheory SSet Simplicial CartesianMonoidalCategory Opposite Limits InfinityCat
  LanglandsStatement LanglandsTheory SegalAction SatakeTheory.LabelledOperator
open InfinityCat.SegalFibration (mapHo)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {E R : SSet.{w}} {q : E ⟶ nerve PlainOperator.{w}} {r : R ⟶ nerve FactorisationOperad.{w}}
  {col : E ⟶ R}

theorem stepPartColours_comp (hcol : col ≫ r = q ≫ nerveMap PlainOperator.colours) :
    stepPartColours hcol ≫ pullback.snd _ _ = pullback.snd _ _ :=
  pullback.lift_snd _ _ _

/-- The colours over steps keep coCartesian edges. -/
theorem isCoCartesianEdge_stepPartColours (hq : IsCoCartesianFibration q)
    (hcol : col ≫ r = q ≫ nerveMap PlainOperator.colours)
    (hcc : ∀ e, IsCoCartesianEdge q e → IsCoCartesianEdge r (col.app _ e)) {e : (stepPart q) _⦋1⦌}
    (he : IsCoCartesianEdge (pullback.snd q (nerveMap StepShape.operators)) e) :
    IsCoCartesianEdge (pullback.snd r (nerveMap (StepShape.operators ⋙ PlainOperator.colours)))
      ((stepPartColours hcol).app _ e) := by
  have h : IsCoCartesianEdge r ((pullback.fst q (nerveMap StepShape.operators) ≫ col).app _ e) :=
    hcc _ (hq.isCoCartesianEdge_app_of_isPullback (.of_hasPullback _ _) he)
  have hγ : stepPartColours hcol ≫ pullback.fst _ _ = pullback.fst _ _ ≫ col :=
    pullback.lift_fst _ _ _
  rw [← hγ] at h
  exact .of_isPullback (.of_hasPullback _ _) h

/-- **Modules are pairs** of their steps and a module alone. -/
theorem isTensored_stepPartColours (hq : IsCoCartesianFibration q) (hr : IsCoCartesianFibration r)
    (hcol : col ≫ r = q ≫ nerveMap PlainOperator.colours)
    (hcc : ∀ e, IsCoCartesianEdge q e → IsCoCartesianEdge r (col.app _ e))
    (hid : ∀ {X : PlainOperator.{w}} {n : ℕ} (f : X ⟶ PlainOperator.moduleObject n),
      (∀ a, HeckeActionOperad.Hom.act f a = none) →
      Function.Bijective (HeckeActionOperad.Hom.label f) →
      ∃ F : (fibre q (nerveEquiv.symm X) : SSet.{w}) ⟶
          fibre q (nerveEquiv.symm (PlainOperator.moduleObject n)),
        IsAssociatedFunctor q (nerve.edgeMk f) F ∧ IsEquivalence (lift (colourMap hcol _) F)) :
    IsTensored (indexFunctor (pullback.snd r (nerveMap (StepShape.operators ⋙
      PlainOperator.colours)))) (mapHo (stepPartColours hcol)) ⟨0⟩ AtFirstPlace := by
  have key {X Y : PlainOperator.{w}} (hY : Y = PlainOperator.moduleObject 1) (f : X ⟶ Y)
      (h : ∀ a, HeckeActionOperad.Hom.act f a = none)
      (h' : Function.Bijective (HeckeActionOperad.Hom.label f)) :
      ∃ F : (fibre q (nerveEquiv.symm X) : SSet.{w}) ⟶ fibre q (nerveEquiv.symm Y),
        IsAssociatedFunctor q (nerve.edgeMk f) F ∧ IsEquivalence (lift (colourMap hcol _) F) := by
    subst hY
    exact hid f h h'
  have sM : IsPullback (pullback.fst q (nerveMap StepShape.operators))
      (stepPartColours hcol ≫ pullback.snd _ _) q (nerveMap StepShape.operators) :=
    (stepPartColours_comp hcol).symm ▸ .of_hasPullback _ _
  have hM := IsCoCartesianFibration.of_isPullback sM hq
  have sC := IsPullback.of_hasPullback r
    (nerveMap (StepShape.operators.{w} ⋙ PlainOperator.colours))
  have hO : StepShape.operators.{w}.obj ⟨0⟩ = PlainOperator.moduleObject 1 :=
    congrArg (fun c => (⟨⟨FinPtd.of 0, c⟩, 1⟩ : PlainOperator.{w})) (funext fun i => i.elim0)
  refine SegalFibration.isTensored (T := AtFirstPlace)
    (o := nerveEquiv.symm (⟨0⟩ : StepShape.{w})) hM (.of_isPullback sC hr)
    (fun e he => ?_) fun d t ht => ?_
  · rw [stepPartColours_comp hcol] at he
    exact isCoCartesianEdge_stepPartColours hq hcol hcc he
  · obtain ⟨F, hF, hcF⟩ := key hO (StepShape.operators.map t) (fun a =>
      Option.not_isSome_iff_eq_none.1 fun h => by
        have h := (isSome_act_stepOperation (0 : Fin 1) t a).1 h
        rw [ht] at h
        exact Fin.not_lt_zero _ h) Function.bijective_id
    obtain ⟨b, hb⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hM (nerve.edgeMk t)
    exact ⟨nerveEquiv.symm _, nerve.edgeMk _, _, b, rfl, rfl, hb,
      isEquivalence_lift_colours_baseChange hq hr hcol sM sC rfl (pullback.lift_fst _ _ _)
        t hF hcF hb⟩

end SatakeTheory.MainEquivalence

end
