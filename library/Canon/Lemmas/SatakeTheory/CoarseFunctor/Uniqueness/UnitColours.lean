import Canon.Lemmas.SatakeTheory.CoarseFunctor.Uniqueness.FamiliesOfPairs
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Uniqueness.FreeLabels
import Canon.Lemmas.SatakeTheory.Tori.Orbit.ModuleOrbits
import Canon.Lemmas.SatakeTheory.Tori.Orbit.SplitFibres
import Canon.Lemmas.SatakeTheory.Tori.Scalars.ColourTransport

/-!
# Colours times a unit

A section of colours over the module without labels gives for each set of new labels a unit, one
colour.  Let the colours of an operator, with one more for the new labels, stand beside this unit,
and let the further colour act on it.  So the further colour is multiplied with the unit, and the
others are kept.  This is an equivalence if it is for a further colour alone.

## Main results

* `SatakeTheory.CoarseFunctor.exists_timesUnit`: colours times a unit.
* `SatakeTheory.CoarseFunctor.timesUnit_kept`: the other colours are kept.
* `SatakeTheory.CoarseFunctor.isEquivalence_of_moduleAlone`: equivalences for one colour.
-/

universe w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat LanglandsStatement LanglandsTheory

noncomputable section

namespace SatakeTheory.CoarseFunctor

/-- A functor that corresponds to an equivalence of one factor of a product is an equivalence. -/
theorem isEquivalence_of_factor {A B C : SSet.{w}} [Quasicategory C] {t : A ⟶ A} {κ : A ⟶ C}
    {F : A ⟶ B} {s : B ⟶ B} (h : IsEquivalence (CartesianMonoidalCategory.lift κ F))
    (hκ : AreNaturallyEquivalent (t ≫ κ) κ) (hF : AreNaturallyEquivalent (F ≫ s) (t ≫ F))
    (hs : IsEquivalence s) : IsEquivalence t := by
  have hs' := (hs.whiskerRight C).iso_comp_iso (β_ C B) (β_ B C)
  have e : (β_ C B).hom ≫ s ▷ C ≫ (β_ B C).hom = C ◁ s :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
  rw [e] at hs'
  have : Quasicategory (C ⊗ B : SSet.{w}) := h.2.1
  have h' := h.comp hs'
  rw [lift_whiskerLeft] at h'
  refine IsEquivalence.of_comp_right h (h'.of_areNaturallyEquivalent ?_)
  rw [comp_lift]
  exact (hκ.symm.lift_left _).trans (hF.lift _)

variable {R : SSet.{w}} {r : R ⟶ nerve FactorisationOperad.{w}} {κ : newColours r ⟶ R}

/-- The kept colours keep coCartesian edges. -/
theorem isCoCartesianEdge_kept (hr : IsCoCartesianFibration r)
    (hκ : IsTransportOf r (Functor.whiskerRight LabelledOperator.act PlainOperator.colours)
      (pullback.snd _ _) (pullback.fst _ _) κ) {e : (newColours r) _⦋1⦌}
    (he : IsCoCartesianEdge (pullback.snd r (nerveMap LabelledOperator.colours)) e) :
    IsCoCartesianEdge r (κ.app _ e) := by
  obtain ⟨H, -, hH₀, rfl, hH⟩ := hκ
  refine isCoCartesianEdge_app_end hr.1 H e ?_ hH
  rw [hH₀]
  exact hr.isCoCartesianEdge_app_of_isPullback (IsPullback.of_hasPullback _ _) he

/-- The colours with one more for new labels are the kept colours and this one. -/
theorem exists_isEquivalence_lift_kept (hr : IsCoCartesianFibration r)
    (hκ : IsTransportOf r (Functor.whiskerRight LabelledOperator.act PlainOperator.colours)
      (pullback.snd _ _) (pullback.fst _ _) κ) {X : LabelledOperator.{w}}
    (hR : ∃ (T : (fibre r (nerveEquiv.symm (LabelledOperator.colours.obj X)) : SSet.{w}) ⟶
            fibre r (nerveEquiv.symm X.operator.points))
        (T' : (fibre r (nerveEquiv.symm (LabelledOperator.colours.obj X)) : SSet.{w}) ⟶
            fibre r (nerveEquiv.symm (LabelledOperator.colours.obj X.moduleAlone))),
        IsAssociatedFunctor r (nerve.edgeMk (forgetFirst X.operator.points X.card)) T ∧
          IsAssociatedFunctor r (nerve.edgeMk (LabelledOperator.colours.map X.toModuleAlone)) T' ∧
            IsEquivalence (CartesianMonoidalCategory.lift T T')) :
    ∃ F : (fibre (pullback.snd r (nerveMap LabelledOperator.colours)) (nerveEquiv.symm X) :
        SSet.{w}) ⟶ fibre (pullback.snd r (nerveMap LabelledOperator.colours))
          (nerveEquiv.symm X.moduleAlone),
      IsAssociatedFunctor (pullback.snd r (nerveMap LabelledOperator.colours))
          (nerve.edgeMk X.toModuleAlone) F ∧
        IsEquivalence (CartesianMonoidalCategory.lift (colourMap hκ.comp_eq _) F) := by
  have := hr.1
  have := fun P => quasicategory_fibre r (nerveEquiv.symm P)
  have sR := IsPullback.of_hasPullback r (nerveMap LabelledOperator.colours.{w})
  obtain ⟨T, T', hT, hT', h⟩ := hR
  obtain ⟨F, hF⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration (hr.of_isPullback sR)
    (nerve.edgeMk X.toModuleAlone)
  obtain ⟨e, he⟩ := exists_fibre_iso_of_isPullback sR (s := nerveEquiv.symm X)
    (v := nerveEquiv.symm (LabelledOperator.colours.obj X)) (ComposableArrows.ext₀ rfl)
  obtain ⟨e', he'⟩ := exists_fibre_iso_of_isPullback sR (s := nerveEquiv.symm X.moduleAlone)
    (v := nerveEquiv.symm (LabelledOperator.colours.obj X.moduleAlone)) (ComposableArrows.ext₀ rfl)
  obtain ⟨c, hc⟩ := exists_fibre_iso_of_isPullback
    (IsPullback.of_horiz_isIso (fst := 𝟙 R) (snd := r) (f := r) (g := 𝟙 _) ⟨by simp⟩)
    (s := (nerveMap (LabelledOperator.relabel ⋙ PlainOperator.colours)).app _ (nerveEquiv.symm X))
    (v := nerveEquiv.symm X.operator.points) (ComposableArrows.ext₀ rfl)
  refine ⟨F, hF, isEquivalence_lift_of_iso e c e' ?_
    (areNaturallyEquivalent_baseChange hr sR X.toModuleAlone hT' hF he he') h⟩
  exact hκ.areNaturallyEquivalent_fibre hr X hT he ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (hc.trans (Category.comp_id _))).trans (colourMap_ι hκ.comp_eq _)))

variable (hr : IsCoCartesianFibration r)
  (hκ : IsTransportOf r (Functor.whiskerRight LabelledOperator.act PlainOperator.colours)
    (pullback.snd _ _) (pullback.fst _ _) κ)
  (hR : ∀ X : LabelledOperator.{w},
    ∃ (T : (fibre r (nerveEquiv.symm (LabelledOperator.colours.obj X)) : SSet.{w}) ⟶
          fibre r (nerveEquiv.symm X.operator.points))
      (T' : (fibre r (nerveEquiv.symm (LabelledOperator.colours.obj X)) : SSet.{w}) ⟶
          fibre r (nerveEquiv.symm (LabelledOperator.colours.obj X.moduleAlone))),
      IsAssociatedFunctor r (nerve.edgeMk (forgetFirst X.operator.points X.card)) T ∧
        IsAssociatedFunctor r (nerve.edgeMk (LabelledOperator.colours.map X.toModuleAlone)) T' ∧
          IsEquivalence (CartesianMonoidalCategory.lift T T'))
  {one : nerve (LabelledOperator.proj.{w}.Fiber (PlainOperator.moduleObject 0)) ⟶ newColours r}
  (hone : one ≫ pullback.snd _ _ = nerveMap Functor.Fiber.fiberInclusion)
  (honec : ∀ e, IsCoCartesianEdge (pullback.snd _ _) (one.app _ e))

include hr hκ hR hone honec

/-- **Colours beside a unit** for the new labels. -/
theorem exists_besideUnit : ∃ b : newColours r ⟶ newColours r,
    IsTransportOf (pullback.snd r (nerveMap LabelledOperator.colours)) LabelledOperator.forgetFree
      (pullback.snd _ _) b (pullback.snd _ _ ≫ nerveMap LabelledOperator.onlyLabels ≫ one) ∧
    AreNaturallyEquivalentOver r (b ≫ κ) (pullback.fst _ _) ∧
    ∀ e, IsCoCartesianEdge (pullback.snd r (nerveMap LabelledOperator.colours)) e →
      IsCoCartesianEdge (pullback.snd r (nerveMap LabelledOperator.colours)) (b.app _ e) := by
  have sR := IsPullback.of_hasPullback r (nerveMap LabelledOperator.colours.{w})
  obtain ⟨b, hb, hbκ, hbc⟩ := exists_isTransportOf_of_colours (δ := LabelledOperator.forgetFree)
    (q := pullback.snd r (nerveMap LabelledOperator.colours)) (t := pullback.snd r _)
    (c := pullback.fst r (nerveMap LabelledOperator.colours))
    (m := pullback.snd _ _ ≫ nerveMap LabelledOperator.onlyLabels ≫ one)
    hκ.comp_eq (hr.of_isPullback sR) hr (fun _ => isCoCartesianEdge_kept hr hκ)
    (fun X => exists_isEquivalence_lift_kept hr hκ (hR (LabelledOperator.freeLabels.obj X)))
    pullback.condition (by rw [Category.assoc, Category.assoc, hone]; rfl)
  exact ⟨b, hb, hbκ, fun e he => hbc e (hr.isCoCartesianEdge_app_of_isPullback sR he) (honec _)⟩

/-- **Colours times a unit**: the colours `b` stand beside a unit with the new labels, which is then
acted on by the further colour. -/
theorem exists_timesUnit : ∃ b e T : newColours r ⟶ newColours r,
    IsTransportOf (pullback.snd r (nerveMap LabelledOperator.colours)) LabelledOperator.forgetFree
      (pullback.snd _ _) b (pullback.snd _ _ ≫ nerveMap LabelledOperator.onlyLabels ≫ one) ∧
    AreNaturallyEquivalentOver r (b ≫ κ) (pullback.fst _ _) ∧
    IsTransportOf (pullback.snd r (nerveMap LabelledOperator.colours)) LabelledOperator.actFree
      (pullback.snd _ _) b e ∧
    IsTransportOf (pullback.snd r (nerveMap LabelledOperator.colours)) LabelledOperator.toAtLabels
      (pullback.snd _ _) T e ∧
    T ≫ pullback.snd _ _ = pullback.snd _ _ ∧
    ∀ e, IsCoCartesianEdge (pullback.snd r (nerveMap LabelledOperator.colours)) e →
      IsCoCartesianEdge (pullback.snd r (nerveMap LabelledOperator.colours)) (T.app _ e) := by
  have sR := IsPullback.of_hasPullback r (nerveMap LabelledOperator.colours.{w})
  have := hr.1
  have hr' := hr.of_isPullback sR
  obtain ⟨b, hb, hbκ, hbc⟩ := exists_besideUnit hr hκ hR hone honec
  obtain ⟨e, he⟩ := exists_isTransportOf hr' LabelledOperator.actFree b (pullback.snd _ _) (by
    obtain ⟨H, hH, h₀, -⟩ := hb
    rw [← h₀, Category.assoc, hH, ι₀_comp_assoc, ι₀_nerveHomotopy])
  have hw : (e ≫ pullback.fst r _) ≫ r = pullback.snd _ _ ≫ nerveMap LabelledOperator.colours := by
    rw [Category.assoc, pullback.condition, reassoc_of% he.comp_eq]
    exact congrArg (fun F => pullback.snd r (nerveMap LabelledOperator.colours.{w}) ≫ nerveMap F)
      LabelledOperator.atLabels_comp_colours
  refine ⟨b, e, sR.lift (e ≫ pullback.fst _ _) (pullback.snd _ _) hw, hb, hbκ, he, ?_,
    sR.lift_snd _ _ _, fun x hx => .of_isPullback sR ?_⟩
  · refine .of_isPullback sR ?_ ((sR.lift_snd _ _ _).trans (Category.comp_id _).symm) he.comp_eq
    obtain ⟨H, hH, h₀, h₁, hc⟩ := IsTransportOf.of_equivalent hr hw
      (CatTransfer.areNaturallyEquivalentOver_rfl _)
    refine ⟨H, hH.trans (congrArg (_ ▷ _ ≫ ·) ?_), h₀.trans (sR.lift_fst _ _ _).symm, h₁, hc⟩
    exact (nerveHomotopy_congr rfl LabelledOperator.atLabels_comp_colours fun X =>
      heq_of_eq (LabelledOperator.colours_map_toLabelled_eq_id X)).symm
  · rw [← NatTrans.comp_app_apply, sR.lift_fst]
    refine hr.isCoCartesianEdge_app_of_isPullback sR (e := e.app _ x) ?_
    obtain ⟨H, -, h₀, rfl, hH⟩ := he
    exact isCoCartesianEdge_app_end hr'.1 H x (by rw [h₀]; exact hbc x hx) hH

omit hr hR hone honec in
/-- Colours times a unit have the same kept colours. -/
theorem timesUnit_kept (hr : IsCoCartesianFibration r) {b e T : newColours r ⟶ newColours r}
    (hbκ : AreNaturallyEquivalentOver r (b ≫ κ) (pullback.fst _ _))
    (he : IsTransportOf (pullback.snd r (nerveMap LabelledOperator.colours))
      LabelledOperator.actFree (pullback.snd _ _) b e)
    (hT : IsTransportOf (pullback.snd r (nerveMap LabelledOperator.colours))
      LabelledOperator.toAtLabels (pullback.snd _ _) T e) :
    AreNaturallyEquivalentOver r (T ≫ κ) κ := by
  have sR := IsPullback.of_hasPullback r (nerveMap LabelledOperator.colours.{w})
  have h₁ : IsTransportOf r (Functor.whiskerRight LabelledOperator.act PlainOperator.colours)
      (pullback.snd _ _) (b ≫ κ) (e ≫ κ) := he.comp_right hκ.comp_eq fun _ =>
      isCoCartesianEdge_kept hr hκ
  have h₂ : IsTransportOf r (𝟙 (LabelledOperator.relabel ⋙ PlainOperator.colours))
      (pullback.snd r (nerveMap LabelledOperator.colours)) (T ≫ κ) (e ≫ κ) :=
    hT.comp_right hκ.comp_eq fun _ => isCoCartesianEdge_kept hr hκ
  have := hr.1
  exact CatTransfer.areNaturallyEquivalentOver_trans hr (h₂.equivalent_of_id hr)
    (h₁.equivalent hr hκ hbκ)

omit hone honec in
/-- **A map that keeps the kept colours is an equivalence** if it is for one colour. -/
theorem isEquivalence_of_moduleAlone {T : newColours r ⟶ newColours r}
    (hT : T ≫ pullback.snd _ _ = pullback.snd _ _)
    (hTc : ∀ e, IsCoCartesianEdge (pullback.snd r (nerveMap LabelledOperator.colours)) e →
      IsCoCartesianEdge (pullback.snd r (nerveMap LabelledOperator.colours)) (T.app _ e))
    (hTκ : AreNaturallyEquivalentOver r (T ≫ κ) κ)
    (h : ∀ X : LabelledOperator.{w},
      IsEquivalence (fibreMap T hT (nerveEquiv.symm X.moduleAlone))) : IsEquivalence T := by
  have := hr.1
  have sR := IsPullback.of_hasPullback r (nerveMap LabelledOperator.colours.{w})
  have hr' := hr.of_isPullback sR
  have := hr'.1
  have hs : ∀ s, IsEquivalence (fibreMap T hT s) := fun s => by
    obtain ⟨X, rfl⟩ := nerveEquiv.symm.surjective s
    have := quasicategory_fibre r ((nerveMap (LabelledOperator.relabel.{w} ⋙
      PlainOperator.colours)).app _ (nerveEquiv.symm X))
    obtain ⟨F, hF, hF'⟩ := exists_isEquivalence_lift_kept hr hκ (hR X)
    refine isEquivalence_of_factor hF' (areNaturallyEquivalent_of_fibre ?_)
      (hF.areNaturallyEquivalent_comp_fibreMap hr' T hT hTc hF) (h X)
    have e : (fibreMap T hT (nerveEquiv.symm X) ≫ colourMap hκ.comp_eq _) ≫ (fibre r _).ι =
        (fibre _ _).ι ≫ T ≫ κ := (Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (colourMap_ι hκ.comp_eq _)).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ κ) (Subcomplex.lift_ι _ _)).trans (Category.assoc _ _ _))))
    exact (congrArg₂ (AreNaturallyEquivalentOver r) e (colourMap_ι hκ.comp_eq _)).mpr
      (CatTransfer.areNaturallyEquivalentOver_comp_left _ hTκ)
  have key : ∀ {p : newColours r ⟶ nerve LabelledOperator.{w}} (h : T ≫ pullback.snd _ _ = p),
      IsCoCartesianFibration p → (∀ e, IsCoCartesianEdge p e → IsCoCartesianEdge (pullback.snd r
        (nerveMap LabelledOperator.colours)) (T.app _ e)) →
          (∀ s, IsEquivalence (fibreMap T h s)) → IsEquivalence T := by
    rintro _ rfl hp hc hs
    exact isEquivalence_of_fibrewise hr' hp hc hs
  exact key hT hr' hTc hs

end SatakeTheory.CoarseFunctor

end
