import Canon.Lemmas.SatakeTheory.Tori.Orbit.Exists
import Canon.Lemmas.SatakeTheory.Tori.Orbit.SplitEdges

/-!
# CoCartesian edges and the right adjoint of values of colours

The right adjoint of values of colours keeps coCartesian edges along the morphisms that forget all
colours beside the module, and along any morphism as soon as it does along the composite with one of
these.

See more: Lurie, *Higher algebra*, Section 7.3.2.

## Main results

* `SatakeTheory.isCoCartesianEdge_adjoint_of_colours`: the reduction for values of colours.
* `SatakeTheory.ColourEmbedding.isCoCartesianEdge_adjoint_toModuleAlone`: the universal colours when
  the colours beside the module are forgotten.
-/

universe u w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat LanglandsStatement LanglandsTheory

namespace SatakeTheory

section

variable {O C D : Type u} [Category.{0} O] [Category.{0} C] [Category.{0} D] {A : O ⥤ C}
  {E R R' E' : SSet.{u}} {q : E ⟶ nerve O} {r : R ⟶ nerve C} {col : E ⟶ R}
  {ν : D ⥤ C} {w : D ⥤ O} {aR : R' ⟶ R} {pR : R' ⟶ nerve D} {aE : E' ⟶ E} {pE : E' ⟶ nerve D}
  {θ : ν ⟶ w ⋙ A}

/-- **The right adjoint of values of colours keeps coCartesian edges** along `g`, and along `f` as
soon as it does along `f ≫ g`, when the fibres over the source of `g` are products. -/
theorem isCoCartesianEdge_adjoint_of_colours (hq : IsCoCartesianFibration q)
    (hr : IsCoCartesianFibration r) (hcol : col ≫ r = q ≫ nerveMap A)
    (hcc : ∀ e, IsCoCartesianEdge q e → IsCoCartesianEdge r (col.app _ e))
    (sR : IsPullback aR pR r (nerveMap ν)) (sE : IsPullback aE pE q (nerveMap w)) {P : R' ⟶ E'}
    (hP : P ≫ pE = pR) (hPc : ∀ e, IsCoCartesianEdge pR e → IsCoCartesianEdge pE (P.app _ e))
    {κ : R' ⟶ R} (hκ : IsTransportOf r θ pR aR κ)
    (hPκ : AreNaturallyEquivalentOver r (P ≫ aE ≫ col) κ) {hR' : Quasicategory R'}
    {hE' : Quasicategory E'}
    {ρ : E' ⟶ R'} {adj : InfinityCat.Adjunction (C := (⟨R', hR'⟩ : SSet.QCat.{u}))
      (D := ⟨E', hE'⟩) (ObjectProperty.homMk P) (ObjectProperty.homMk ρ)} (hadj : adj.IsOver pR pE)
    (hρ : AreNaturallyEquivalentOver r (ρ ≫ κ) (aE ≫ col)) {Y Z : D} (g : Y ⟶ Z)
    (hR : ∃ (T : (fibre r (nerveEquiv.symm (ν.obj Y)) : SSet.{u}) ⟶
          fibre r (nerveEquiv.symm ((w ⋙ A).obj Y)))
        (T' : (fibre r (nerveEquiv.symm (ν.obj Y)) : SSet.{u}) ⟶
          fibre r (nerveEquiv.symm (ν.obj Z))),
      IsAssociatedFunctor r (nerve.edgeMk (θ.app Y)) T ∧
        IsAssociatedFunctor r (nerve.edgeMk (ν.map g)) T' ∧ IsEquivalence (lift T T'))
    (hE : ∃ F : (fibre q (nerveEquiv.symm (w.obj Y)) : SSet.{u}) ⟶
          fibre q (nerveEquiv.symm (w.obj Z)),
      IsAssociatedFunctor q (nerve.edgeMk (w.map g)) F ∧
        IsEquivalence (lift (colourMap hcol _) F)) :
    (∀ e, IsCoCartesianEdge pE e → pE.app _ e = ComposableArrows.mk₁ g →
      IsCoCartesianEdge pR (ρ.app _ e)) ∧
    ∀ {X : D} (f : X ⟶ Y), (∀ e, IsCoCartesianEdge pE e → pE.app _ e =
      ComposableArrows.mk₁ (f ≫ g) → IsCoCartesianEdge pR (ρ.app _ e)) →
        ∀ e, IsCoCartesianEdge pE e → pE.app _ e = ComposableArrows.mk₁ f →
          IsCoCartesianEdge pR (ρ.app _ e) := by
  have := hr.1
  have sC := IsPullback.of_hasPullback r (nerveMap (w ⋙ A))
  have hpR : IsCoCartesianFibration pR := .of_isPullback sR hr
  have hpE : IsCoCartesianFibration pE := .of_isPullback sE hq
  have hpC : IsCoCartesianFibration (pullback.snd r (nerveMap (w ⋙ A))) := .of_isPullback sC hr
  let κ' : R' ⟶ pullback r (nerveMap (w ⋙ A)) := pullback.lift κ pR hκ.comp_eq
  let γ : E' ⟶ pullback r (nerveMap (w ⋙ A)) := pullback.lift (aE ≫ col) pE (by
    rw [Category.assoc, hcol, sE.w_assoc]
    rfl)
  have hκ₁ : κ' ≫ pullback.fst _ _ = κ := pullback.lift_fst _ _ _
  have hγ₁ : γ ≫ pullback.fst _ _ = aE ≫ col := pullback.lift_fst _ _ _
  have hκ₂ : κ' ≫ pullback.snd _ _ = pR := pullback.lift_snd _ _ _
  have hγ₂ : γ ≫ pullback.snd _ _ = pE := pullback.lift_snd _ _ _
  obtain ⟨H, hH, hH₀, hH₁, hHe⟩ := id hκ
  have hκγ : AreNaturallyEquivalentOver (pullback.snd _ _) (P ≫ γ) κ' :=
    areNaturallyEquivalentOver_of_isPullback sC hr (by rw [Category.assoc, hγ₂, hκ₂, hP])
      (by rwa [Category.assoc, hκ₁, hγ₁])
  have hρ' : AreNaturallyEquivalentOver (pullback.snd _ _) (ρ ≫ κ') γ :=
    areNaturallyEquivalentOver_of_isPullback sC hr
      (by rw [Category.assoc, hκ₂, hγ₂]; exact hadj.2.1) (by rwa [Category.assoc, hκ₁, hγ₁])
  have hκc : ∀ e, IsCoCartesianEdge pR e → IsCoCartesianEdge (pullback.snd _ _) (κ'.app _ e) :=
    fun e he => .of_isPullback sC (by
      have := isCoCartesianEdge_app_end hr.1 H e
        (by rw [hH₀]; exact hr.isCoCartesianEdge_app_of_isPullback sR he) hHe
      rwa [hH₁, ← hκ₁] at this)
  have hγc : ∀ e, IsCoCartesianEdge pE e → IsCoCartesianEdge (pullback.snd _ _) (γ.app _ e) :=
    fun e he => .of_isPullback sC (by
      have : IsCoCartesianEdge r ((aE ≫ col).app _ e) :=
        hcc _ (hq.isCoCartesianEdge_app_of_isPullback sE he)
      rwa [← hγ₁] at this)
  obtain ⟨a, ha⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hpR (nerve.edgeMk g)
  obtain ⟨b, hb⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hpE (nerve.edgeMk g)
  obtain ⟨T₁, T₂, hT₁, hT₂, hT₁₂⟩ := hR
  obtain ⟨F, hF, hcF⟩ := hE
  have hA := isEquivalence_lift_kept hr sR sC hκ₂ (by rwa [hκ₁]) g hT₁ hT₂ hT₁₂ ha
  have hB := isEquivalence_lift_colours_baseChange hq hr hcol sE sC hγ₂ hγ₁ g hF hcF hb
  exact ⟨fun e => isCoCartesianEdge_rightAdjoint_of_split hadj hpC hκ₂ hγ₂ hpR hpE hκγ hPc hκc hγc
    ha hA hb hB, fun f hfg e => isCoCartesianEdge_rightAdjoint_of_comp hadj hpC hκ₂ hγ₂ hpR hpE hκγ
      hPc hκc hγc ha hA hb hB hρ' f hfg⟩

end

instance (X : LabelledOperator.{w}) : LabelledOperator.proj.IsStronglyCartesian
    (LabelledOperator.proj.map X.toModuleAlone) X.toModuleAlone := by
  let g : X.operator ⟶ LabelledOperator.proj.obj X.moduleAlone :=
    ModuleFibre.forgetColours X.operator.points X.operator.size
  have h : LabelledOperator.proj.IsStronglyCartesian g (X.moduleAlone.restrictMap g) :=
    inferInstance
  exact h

namespace ColourEmbedding

variable {E R : SSet.{w}} {q : E ⟶ nerve PlainOperator.{w}} {r : R ⟶ nerve FactorisationOperad.{w}}
  {col : E ⟶ R} (Y : ColourEmbedding q r col)

variable (hq : IsCoCartesianFibration q) (hr : IsCoCartesianFibration r)
  (hcol : col ≫ r = q ≫ nerveMap PlainOperator.colours)
  (hcc : ∀ e, IsCoCartesianEdge q e → IsCoCartesianEdge r (col.app _ e))
  (hid : ∀ {X : PlainOperator.{w}} {n : ℕ} (f : X ⟶ PlainOperator.moduleObject n),
    (∀ a, HeckeActionOperad.Hom.act f a = none) →
    Function.Bijective (HeckeActionOperad.Hom.label f) →
    ∃ F : (fibre q (nerveEquiv.symm X) : SSet.{w}) ⟶
        fibre q (nerveEquiv.symm (PlainOperator.moduleObject n)),
      IsAssociatedFunctor q (nerve.edgeMk f) F ∧ IsEquivalence (lift (colourMap hcol _) F))
  (hR : ∀ X : LabelledOperator.{w},
    ∃ (T : (fibre r (nerveEquiv.symm (LabelledOperator.colours.obj X)) : SSet.{w}) ⟶
          fibre r (nerveEquiv.symm X.operator.points))
      (T' : (fibre r (nerveEquiv.symm (LabelledOperator.colours.obj X)) : SSet.{w}) ⟶
          fibre r (nerveEquiv.symm (LabelledOperator.colours.obj X.moduleAlone))),
      IsAssociatedFunctor r (nerve.edgeMk (forgetFirst X.operator.points X.card)) T ∧
        IsAssociatedFunctor r (nerve.edgeMk (LabelledOperator.colours.map X.toModuleAlone)) T' ∧
          IsEquivalence (lift T T'))

include hq hr hcol hcc hid hR

/-- **The universal colours keep coCartesian edges** when the colours beside the module are
forgotten. -/
theorem isCoCartesianEdge_adjoint_toModuleAlone (T : LabelledOperator.{w}) (e : (relabelled q) _⦋1⦌)
    (hef : (pullback.snd q (nerveMap LabelledOperator.relabel)).app _ e =
      ComposableArrows.mk₁ T.toModuleAlone) (he : IsCoCartesianEdge (pullback.snd _ _) e) :
    IsCoCartesianEdge (pullback.snd _ _) (Y.adjoint.app _ e) :=
  (isCoCartesianEdge_adjoint_of_colours (ν := LabelledOperator.colours)
    (w := LabelledOperator.relabel) hq hr hcol hcc (IsPullback.of_hasPullback r _)
    (IsPullback.of_hasPullback q _) Y.orbit_comp (fun _ => Y.isCoCartesianEdge_orbit)
    Y.isTransportOf_kept Y.orbit_kept Y.isOver Y.adjoint_kept T.toModuleAlone (hR T)
    (hid (LabelledOperator.relabel.map T.toModuleAlone) (fun _ => rfl) Function.bijective_id)).1
    e he hef

end ColourEmbedding

end SatakeTheory
