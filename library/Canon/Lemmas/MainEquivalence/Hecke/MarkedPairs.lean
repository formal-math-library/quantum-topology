import Canon.Lemmas.MainEquivalence.Commutators.ActingInTurn
import Canon.Lemmas.MainEquivalence.Hecke.ColourValues
import Canon.Lemmas.MainEquivalence.Hecke.MarkedLabels

/-!
# Two colours acting at marked labels

A colour acts on a module with the same labels, and then a further colour acts, among whose labels
those of the module are marked.  This is the action of the product of the two colours, naturally in
the labels of the further one.

## Main definitions and results

* `SatakeTheory.NewLabels.joinMarked`: the product of the two colours.
* `SatakeTheory.NewLabels.actFirstMarked`: the first colour acts.
* `SatakeTheory.NewLabels.joinMarked_comp_actMarked`: the product acts as the two colours in turn.
* `SatakeTheory.ColourValues.exists_actInTurn_marked`: the values.
-/

universe w u

open CategoryTheory LanglandsStatement SatakeTheory.ModuleFibre LanglandsTheory
open LanglandsTheory.RanTuples (wholeObj)
open LanglandsStatement.HeckeActionOperad (actFirstMap)

noncomputable section

namespace SatakeTheory

/-- An operation on a module without labels, for modules whose labels go to given ones. -/
def PlainOperator.withLabel {A B : FactorisationOperad.{w}} {s t : ℕ}
    (f : (⟨A, 0⟩ : PlainOperator.{w}) ⟶ ⟨B, t⟩) (l : Fin s → Fin t) :
    (⟨A, s⟩ : PlainOperator.{w}) ⟶ ⟨B, t⟩ :=
  let F : HeckeActionOperad.Hom _ _ := f
  { points := F.points
    scalars := F.scalars
    act := F.act
    index_of_act := F.index_of_act
    cluster_of_act := F.cluster_of_act
    label := l
    before := F.before
    acting_of_before := F.acting_of_before
    before_irrefl := F.before_irrefl
    before_trans := F.before_trans
    before_total := F.before_total :
      HeckeActionOperad.Hom ⟨A, InfinityCat.MarkedFin.of 0, s⟩ ⟨B, InfinityCat.MarkedFin.of 0, t⟩ }

namespace NewLabels

open MainEquivalence

variable (r : ℕ)

/-- The labels of a module are their marks. -/
def joinMarks : (forgetMarks.{w} (r + 1) ⋙ CategoryTheory.Prod.sectR ⟨r, Fin.elim0⟩ _) ⋙ union ⟶
    forgetMarks (r + 1) where
  app Q := (⟨fun i => Sum.elim Q.label id ((unionLabels r Q.card).symm i), fun i =>
    ⟨unionLabels r Q.card (.inr i), by simp⟩, fun i => i.elim0⟩ :
      Hom (union.obj (⟨r, Fin.elim0⟩, (forgetMarks (r + 1)).obj Q)) ⟨Q.card, Fin.elim0⟩)
  naturality Q Q' f := Hom.ext (funext fun i => by
    let F : ((⟨r, Fin.elim0⟩, (forgetMarks (r + 1)).obj Q) : NewLabels.{w} 0 × NewLabels.{w} 0) ⟶
      (⟨r, Fin.elim0⟩, (forgetMarks (r + 1)).obj Q') := (𝟙 _, (forgetMarks _).map f)
    obtain ⟨i | i, rfl⟩ := (unionLabels r Q.card).surjective i
    · have h : (unionLabels r Q'.card).symm (Hom.label (union.map F)
          (unionLabels r Q.card (.inl i))) = .inl i :=
        (Equiv.symm_apply_eq _).2 (union_map_left F i)
      exact (congrArg (Sum.elim Q'.label id) h).trans ((Hom.comm f i).symm.trans
        (congrArg (fun x => Hom.label f (Sum.elim Q.label id x))
          (Equiv.symm_apply_apply (unionLabels r Q.card) (.inl i)).symm))
    · have h : (unionLabels r Q'.card).symm (Hom.label (union.map F)
          (unionLabels r Q.card (.inr i))) = .inr (Hom.label f i) :=
        (Equiv.symm_apply_eq _).2 (union_map_right F i)
      exact (congrArg (Sum.elim Q'.label id) h).trans
        (congrArg (fun x => Hom.label f (Sum.elim Q.label id x))
          (Equiv.symm_apply_apply (unionLabels r Q.card) (.inr i)).symm))

/-- The labels of a colour and a module, in front of further ones. -/
abbrev withFirst : NewLabels.{w} (r + 1) ⥤ NewLabels.{w} 0 × NewLabels.{w} 0 :=
  forgetMarks (r + 1) ⋙ CategoryTheory.Prod.sectR ⟨r, Fin.elim0⟩ _

/-- A colour, and a further one with the labels of the first among its own. -/
abbrev markedPairs : NewLabels.{w} (r + 1) ⥤ FactorisationOperad.{w} :=
  withFirst r ⋙ besideColour ⋙ LabelledOperator.colours

/-- The product of the two colours. -/
def joinMarked : markedPairs.{w} r ⟶ forgetMarks (r + 1) ⋙ colour :=
  Functor.whiskerLeft (withFirst r) convolve ≫ Functor.whiskerRight (joinMarks r) colour

/-- The first colour acts on the module. -/
def actFirstMarked : markedPairs.{w} r ⋙ PlainOperator.besideLabels (r + 1) ⟶
    besideMarked (r + 1) where
  app Q := PlainOperator.withLabel (actFirstMap r Q.card) id
  naturality Q Q' f := by
    have h := LabelledOperator.act.naturality (besideColour.map ((withFirst r).map f))
    have h' : PlainOperator.besideModule.map ((markedPairs r).map f) ≫ actFirstMap r Q'.card =
        actFirstMap r Q.card ≫ (besideMarked (r + 1)).map f :=
      (congrArg (_ ≫ ·) (actFirst_colour r Q'.card)).symm.trans
        (h.trans (congrArg (· ≫ _) (actFirst_colour r Q.card)))
    exact congrArg (PlainOperator.withLabel · id) h'

/-- **The product acts as the two colours in turn.** -/
theorem joinMarked_comp_actMarked :
    Functor.whiskerRight (joinMarked.{u + 1} r) (PlainOperator.besideLabels (r + 1)) ≫
      actMarked (r + 1) = actFirstMarked r ≫ actMarked (r + 1) := by
  ext Q
  let p := Hom.label ((joinMarks.{u + 1} r).app Q)
  have hp : Function.Surjective p := Hom.surjective _
  have hl : p ∘ HeckeActionOperad.leftLabel r Q.card = Q.label := funext fun i =>
    congrArg (Sum.elim Q.label id) (Equiv.symm_apply_apply (unionLabels r Q.card) (.inl i))
  have hr : p ∘ HeckeActionOperad.rightLabel r Q.card = id := funext fun i =>
    congrArg (Sum.elim Q.label id) (Equiv.symm_apply_apply (unionLabels r Q.card) (.inr i))
  have h : PlainOperator.besideModule.map ((joinMarked.{u + 1} r).app Q) ≫ actAt id Fin.elim0 =
      actFirstMap r Q.card ≫ actAt id Q.label := by
    refine (congrArg₂ (· ≫ ·) (PlainOperator.besideModule.map_comp _ _)
      (relabelModule_comp_colourAction Q.card)).trans ?_
    refine (Category.assoc _ _ _).trans ((congrArg (HeckeActionOperad.convolveMap r Q.card ≫ ·)
      (LanglandsSpectral.heckeMap_comp_moduleDiagonal p hp).symm).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ HeckeActionOperad.moduleDiagonal p)
      (LanglandsSpectral.convolveMap_comp_heckeMap r Q.card)).trans ?_)
    refine (Category.assoc _ _ _).trans (congrArg (actFirstMap r Q.card ≫ ·)
      ((actSecondMap_comp_moduleDiagonal p).trans ?_))
    exact congrArg₂ (fun l e => relabelModule (wholeObj.{u} Q.card) l ≫ colourAction Q.card e) hl hr
  exact congrArg (PlainOperator.withLabel · Q.label) h

/-- When the first colour has acted, the further one may be forgotten before or after. -/
theorem actFirstMarked_comp_toModule (Q : NewLabels.{u + 1} (r + 1)) :
    (actFirstMarked r).app Q ≫ ((besideMarked (r + 1)).obj Q).toModule =
      (PlainOperator.besideLabels (r + 1)).map (keepLabels.app ((withFirst r).obj Q)) ≫
        actAt.{u} id id :=
  have h : PlainOperator.besideModule.map (keepFirst r Q.card) ≫ actAt.{u} id Fin.elim0 =
      actFirstMap r Q.card ≫ forgetColours (wholeObj.{u} Q.card) (r + 1) :=
    (congrArg (PlainOperator.besideModule.map (keepFirst r Q.card) ≫ ·)
      (relabelModule_comp_colourAction r)).trans
        ((act_comp_toModule ⟨r, Fin.elim0⟩ ⟨Q.card, Fin.elim0⟩).symm.trans
          (congrArg (· ≫ forgetColours (wholeObj Q.card) (r + 1)) (actFirst_colour r Q.card)))
  congrArg (PlainOperator.withLabel · id) h.symm

/-- Of the two colours beside the module, the first one is kept. -/
def keepFirstMarked : markedPairs.{w} r ⋙ PlainOperator.besideLabels (r + 1) ⟶
    (Functor.const _).obj
      ((PlainOperator.besideLabels (r + 1)).obj (colour.obj ⟨r, Fin.elim0⟩)) where
  app Q := (PlainOperator.besideLabels (r + 1)).map (keepLabels.app ((withFirst r).obj Q))
  naturality Q Q' f := by
    have h := keepLabels.naturality ((withFirst r).map f)
    have h' := congrArg (keepLabels.app ((withFirst r).obj Q) ≫ ·) (colour.map_id ⟨r, Fin.elim0⟩)
    exact ((PlainOperator.besideLabels (r + 1)).map_comp _ _).symm.trans
      ((congrArg _ (h.trans (h'.trans (Category.comp_id _)))).trans (Category.comp_id _).symm)

end NewLabels

open NewLabels MainEquivalence

/-- Colours beside a module are forgotten before or after a map of them. -/
theorem PlainOperator.besideLabels_map_comp_toModule {A B : FactorisationOperad.{w}} (f : A ⟶ B)
    (s : ℕ) : (besideLabels s).map f ≫ ((besideLabels s).obj B).toModule =
      ((besideLabels s).obj A).toModule :=
  (ofPoints_comp_forgetColours f id).trans ((congrArg (ModuleFibre.forgetColours A s ≫ ·)
    ((besideLabels s).map_id ⟨InfinityCat.FinPtd.of 0, Fin.elim0⟩)).trans (Category.comp_id _))

variable {𝒜 𝒳 𝒴 : Type*} [Category* 𝒜] [Category* 𝒳] [Category* 𝒴]
  {P : 𝒳 ⥤ FactorisationOperad.{u + 1}} {P' : 𝒴 ⥤ PlainOperator.{u + 1}} {c : 𝒴 ⥤ 𝒳} {r : ℕ}
  {Q : 𝒜 ⥤ NewLabels.{u + 1} (r + 1)} {V C T : 𝒜 ⥤ 𝒳} {M M₁ N N' : 𝒜 ⥤ 𝒴}

/-- **A colour acts on the module at its labels, and then a further one acts**: the value is that of
their product. -/
theorem ColourValues.exists_actInTurn_marked (hc : IsColouring P P' c)
    (v₁ : ColourValues P P' c ((Functor.const 𝒜).map (actAt.{u} (r := r) id id)) V M M₁)
    (v₂ : ColourValues P P' c (Functor.whiskerLeft Q (actMarked (r + 1))) C M₁ N)
    (v : ColourValues P P' c (Functor.whiskerLeft Q (actMarked (r + 1))) T M N') {K : 𝒜 ⥤ 𝒳}
    (hM : ∀ {a b : 𝒜} (f : a ⟶ b), P'.IsHomLift (𝟙 (PlainOperator.moduleObject (r + 1))) (M.map f))
    (hK : ∀ {a b : 𝒜} (f : a ⟶ b), P.IsHomLift ((markedPairs r).map (Q.map f)) (K.map f))
    {k₁ : K ⟶ V} {k₂ : K ⟶ C} {k : K ⟶ T}
    (hk₁ : ∀ a, P.IsStronglyCocartesian (keepLabels.app ((withFirst r).obj (Q.obj a))) (k₁.app a))
    (hk₂ : ∀ a, P.IsStronglyCocartesian (keepFurther.app ((withFirst r).obj (Q.obj a))) (k₂.app a))
    (hk : ∀ a, P.IsStronglyCocartesian ((joinMarked r).app (Q.obj a)) (k.app a)) :
    ∃ i : N ≅ N', (∀ a, P'.IsHomLift (𝟙 (PlainOperator.moduleObject ((Q.obj a).card + 1)))
        (i.hom.app a)) ∧
      v₁.ActInTurn v₂ v (Functor.whiskerLeft Q (keepFirstMarked r))
        (Functor.whiskerLeft Q (actFirstMarked r))
        (Functor.whiskerLeft Q (Functor.whiskerRight (joinMarked r)
          (PlainOperator.besideLabels (r + 1)))) k₁ k₂ k i := by
  have hX {A B : FactorisationOperad.{u + 1}} (f : A ⟶ B) {a v : 𝒴} {φ : a ⟶ v}
      (h : P'.IsStronglyCocartesian ((PlainOperator.besideLabels (r + 1)).obj A).toModule φ) :
      P'.IsStronglyCocartesian ((PlainOperator.besideLabels (r + 1)).map f ≫
        ((PlainOperator.besideLabels (r + 1)).obj B).toModule) φ :=
    (congrArg (P'.IsStronglyCocartesian · φ)
      (PlainOperator.besideLabels_map_comp_toModule f (r + 1))).mpr h
  exact v₁.exists_actInTurn v₂ v hc
    (congrArg (Functor.whiskerLeft Q) (joinMarked_comp_actMarked r).symm) hK
    (fun f => ⟨𝟙 _, (PlainOperator.besideLabels_map_comp_toModule ((markedPairs r).map (Q.map f))
      (r + 1)).trans (Category.comp_id _).symm, hM f⟩) (hX _)
    (fun {_ _ φ b} h => (congrArg (P'.IsStronglyCocartesian · φ)
      (actFirstMarked_comp_toModule r (Q.obj b))).mpr h) (hX _) hk₁ hk₂ hk

end SatakeTheory

end
