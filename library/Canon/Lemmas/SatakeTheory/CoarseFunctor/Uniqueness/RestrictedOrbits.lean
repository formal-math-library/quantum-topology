import Canon.Lemmas.InfinityCat.RelativeAdjoint.PullbackBase
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Uniqueness.UniversalColours
import Canon.Lemmas.SatakeTheory.Tori.Orbit.PlainFibres
import Canon.Lemmas.SatakeTheory.Tori.Orbit.SplitSections
import Canon.Lemmas.SatakeTheory.Tori.Orbit.TransportAlong
import Canon.Lemmas.SatakeTheory.Tori.Scalars.SelfTransport

/-!
# Orbit embeddings over some of the operators

An object over the module without labels has universal colours at the objects over other modules,
by an orbit embedding.  The values at an object over the module without labels use only operators
with one colour.  So two families that agree over these operators give the same sections of colours
at such objects.

See more: Lurie, *Higher algebra*, Sections 4.2.1 and 7.3.2.

## Main results

* `SatakeTheory.CoarseFunctor.exists_universalColours`: the universal colours of an orbit embedding,
  over a category with fewer operators.
* `SatakeTheory.CoarseFunctor.equivalent_sections`: the sections of colours at the objects over the
  module without labels depend only on operators with one colour.
-/

universe w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat LanglandsTheory LanglandsStatement

noncomputable section

namespace SatakeTheory.CoarseFunctor

/-- A transformation of functors with values in a full subcategory. -/
def liftHom {C D : Type*} [Category* C] [Category* D] (P : ObjectProperty C) {F G : D ⥤ C}
    (α : F ⟶ G) (hF : ∀ X, P (F.obj X)) (hG : ∀ X, P (G.obj X)) : P.lift F hF ⟶ P.lift G hG where
  app X := ObjectProperty.homMk (α.app X)
  naturality _ _ f := ObjectProperty.hom_ext _ (α.naturality f)

/-- Constant maps to a full subcategory of operators. -/
theorem const_nerveMap {N : SSet.{w}} {P : ObjectProperty PlainOperator.{w}} {X : PlainOperator.{w}}
    (h : P X) : (SSet.const (nerveEquiv.symm (⟨X, h⟩ : P.FullSubcategory)) : N ⟶ _) ≫
      nerveMap P.ι = SSet.const (nerveEquiv.symm X) :=
  (const_comp _ _).trans (congrArg SSet.const (ComposableArrows.ext₀ rfl))

variable {E E' R E₀ N : SSet.{w}} {q : E ⟶ nerve PlainOperator.{w}}
  {q' : E' ⟶ nerve PlainOperator.{w}} {r : R ⟶ nerve FactorisationOperad.{w}} {col : E ⟶ R}
  {col' : E' ⟶ R} {P : ObjectProperty PlainOperator.{w}} {a : E₀ ⟶ E} {a' : E₀ ⟶ E'}
  {b : E₀ ⟶ nerve P.FullSubcategory} (s : IsPullback a b q (nerveMap P.ι))
  (s' : IsPullback a' b q' (nerveMap P.ι))

section Restrict

variable {D : Type w} [Category.{0} D] (u : D ⥤ LabelledOperator.{w})
  (h₀ : P (PlainOperator.moduleObject 0)) (h₁ : ∀ X, P ((u ⋙ LabelledOperator.free).obj X))
  (h₂ : ∀ X, P ((u ⋙ LabelledOperator.relabel).obj X))

/-- The operators that forget the colours beside a module. -/
def forgetColoursLift : P.lift (u ⋙ LabelledOperator.free) h₁ ⟶
    (Functor.const D).obj (⟨PlainOperator.moduleObject 0, h₀⟩ : P.FullSubcategory) :=
  liftHom P (Functor.whiskerLeft (u ⋙ LabelledOperator.colours) PlainOperator.forgetColours) h₁
    fun _ => h₀

variable (r) in
/-- The new colours over the values of a functor. -/
theorem exists_isPullback_newColours :
    ∃ t : pullback r (nerveMap (u ⋙ LabelledOperator.colours)) ⟶ newColours r,
      t ≫ pullback.fst _ _ = pullback.fst _ _ ∧
        IsPullback t (pullback.snd _ _) (pullback.snd _ _) (nerveMap u) := by
  have h : IsPullback (pullback.fst r (nerveMap (u ⋙ LabelledOperator.colours))) (pullback.snd _ _)
    r (nerveMap u ≫ nerveMap LabelledOperator.colours) := IsPullback.of_hasPullback _ _
  exact ⟨_, IsPullback.lift_fst _ _ _ _, .of_right' h (.of_hasPullback _ _)⟩

include s in
/-- The objects over the values of a functor, when these are among some operators. -/
theorem exists_isPullback_relabelled :
    ∃ t : pullback b (nerveMap (P.lift (u ⋙ LabelledOperator.relabel) h₂)) ⟶ relabelled q,
      t ≫ pullback.fst _ _ = pullback.fst _ _ ≫ a ∧
        IsPullback t (pullback.snd _ _) (pullback.snd _ _) (nerveMap u) := by
  have h : IsPullback (pullback.fst b (nerveMap (P.lift (u ⋙ LabelledOperator.relabel) h₂)) ≫ a)
    (pullback.snd _ _) q (nerveMap u ≫ nerveMap LabelledOperator.relabel) :=
    (IsPullback.of_hasPullback b _).paste_horiz s
  exact ⟨_, IsPullback.lift_fst _ _ _ _, .of_right' h (.of_hasPullback _ _)⟩

variable {u h₁ h₂} {y : (fibre q (nerveEquiv.symm (PlainOperator.moduleObject 0)) : SSet.{w}) _⦋0⦌}

include s in
/-- **The universal colours of an orbit embedding**, over a category with fewer operators. -/
theorem exists_universalColours (hq : IsCoCartesianFibration q) (hr : IsCoCartesianFibration r)
    (Y : OrbitEmbedding q r col y) {y₀ : (fibre b (nerveEquiv.symm
      (⟨PlainOperator.moduleObject 0, h₀⟩ : P.FullSubcategory)) : SSet.{w}) _⦋0⦌}
    (hy : a.app _ y₀.1 = y.1)
    {tR : pullback r (nerveMap (u ⋙ LabelledOperator.colours)) ⟶ newColours r}
    (hR : tR ≫ pullback.fst _ _ = pullback.fst _ _)
    (sR : IsPullback tR (pullback.snd _ _) (pullback.snd _ _) (nerveMap u))
    {tE : pullback b (nerveMap (P.lift (u ⋙ LabelledOperator.relabel) h₂)) ⟶ relabelled q}
    (hE : tE ≫ pullback.fst _ _ = pullback.fst _ _ ≫ a)
    (sE : IsPullback tE (pullback.snd _ _) (pullback.snd _ _) (nerveMap u)) :
    ∃ U : UniversalColours b r (a ≫ col) (u ⋙ LabelledOperator.colours)
      (liftHom P (Functor.whiskerLeft u LabelledOperator.act) h₁ h₂) (forgetColoursLift u h₀ h₁) y₀,
      U.adjoint ≫ tR = tE ≫ Y.adjoint := by
  have := hr.1
  have hb : IsCoCartesianFibration b := .of_isPullback s hq
  have hR' : IsCoCartesianFibration (pullback.snd r (nerveMap (u ⋙ LabelledOperator.colours))) :=
    .of_isPullback (IsPullback.of_hasPullback _ _) hr
  have hE' : IsCoCartesianFibration
      (pullback.snd b (nerveMap (P.lift (u ⋙ LabelledOperator.relabel) h₂))) :=
    .of_isPullback (IsPullback.of_hasPullback _ _) hb
  have := hR'.1
  have := hE'.1
  have hqR := quasicategory_of_innerFibration
    (pullback.snd r (nerveMap (u ⋙ LabelledOperator.colours)))
  have hqE := quasicategory_of_innerFibration
    (pullback.snd b (nerveMap (P.lift (u ⋙ LabelledOperator.relabel) h₂)))
  obtain ⟨F, G, adj, hadj, hF, hG, -⟩ :=
    Y.isOver.exists_of_isPullback (C' := ⟨_, hqR⟩) (D' := ⟨_, hqE⟩) sR sE
  obtain ⟨e, he⟩ := exists_fibre_iso_of_isPullback s (s := nerveEquiv.symm
    (⟨PlainOperator.moduleObject 0, h₀⟩ : P.FullSubcategory))
      (v := nerveEquiv.symm (PlainOperator.moduleObject 0)) (ComposableArrows.ext₀ rfl)
  have hs : (pullback.fst r (nerveMap (u ⋙ LabelledOperator.colours)) ≫ Y.beside) ≫ q =
      (pullback.snd _ _ ≫ nerveMap (P.lift (u ⋙ LabelledOperator.free) h₁)) ≫ nerveMap P.ι := by
    rw [Category.assoc, Y.beside_comp, pullback.condition_assoc]
    rfl
  let β := s.lift _ _ hs
  have hβ : β ≫ a = pullback.fst r (nerveMap (u ⋙ LabelledOperator.colours)) ≫ Y.beside :=
    s.lift_fst _ _ _
  have he' : e.inv ≫ (fibre b _).ι ≫ a = (fibre q _).ι := by rw [← he, e.inv_hom_id_assoc]
  have hy₀ : e.inv.app _ y = y₀ := by
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app he (op ⦋0⦌)) y₀
    obtain rfl : e.hom.app _ y₀ = y := Subtype.ext (h.trans hy)
    exact ConcreteCategory.congr_hom (NatTrans.congr_app e.hom_inv_id (op ⦋0⦌)) y₀
  refine ⟨{
    beside := β
    beside_colours := ?_
    module := pullback.fst _ _ ≫ Y.module ≫ e.inv
    isTransportOf_module := .of_isPullback s ?_ (s.lift_snd _ _ _) ?_
    module_equivalent := ?_
    orbit := F.hom
    isTransportOf_orbit := .of_isPullback s ?_ (s.lift_snd _ _ _) ?_
    adjoint := G.hom
    quasicategory_colours := hqR
    quasicategory_modules := hqE
    adjunction := adj
    isOver := hadj }, hG⟩
  · have h := CatTransfer.areNaturallyEquivalentOver_comp_left
      (pullback.fst r (nerveMap (u ⋙ LabelledOperator.colours))) Y.beside_colours
    rwa [Category.comp_id, ← Category.assoc, ← hβ, Category.assoc] at h
  · have h := Y.isTransportOf_module.comp_left
      (pullback.fst r (nerveMap (u ⋙ LabelledOperator.colours)))
    rw [pullback.condition, ← hβ] at h
    simp only [Category.assoc, he']
    exact h.whiskerLeft
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (fibre_ι_comp _ _)).trans
      ((comp_const _ _).trans ((congrArg (_ ≫ ·) (nerveMap_const _)).trans (comp_const _ _)).symm))
  · have h := (Y.module_equivalent.comp_left
      (pullback.fst r (nerveMap (u ⋙ LabelledOperator.colours)))).comp_right e.inv
    rwa [comp_const, const_comp, hy₀, Category.assoc] at h
  · have h := Y.isTransportOf_orbit.comp_left tR
    rw [sR.w, reassoc_of% hR, ← hβ] at h
    have hF' : tR ≫ Y.orbit ≫ pullback.fst _ _ = (F.hom ≫ pullback.fst _ _) ≫ a := by
      rw [Category.assoc, ← hE, reassoc_of% hF]
      rfl
    rw [hF'] at h
    exact h.whiskerLeft
  · rw [Category.assoc, pullback.condition, reassoc_of% hadj.1]

end Restrict

section Labels

variable {X : PlainOperator.{w}} (h₀ : P X)
  (h₂ : ∀ J, P ((NewLabels.over X ⋙ LabelledOperator.relabel).obj J))

/-- The operators that give a module new labels. -/
def relabelLift : (Functor.const (NewLabels.{w} X.size)).obj (⟨X, h₀⟩ : P.FullSubcategory) ⟶
    P.lift (NewLabels.over X ⋙ LabelledOperator.relabel) h₂ :=
  liftHom P (Functor.whiskerLeft (NewLabels.over X) LabelledOperator.toRelabel) (fun _ => h₀) h₂

include s in
/-- The pullbacks of a module to new labels, when the operators for these are among some. -/
theorem exists_restrictLabels (Y : ColourEmbedding q r col) {i₀ : N ⟶ E₀}
    (hi : (i₀ ≫ a) ≫ q = SSet.const (nerveEquiv.symm X))
    (hi₀ : i₀ ≫ b = SSet.const (nerveEquiv.symm (⟨X, h₀⟩ : P.FullSubcategory)))
    {tE : pullback b (nerveMap (P.lift (NewLabels.over X ⋙ LabelledOperator.relabel) h₂)) ⟶
      relabelled q} (hE : tE ≫ pullback.fst _ _ = pullback.fst _ _ ≫ a)
    (sE : IsPullback tE (pullback.snd _ _) (pullback.snd _ _) (nerveMap (NewLabels.over X))) :
    ∃ ρ : nerve (NewLabels.{w} X.size) ⊗ N ⟶
        pullback b (nerveMap (P.lift (NewLabels.over X ⋙ LabelledOperator.relabel) h₂)),
      ρ ≫ tE = withLabels hi ≫ Y.restrict ∧ ρ ≫ pullback.snd _ _ = fst _ _ ∧
        IsTransportOf b (relabelLift h₀ h₂) (fst _ _) (snd _ _ ≫ i₀) (ρ ≫ pullback.fst _ _) := by
  have w : (withLabels hi ≫ Y.restrict) ≫ pullback.snd _ _ =
      fst _ _ ≫ nerveMap (NewLabels.over X) := by
    rw [Category.assoc, Y.restrict_comp, withLabels_snd]
  refine ⟨sE.lift _ _ w, sE.lift_fst _ _ w, sE.lift_snd _ _ w, .of_isPullback s ?_ ?_ ?_⟩
  · have h := Y.isTransportOf_restrict.comp_left (withLabels hi)
    rw [withLabels_fst, withLabels_snd] at h
    have e : withLabels hi ≫ Y.restrict ≫ pullback.fst _ _ =
        (sE.lift _ _ w ≫ pullback.fst _ _) ≫ a := by
      rw [Category.assoc, ← hE, sE.lift_fst_assoc, Category.assoc]
    rw [e, ← Category.assoc (snd _ _)] at h
    exact h.whiskerLeft
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hi₀).trans ((comp_const _ _).trans
      ((congrArg (_ ≫ ·) (nerveMap_const _)).trans (comp_const _ _)).symm))
  · rw [Category.assoc, pullback.condition, sE.lift_snd_assoc]

end Labels

variable (h₀ : P (PlainOperator.moduleObject 0))
  (h₁ : ∀ J, P ((NewLabels.over (PlainOperator.moduleObject 0) ⋙ LabelledOperator.free).obj J))
  (h₂ : ∀ J, P ((NewLabels.over (PlainOperator.moduleObject 0) ⋙ LabelledOperator.relabel).obj J))
  (hq : IsCoCartesianFibration q) (hq' : IsCoCartesianFibration q') (hr : IsCoCartesianFibration r)
  (hcol : col ≫ r = q ≫ nerveMap PlainOperator.colours)
  (hcc : ∀ e, IsCoCartesianEdge q e → IsCoCartesianEdge r (col.app _ e))
  (hid : ∀ Q : FactorisationOperad.{w}, ∃ F : (fibre q (nerveEquiv.symm
        (PlainOperator.besideModule.obj Q)) : SSet.{w}) ⟶
      fibre q (nerveEquiv.symm (PlainOperator.moduleObject 0)),
    IsAssociatedFunctor q (nerve.edgeMk (PlainOperator.forgetColours.app Q)) F ∧
      IsEquivalence (lift (colourMap hcol _) F))
  (hc : a ≫ col = a' ≫ col')

include s s' h₁ h₂ hq hq' hr hcc hid hc

/-- **The universal colours at the objects over the module without labels** depend only on the
operators with one colour. -/
theorem areNaturallyEquivalentOver_adjoint
    {y : (fibre q (nerveEquiv.symm (PlainOperator.moduleObject 0)) : SSet.{w}) _⦋0⦌}
    {y' : (fibre q' (nerveEquiv.symm (PlainOperator.moduleObject 0)) : SSet.{w}) _⦋0⦌}
    (Y : OrbitEmbedding q r col y) (Y' : OrbitEmbedding q' r col' y')
    {y₀ : (fibre b (nerveEquiv.symm
      (⟨PlainOperator.moduleObject 0, h₀⟩ : P.FullSubcategory)) : SSet.{w}) _⦋0⦌}
    (hy : a.app _ y₀.1 = y.1) (hy' : a'.app _ y₀.1 = y'.1) {i₀ : N ⟶ E₀}
    (hi : (i₀ ≫ a) ≫ q = SSet.const (nerveEquiv.symm (PlainOperator.moduleObject 0)))
    (hi' : (i₀ ≫ a') ≫ q' = SSet.const (nerveEquiv.symm (PlainOperator.moduleObject 0)))
    (hi₀ : i₀ ≫ b = SSet.const (nerveEquiv.symm
      (⟨PlainOperator.moduleObject 0, h₀⟩ : P.FullSubcategory))) :
    AreNaturallyEquivalentOver r (withLabels hi ≫ Y.restrict ≫ Y.adjoint ≫ pullback.fst _ _)
      (withLabels hi' ≫ Y'.restrict ≫ Y'.adjoint ≫ pullback.fst _ _) := by
  have hb : IsCoCartesianFibration b := .of_isPullback s hq
  have := hr.1
  let u := NewLabels.over (PlainOperator.moduleObject.{w} 0)
  obtain ⟨tR, hR, sR⟩ := exists_isPullback_newColours r u
  obtain ⟨tE, hE, sE⟩ := exists_isPullback_relabelled s u h₂
  obtain ⟨tE', hE', sE'⟩ := exists_isPullback_relabelled s' u h₂
  obtain ⟨U, hU⟩ := exists_universalColours s h₀ (h₁ := h₁) hq hr Y hy hR sR hE sE
  obtain ⟨U', hU'⟩ : ∃ U' : UniversalColours b r (a ≫ col) (u ⋙ LabelledOperator.colours)
      (liftHom P (Functor.whiskerLeft u LabelledOperator.act) h₁ h₂) (forgetColoursLift u h₀ h₁) y₀,
      U'.adjoint ≫ tR = tE' ≫ Y'.adjoint :=
    hc ▸ exists_universalColours s' h₀ hq' hr Y' hy' hR sR hE' sE'
  obtain ⟨ρ, hρ, hρ₂, hρt⟩ := exists_restrictLabels s h₀ h₂ Y.toColourEmbedding hi hi₀ hE sE
  obtain ⟨ρ', hρ', hρ₂', hρt'⟩ :=
    exists_restrictLabels s' h₀ h₂ Y'.toColourEmbedding hi' hi₀ hE' sE'
  have hcol₀ : (a ≫ col) ≫ r = b ≫ nerveMap (P.ι ⋙ PlainOperator.colours) := by
    rw [Category.assoc, hcol, reassoc_of% s.w]
    rfl
  have hU₀ : AreNaturallyEquivalentOver (pullback.snd _ _) U.adjoint U'.adjoint :=
    U.equivalent U' hb hr hcol₀
      (fun e he => hcc _ (hq.isCoCartesianEdge_app_of_isPullback s he)) fun J =>
        exists_value_of_isPullback s (π := nerveMap PlainOperator.colours) (hc := hcol) rfl hcol₀
          (nerve.edgeMk _) (nerve.edgeMk (PlainOperator.forgetColours.app _))
          (ComposableArrows.ext₀ rfl) (ComposableArrows.ext₀ rfl) (nerveMap_app_mk₁ P.ι _) (hid _)
  have hR' : IsCoCartesianFibration (pullback.snd r (nerveMap (u ⋙ LabelledOperator.colours))) :=
    .of_isPullback (IsPullback.of_hasPullback _ _) hr
  have := hR'.1
  have := hb.1
  have hρρ' : AreNaturallyEquivalentOver (pullback.snd _ _) ρ ρ' :=
    areNaturallyEquivalentOver_of_isPullback (IsPullback.of_hasPullback _ _) hb
      (hρ₂.trans hρ₂'.symm) (hρt.equivalent hb hρt' (CatTransfer.areNaturallyEquivalentOver_rfl _))
  have key := areNaturallyEquivalentOver_comp_base (r := r) _ pullback.condition
    (CatTransfer.areNaturallyEquivalentOver_trans hR'
      (CatTransfer.areNaturallyEquivalentOver_comp_right U.adjoint U.isOver.2.1 hρρ')
      (CatTransfer.areNaturallyEquivalentOver_comp_left ρ' hU₀))
  have e : (ρ ≫ U.adjoint) ≫ pullback.fst _ _ =
      withLabels hi ≫ Y.restrict ≫ Y.adjoint ≫ pullback.fst _ _ := by
    rw [Category.assoc, ← hR, reassoc_of% hU, reassoc_of% hρ]
  have e' : (ρ' ≫ U'.adjoint) ≫ pullback.fst _ _ =
      withLabels hi' ≫ Y'.restrict ≫ Y'.adjoint ≫ pullback.fst _ _ := by
    rw [Category.assoc, ← hR, reassoc_of% hU', reassoc_of% hρ']
  rwa [e, e'] at key

/-- **The sections of colours at the objects over the module without labels** depend only on the
operators with one colour. -/
theorem equivalent_sections {i : N ⟶ fibre q (nerveEquiv.symm (PlainOperator.moduleObject 0))}
    {i' : N ⟶ fibre q' (nerveEquiv.symm (PlainOperator.moduleObject 0))} {i₀ : N ⟶ E₀}
    (hi : i₀ ≫ a = i ≫ (fibre q _).ι) (hi' : i₀ ≫ a' = i' ≫ (fibre q' _).ι)
    (hi₀ : i₀ ≫ b = SSet.const (nerveEquiv.symm
      (⟨PlainOperator.moduleObject 0, h₀⟩ : P.FullSubcategory))) {x : N _⦋0⦌}
    (Y : OrbitEmbedding q r col (i.app _ x)) (Y' : OrbitEmbedding q' r col' (i'.app _ x)) :
    AreNaturallyEquivalent (i ≫ fibreMap Y.map Y.map_proj _)
      (i' ≫ fibreMap Y'.map Y'.map_proj _) := by
  have hj {E : SSet.{w}} {q : E ⟶ nerve PlainOperator.{w}} {v : (nerve PlainOperator.{w}) _⦋0⦌}
      {j : N ⟶ E} {i : N ⟶ fibre q v} (h : j = i ≫ (fibre q v).ι) : j ≫ q = SSet.const v := by
    rw [h, Category.assoc, fibre_ι_comp, comp_const]
  have hY {E S B : SSet.{w}} {q : E ⟶ B} {q' : S ⟶ B} {v : B _⦋0⦌} {j : N ⟶ E} {i : N ⟶ fibre q v}
      (h : j = i ≫ (fibre q v).ι) (F : E ⟶ S) (hF : F ≫ q' = q) :
      (i ≫ fibreMap F hF v) ≫ (fibre q' v).ι = j ≫ F := by
    rw [h, Category.assoc, Straightening.fibreMap_ι, Category.assoc]
  have h := areNaturallyEquivalentOver_adjoint s s' h₀ h₁ h₂ hq hq' hr hcol hcc hid hc Y Y'
    (y₀ := (Subcomplex.lift i₀ (range_le_fibre _ _ _ hi₀)).app _ x)
    (ConcreteCategory.congr_hom (NatTrans.congr_app hi (op ⦋0⦌)) x)
    (ConcreteCategory.congr_hom (NatTrans.congr_app hi' (op ⦋0⦌)) x) (hj hi) (hj hi') hi₀
  rw [← Y.whiskerLeft_colourSectionValues (hj hi) (hY hi Y.map Y.map_proj),
    ← Y'.whiskerLeft_colourSectionValues (hj hi') (hY hi' Y'.map Y'.map_proj)] at h
  exact (SectionFamily.isFamilyObject_values (m := nerveMap LabelledOperator.colours) hr
    (NewLabels.toFibre (PlainOperator.moduleObject 0))).equivalent h

end SatakeTheory.CoarseFunctor

end
