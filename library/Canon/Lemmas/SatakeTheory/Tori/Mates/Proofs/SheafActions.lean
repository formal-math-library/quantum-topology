import Canon.Lemmas.SatakeTheory.Tori.Mates.Proofs.ExteriorWords
import Canon.Lemmas.SatakeTheory.Tori.Mates.Proofs.IdempotentActions
import Canon.Lemmas.SatakeTheory.Tori.Mates.Proofs.NaturalProducts
import Canon.Lemmas.SatakeTheory.Tori.Mates.Proofs.UnitColours

/-!
# Actions of sheaves on modules

Transports compute the actions of sheaves, as colours, on the modules with the same labels.  If
the structure sheaf keeps each module and acts by a functor that preserves small colimits, then
invertible sheaves act by equivalences.

See more: Lurie, *Higher algebra*, Sections 4.2.1 and 4.8.2.

## Main results

* `SatakeTheory.nonempty_act_iso`, `SatakeTheory.exists_act_sheaf_iso`: transports compute the action.
* `SatakeTheory.isEquivalence_act_of_isUnit`: invertible sheaves act by equivalences.
-/

universe w u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry DerivedGeometry.Prestack InfinityCat LanglandsStatement
  SSet LanglandsSpectral SegalAction
open SSet.Truncated (HomotopyCategory)
open LanglandsTheory.RanTuples (Labels wholeObj)
open LanglandsStatement.HeckeActionOperad (algebraPart moduleObject)
open InfinityCat.SegalFibration (mapHo mapHo_comp fibreHoAt)

noncomputable section

namespace SatakeTheory

open LabelledOperator

section Transport

variable {D : Type w} [Category.{0} D] {A M : SSet.{w}} {p : A ⟶ nerve D} {r : M ⟶ A}

/-- **Transports compute the action of one word.** -/
theorem nonempty_act_iso (hp : InnerFibration p) (hr : InnerFibration (r ≫ p)) {o d : D}
    {T : ∀ ⦃d : D⦄, (d ⟶ o) → Prop} (hten : IsTensored (indexFunctor p) (mapHo r) o T)
    {s t : d ⟶ o} (ht : T t) {B : SSet.{w}} [Quasicategory B]
    {v : (fibre p (nerveEquiv.symm d) : SSet.{w}) _⦋0⦌}
    {J : B ⟶ (fibre (r ≫ p) (nerveEquiv.symm o) : SSet.{w})}
    {g : B ⟶ (fibre (r ≫ p) (nerveEquiv.symm d) : SSet.{w})}
    {a : B ⟶ (fibre (r ≫ p) (nerveEquiv.symm o) : SSet.{w})}
    (hi : AreNaturallyEquivalent (g ≫ InfinityCat.fibreMap r rfl _) (SSet.const v))
    (hπ : Carries (r ≫ p) t g J) (hc : Carries (r ≫ p) s g a) :
    Nonempty (mapHo a ⋙ fibreHoAt p r (nerveEquiv.symm o) ≅
      (mapHo J ⋙ fibreHoAt p r (nerveEquiv.symm o)) ⋙ act hten ((fibreWord s ht).obj
        ((fibreToFiber p (nerveEquiv.symm d)).obj (HomotopyCategory.mk v)))) := by
  have := quasicategory_fibre p (nerveEquiv.symm d)
  obtain ⟨σ, hσ⟩ := hπ.exists_natTrans hr
  obtain ⟨c, hc'⟩ := hc.exists_natTrans hr
  obtain ⟨i⟩ := hi.nonempty_iso_hoFunctor
  let v' := (fibreToFiber p (nerveEquiv.symm d)).obj (HomotopyCategory.mk v)
  let S := CategoryTheory.Prod.snd (Discrete PUnit.{w + 1}) ((truncation 2).obj B).HomotopyCategory
  obtain ⟨j⟩ : Nonempty ((S ⋙ mapHo g ⋙ fibreHoAt p r (nerveEquiv.symm d)) ⋙
      fiberMap (mapHo r) (indexFunctor p) (nerveEquiv (nerveEquiv.symm d)) ≅
        CategoryTheory.Prod.fst _ _ ⋙ Functor.fromPUnit v') := by
    have e₁ := congrArg (S ⋙ ·)
      (mapHo_comp_fibreHoAt_comp_fiberMap (p := p) (r := r) (s := nerveEquiv.symm d) g)
    have e₂ : mapHo (SSet.const v : B ⟶ _) = (Functor.const _).obj (HomotopyCategory.mk v) :=
      mapHomotopyCategory_const v
    exact e₁ ▸ ⟨Functor.isoWhiskerLeft S (Functor.isoWhiskerRight (i ≪≫ eqToIso e₂) _) ≪≫
      NatIso.ofComponents (fun x => Iso.refl _) fun f => (Category.comp_id _).trans
        (((fibreToFiber p (nerveEquiv.symm d)).map_id _).trans (Category.id_comp _).symm)⟩
  obtain ⟨e⟩ := exists_wordAction_iso hten ht (J := mapHo J ⋙ fibreHoAt p r (nerveEquiv.symm o))
    (Y := S ⋙ mapHo a ⋙ fibreHoAt p r (nerveEquiv.symm o)) j (Functor.whiskerLeft S σ)
    (fun x => hσ _) (Functor.whiskerLeft S c) fun x => hc' _
  let I := CategoryTheory.Prod.sectR (⟨⟨⟩⟩ : Discrete PUnit.{w + 1})
    ((truncation 2).obj B).HomotopyCategory
  exact ⟨Functor.isoWhiskerLeft I e ≪≫ NatIso.ofComponents (fun x => Iso.refl _) fun f =>
    (Category.comp_id _).trans ((congrArg (valueMap hten ·
      ((mapHo J ⋙ fibreHoAt p r (nerveEquiv.symm o)).map f))
        ((Functor.fromPUnit v' ⋙ fibreWord s ht).map_id _)).trans (Category.id_comp _).symm)⟩

end Transport

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} {W : Prestack k}
  {n : ℕ} {A : SSet.{u + 1}} {Q : A ⟶ nerve HeckeActionOperad.{u + 1}}
  (hQ : IsCoCartesianFibration Q) {colours : A ⟶ representationFamily X W}
  {hcol : colours ≫ representationFamily.proj X W = Q ≫ nerveMap algebraPart}
  {hcol' : (pullback.fst Q (nerveMap PlainOperator.toHecke) ≫ colours) ≫
    representationFamily.proj X W = plainProj Q ≫ nerveMap PlainOperator.colours}
  (hten : IsTensored (indexFunctor (pullback.snd (representationFamily.proj X W)
      (nerveMap (relabel ⋙ PlainOperator.colours)))) (mapHo (moduleColours hcol'))
    (labelled ⟨FinPtd.of 0, Fin.elim0⟩ n) (ForgetsColours n))
  {P : (QCoh (spreadPrestack X W (Labels.{u} n)) : SSet.{u + 1}) ⟶
    fibre (pullback.snd (representationFamily.proj X W)
      (nerveMap (relabel ⋙ PlainOperator.colours)))
        (nerveEquiv.symm (labelled (withModule ⟨FinPtd.of 0, Fin.elim0⟩ n) n))}
  (hP : P ≫ (fibre _ _).ι ≫ pullback.fst _ _ = fromSpreadSheaves X W n ≫ (fibre _ _).ι)
  (ht : ForgetsColours n (toModuleAlone
    (labelled (withModule.{u + 1} ⟨FinPtd.of 0, Fin.elim0⟩ n) n)))

include hQ hP in
/-- Transports compute the actions of sheaves, through one equivalence. -/
theorem exists_act_sheaf_iso :
    ∃ Θ : ((truncation 2).obj (fibre Q (nerveEquiv.symm (moduleObject (n + 1))) :
        SSet.{u + 1})).HomotopyCategory ⥤ (mapHo (moduleColours hcol') ⋙ indexFunctor (pullback.snd
          (representationFamily.proj X W) (nerveMap (relabel ⋙ PlainOperator.colours)))).Fiber
            (labelled ⟨FinPtd.of 0, Fin.elim0⟩ n), Θ.IsEquivalence ∧
      ∀ {O : (QCoh (spreadPrestack X W (Labels.{u} n)) : SSet.{u + 1}) _⦋0⦌}
        {g : (fibre Q (nerveEquiv.symm (moduleObject (n + 1))) : SSet.{u + 1}) ⟶
          fibre Q (nerveEquiv.symm (ModuleFibre.withModule (wholeObj.{u} n) (n + 1)))}
        {b : (fibre Q (nerveEquiv.symm (moduleObject (n + 1))) : SSet.{u + 1}) ⟶
          fibre Q (nerveEquiv.symm (moduleObject (n + 1)))},
        IsPair hcol (ModuleFibre.forgetColours (wholeObj n) (n + 1))
          (SSet.const O ≫ fromSpreadSheaves X W n) (𝟙 _) g →
        Carries Q (ModuleFibre.colourAction n id) g b →
          Nonempty (mapHo b ⋙ Θ ≅ Θ ⋙ act hten (((mapHo P ⋙ fibreToFiber _ _) ⋙
            fibreWord (actOn ⟨FinPtd.of 0, Fin.elim0⟩ n) ht).obj (hoObj O))) := by
  have hR := isCoCartesianFibration_representationFamily X W
  have hO : withModule.{u + 1} ⟨FinPtd.of 0, Fin.elim0⟩ n = wholeObj.{u} n :=
    congrArg (FactorisationOperad.mk (FinPtd.of 1)) (funext fun i => by fin_cases i; rfl)
  -- the family of modules with new labels
  let p := pullback.snd (representationFamily.proj X W) (nerveMap (relabel ⋙ PlainOperator.colours))
  have sM := isPullback_moduleColours hcol'
  have hO' : (relabel ⋙ PlainOperator.toHecke).obj (labelled (withModule.{u + 1}
      ⟨FinPtd.of 0, Fin.elim0⟩ n) n) = ModuleFibre.withModule (wholeObj.{u} n) (n + 1) :=
    congrArg (ModuleFibre.withModule · (n + 1)) hO
  obtain ⟨e, he⟩ := exists_fibre_iso_of_isPullback sM
    (s := nerveEquiv.symm (labelled (withModule ⟨FinPtd.of 0, Fin.elim0⟩ n) n))
    (v := nerveEquiv.symm (ModuleFibre.withModule (wholeObj.{u} n) (n + 1)))
    (ComposableArrows.ext₀ hO')
  obtain ⟨e', he'⟩ := exists_fibre_iso_of_isPullback sM
    (s := nerveEquiv.symm (labelled ⟨FinPtd.of 0, Fin.elim0⟩ n))
    (v := nerveEquiv.symm (moduleObject (n + 1))) (ComposableArrows.ext₀ rfl)
  obtain ⟨c, hc⟩ := exists_fibre_iso_of_isPullback (IsPullback.of_hasPullback
    (representationFamily.proj X W) (nerveMap (relabel ⋙ PlainOperator.colours)))
    (s := nerveEquiv.symm (labelled (withModule ⟨FinPtd.of 0, Fin.elim0⟩ n) n))
    (v := nerveEquiv.symm (wholeObj.{u} n)) (ComposableArrows.ext₀ hO)
  have hrp : IsCoCartesianFibration (moduleColours hcol' ≫ p) := .of_isPullback sM hQ
  have hp : IsCoCartesianFibration p := .of_isPullback (.of_hasPullback _ _) hR
  have := hQ.1
  have := quasicategory_fibre Q (nerveEquiv.symm (moduleObject.{u + 1} (n + 1)))
  have := hrp.1
  have := quasicategory_of_innerFibration (moduleColours hcol' ≫ p)
  have : (mapHo e'.inv).IsEquivalence :=
    isEquivalence_hoFunctor_map (isEquivalence_of_isIso e'.inv)
  have := InfinityCat.SegalFibration.isEquivalence_fibreHoAt p (moduleColours hcol') hrp.1
    (nerveEquiv.symm (labelled ⟨FinPtd.of 0, Fin.elim0⟩ n))
  refine ⟨mapHo e'.inv ⋙ fibreHoAt p (moduleColours hcol') _,
    Functor.isEquivalence_trans (mapHo e'.inv) (fibreHoAt p (moduleColours hcol') _),
    fun {O g b} hg hb => ?_⟩
  have hge : (g ≫ e.inv) ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ _ =
      g ≫ (fibre _ _).ι := by
    rw [Category.assoc, ← he, e.inv_hom_id_assoc]
  have hJ : e'.inv ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ _ = (fibre _ _).ι := by
    rw [← he', e'.inv_hom_id_assoc]
  have h₁ : Carries (moduleColours hcol' ≫ p) (actOn ⟨FinPtd.of 0, Fin.elim0⟩ n) (g ≫ e.inv)
      (b ≫ e'.inv) :=
    .of_isPullback_of_heq sM hQ hO' rfl (map_actOn_heq n) hge (congrArg (b ≫ ·) hJ) hb
  have h₂ : Carries (moduleColours hcol' ≫ p)
      (toModuleAlone (labelled (withModule ⟨FinPtd.of 0, Fin.elim0⟩ n) n)) (g ≫ e.inv)
        e'.inv :=
    .of_isPullback_of_heq sM hQ hO' rfl (map_toModuleAlone_heq n) hge
      (hJ.trans (Category.id_comp _).symm) hg.2
  have hx : ((g ≫ e.inv) ≫ InfinityCat.fibreMap (moduleColours hcol') rfl _) ≫ c.hom =
      g ≫ coloursAt hcol _ := by
    refine (cancel_mono (fibre _ _).ι).1 ?_
    have hγ : moduleColours hcol' ≫ pullback.fst _ _ =
        pullback.fst _ _ ≫ pullback.fst _ _ ≫ colours := pullback.lift_fst _ _ _
    have h := congrArg (· ≫ colours) hge
    simp only [Category.assoc] at h ⊢
    rw [hc, coloursAt_ι, ← h, ← hγ]
    exact congrArg (g ≫ e.inv ≫ ·) (Straightening.fibreMap_ι_assoc _ rfl _ _)
  have hx' : P ≫ c.hom = fromSpreadSheaves X W n := by
    refine (cancel_mono (fibre _ _).ι).1 ?_
    rw [Category.assoc, hc]
    exact hP
  have hi : AreNaturallyEquivalent ((g ≫ e.inv) ≫ InfinityCat.fibreMap (moduleColours hcol') rfl _)
      (SSet.const (P.app _ O)) := by
    have h := hg.1.comp_right c.inv
    rw [← hx, ← hx'] at h
    rw [← SSet.const_comp]
    simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using h
  obtain ⟨j⟩ := nonempty_act_iso hp.1 hrp.1 hten ht hi h₂ h₁
  rw [mapHo_comp] at j
  exact ⟨j⟩

include hQ hP in
/-- **Invertible sheaves act by equivalences** on modules, if the structure sheaf keeps each module
and acts by a functor that preserves small colimits. -/
theorem isEquivalence_act_of_isUnit
    (hs : IsStableCategory (fibre Q (nerveEquiv.symm (moduleObject (n + 1))) : SSet.{u + 1}))
    (hc : IsCocomplete.{u} (fibre Q (nerveEquiv.symm (moduleObject (n + 1))) : SSet.{u + 1}))
    {g : (fibre Q (nerveEquiv.symm (moduleObject (n + 1))) : SSet.{u + 1}) ⟶
      fibre Q (nerveEquiv.symm (ModuleFibre.withModule (wholeObj.{u} n) (n + 1)))}
    {b : (fibre Q (nerveEquiv.symm (moduleObject (n + 1))) : SSet.{u + 1}) ⟶
      fibre Q (nerveEquiv.symm (moduleObject (n + 1)))}
    (hg : IsPair hcol (ModuleFibre.forgetColours (wholeObj n) (n + 1))
      (SSet.const (structureSheaf _) ≫ fromSpreadSheaves X W n) (𝟙 _) g)
    (hb : Carries Q (ModuleFibre.colourAction n id) g b) (hb' : SSet.PreservesSmallColimits.{u} b)
    (h : ∀ x, Nonempty ((mapHo b).obj x ≅ x))
    {O : (QCoh (spreadPrestack X W (Labels.{u} n)) : SSet.{u + 1}) _⦋0⦌}
    (hO : IsUnit (sheafClass O)) : (act hten (((mapHo P ⋙ fibreToFiber _ _) ⋙
      fibreWord (actOn ⟨FinPtd.of 0, Fin.elim0⟩ n) ht).obj (hoObj O))).IsEquivalence := by
  obtain ⟨μ, hμ⟩ := exists_act_structureSheaf_iso hten hP ht
  obtain ⟨Θ, _, hΘ⟩ := exists_act_sheaf_iso hQ hten hP ht
  obtain ⟨i⟩ := hΘ hg hb
  have := isEquivalence_of_preservesSmallColimits hs hc hb' h Θ i μ hμ
  obtain ⟨c, h₁⟩ := hO.exists_right_inv
  obtain ⟨O', rfl⟩ := exists_sheafClass_eq c
  obtain ⟨P₁⟩ := nonempty_wordProduct hP ht ((sheafClass_structureSheaf _).trans h₁.symm)
  obtain ⟨P₂⟩ := nonempty_wordProduct hP ht ((sheafClass_structureSheaf _).trans
    (h₁.symm.trans (mul_comm _ _)))
  exact isEquivalence_act_of_products hten P₁ P₂

end SatakeTheory

end
