import Canon.Lemmas.LanglandsTheory.HalfTwist.TrivialisedSheaves
import Canon.Lemmas.LanglandsTheory.Tori.Proofs.Untwist
import Canon.Lemmas.SatakeTheory.Existence.Signs.Proofs.SignedCrystals
import Canon.Lemmas.SatakeTheory.Existence.Signs.SectionMaps
import Canon.Lemmas.SatakeTheory.LocalHecke.Proofs.NegatedColimits
import Canon.Lemmas.SatakeTheory.ModuleFibre.Proofs.NegatedPullback
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.CrystalWindow

/-!
# Crystals negated by an involution are crystals on a double cover

Let an involution act on the points of a prestack in groupoids, as the sign of a square root does.
Pullback to the elements of a double cover is an equivalence from the crystals that the involution
negates to all crystals there.  So half-twisted crystals are crystals where square roots have a
natural choice up to sign.

## Main results

* `SatakeTheory.isEquivalence_negatedPullback`: restriction of equivalences to negated crystals.
* `SatakeTheory.isEquivalence_negatedSheaves_withoutSigns`: negated crystals on points with signs.
* `SatakeTheory.IsDoubleCover.isEquivalence_negatedSheaves`,
  `SatakeTheory.IsDoubleCover.isEquivalence_negatedCrystals`: crystals on a double cover.
* `SatakeTheory.isEquivalence_negatedSheaves_section`,
  `SatakeTheory.isEquivalence_negatedCrystals_section`: the case of a section, whose target has the
  same crystals.
-/

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack InfinityCat SSet Simplicial
open LanglandsStatement LanglandsTheory

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k]

/-- A functor that is an equivalence on a full part is one on that part of the homotopy
category. -/
theorem isEquivalence_ι_comp_hoFunctor_map {X Y : SSet.{u}} [Quasicategory X] {P : Set (X _⦋0⦌)}
    {F : X ⟶ Y} (h : InfinityCat.IsEquivalence ((InfinityCat.fullSubcomplex X P).ι ≫ F))
    {R : ObjectProperty (hoFunctor.obj X)} (hR : ∀ x, R (hoObj x) ↔ x ∈ P) :
    (R.ι ⋙ (hoFunctor.map F).toFunctor).IsEquivalence := by
  have : Quasicategory (InfinityCat.fullSubcomplex X P : SSet.{u}) :=
    InfinityCat.quasicategory_fullSubcomplex _
  let I := (hoFunctor.map (InfinityCat.fullSubcomplex X P).ι).toFunctor
  have : I.Full := full_mapHomotopyCategory_ι _
  have : I.Faithful := faithful_mapHomotopyCategory_ι _
  let J := R.lift I fun a => by
    obtain ⟨⟨⟨x, hx⟩⟩⟩ := a
    exact (hR x).2 ((vertex_mem_fullSubcomplex_iff _).1 hx)
  have : J.EssSurj := ⟨fun ⟨y, hy⟩ => by
    obtain ⟨x, rfl⟩ := Truncated.HomotopyCategory.mk_surjective y
    exact ⟨hoObj (X := (InfinityCat.fullSubcomplex X P : SSet.{u}))
      ⟨x, (vertex_mem_fullSubcomplex_iff _).2 ((hR x).1 hy)⟩, ⟨Iso.refl _⟩⟩⟩
  have : J.IsEquivalence := { }
  have hJ : (hoFunctor.map ((InfinityCat.fullSubcomplex X P).ι ≫ F)).toFunctor =
      J ⋙ R.ι ⋙ (hoFunctor.map F).toFunctor :=
    congrArg Cat.Hom.toFunctor (hoFunctor.map_comp _ _)
  have : (J ⋙ R.ι ⋙ (hoFunctor.map F).toFunctor).IsEquivalence :=
    hJ ▸ isEquivalence_hoFunctor_map h
  exact CategoryTheory.Functor.isEquivalence_of_comp_left J _

section

variable {A B : ClassicalPrestack k} {F : A.toBasedCategory ⥤ᵇ B.toBasedCategory}

/-- Crystals negated by an involution are closed under equivalences. -/
theorem isNegatedBy_of_isInvertibleEdge {β : A.baseCenter} (hβ : β * β = 1)
    {M N : (Prestack.QCoh A.deRham : SSet.{u + 1}) _⦋0⦌} (g : Edge M N) (hg : IsInvertibleEdge g)
    (hN : ∀ e ∈ automorphismLoops β.1.app, Prestack.IsNegatedBy A.deRham N e) :
    ∀ e ∈ automorphismLoops β.1.app, Prestack.IsNegatedBy A.deRham M e := by
  have hS := Prestack.isStableCategory_qcoh A.deRham
  have := hS.quasicategory
  let _ := hoPreadditive hS
  have : IsIso (edgeHoClass g) :=
    (isInvertibleEdge_iff_isIso_homMk g).1 ((isInvertibleEdge_iff_edge g).1 hg)
  refine (hoCentre_app_eq_neg_iff A β hβ M).1 ((cancel_mono (edgeHoClass g)).1 ?_)
  refine ((A.hoCentre β).naturality (edgeHoClass g)).symm.trans ?_
  refine (congrArg (edgeHoClass g ≫ ·) ((hoCentre_app_eq_neg_iff A β hβ N).2 hN)).trans ?_
  simp

/-- **Pullback of negated crystals is an equivalence** when pullback of crystals is. -/
theorem isEquivalence_negatedPullback (hF : InfinityCat.IsEquivalence (dmodPullback F))
    {γ : B.baseCenter} (hγ : γ * γ = 1) {δ : A.baseCenter} (hδ : δ * δ = 1)
    (h : ∀ P, F.map (δ.1.app P) = γ.1.app (F.obj P)) :
    InfinityCat.IsEquivalence (LocalHecke.negatedPullback F h) :=
  hF.fullMap (P := {N | ∀ e ∈ automorphismLoops γ.1.app, Prestack.IsNegatedBy B.deRham N e})
    (Q := {N | ∀ e ∈ automorphismLoops δ.1.app, Prestack.IsNegatedBy A.deRham N e})
    (Set.ext fun N => (ModuleFibre.isNegatedBy_dmodPullback_iff hF δ γ hδ hγ h N).symm)
    fun _ _ g hg hN => isNegatedBy_of_isInvertibleEdge hδ g hg hN

end

variable (C : ClassicalPrestack k)

/-- Minus one of the points with signs. -/
def signedCentre : (signedPoints C).baseCenter :=
  ⟨(signedNeg C).toNatTrans, fun a => C.p.map_id a.1⟩

omit [CharZero k] in
theorem signedCentre_mul_self : signedCentre C * signedCentre C = 1 :=
  Subtype.ext (NatTrans.ext (funext fun _ => Prod.ext (Category.id_comp _) (ULift.ext _ _ rfl)))

/-- **Negated crystals on the points with signs are crystals on the points.** -/
theorem isEquivalence_negatedSheaves_withoutSigns :
    InfinityCat.IsEquivalence ((Prestack.negatedSheaves (signedPoints C).deRham
      (automorphismLoops (signedCentre C).1.app)).ι ≫ dmodPullback (withoutSigns C)) := by
  let e := StackLine.Iso.refl (StackLine.trivial C)
  have h := isEquivalence_negatedPullback (isEquivalence_pullback_signedToGerbe e)
    (gerbeCentre_mul_self _) (signedCentre_mul_self C) (signedToGerbe_map_signedNeg e)
  refine h.of_comp_left ?_
  have h' := isEquivalence_halfTwisted_sqrtSection e
  rw [dmodPullback_sqrtSection e] at h'
  exact h'

variable {C} {Q : ClassicalPrestack k} {β : Q.baseCenter} (hβ : β * β = 1)

namespace IsDoubleCover

variable {F : Q.obj ⥤ Type u} (hF : IsDoubleCover β F)

include hβ hF

/-- **Crystals negated by an involution are crystals on a double cover.** -/
theorem isEquivalence_negatedSheaves :
    InfinityCat.IsEquivalence ((Prestack.negatedSheaves Q.deRham (automorphismLoops β.1.app)).ι ≫
      dmodPullback (elementsProj Q F)) := by
  have h := isEquivalence_negatedPullback (hF.isEquivalence_dmodPullback_signedElements hβ) hβ
    (signedCentre_mul_self (elementsPrestack Q F)) fun a => Category.id_comp (β.1.app a.1.1)
  have hs : (elementsProj Q F).toFunctor =
      ((withoutSigns (elementsPrestack Q F)).comp (signedElements hβ F)).toFunctor :=
    CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ ψ => heq_of_eq (signed_one hβ ψ.1).symm
  rw [show dmodPullback (elementsProj Q F) =
      dmodPullback (signedElements hβ F) ≫ dmodPullback (withoutSigns (elementsPrestack Q F))
    from (congrArg Prestack.underlyingPullback (deRhamMap_eq_of_toFunctor_eq hs)).trans
      (dmodPullback_comp_eq _ _)]
  exact h.comp (isEquivalence_negatedSheaves_withoutSigns (elementsPrestack Q F))

/-- The same in homotopy categories. -/
theorem isEquivalence_negatedCrystals
    [Quasicategory (Prestack.QCoh Q.deRham : SSet.{u + 1})] :
    ((negatedCrystals (Q.hoCentre β)).ι ⋙ hoPullback (elementsProj Q F)).IsEquivalence :=
  let _ := preadditiveCrystals Q
  isEquivalence_ι_comp_hoFunctor_map (hF.isEquivalence_negatedSheaves hβ)
    fun F => hoCentre_app_eq_neg_iff Q β hβ F

end IsDoubleCover

variable {π : Q.toBasedCategory ⥤ᵇ C.toBasedCategory}
  {κ : C.toBasedCategory ⥤ᵇ Q.toBasedCategory} (η : κ.comp π ⟶ BasedFunctor.id C.toBasedCategory)
  (hF : IsDoubleCover β (sectionMaps η))

include hβ hF

/-- **Crystals negated by an involution are crystals below a section.** -/
theorem isEquivalence_negatedSheaves_section :
    InfinityCat.IsEquivalence ((Prestack.negatedSheaves Q.deRham (automorphismLoops β.1.app)).ι ≫
      dmodPullback κ) := by
  have h := isEquivalence_dmodPullback_of_clopen (sectionToElements η)
    (fun a b _ _ => bijective_map_sectionToElements η a b) fun _ _ =>
      ⟨1, fun _ => 1, CompleteOrthogonalIdempotents.unique_iff.2 rfl, fun _ b _ _ _ =>
        exists_sectionToElements η b⟩
  have hs : κ.toFunctor =
      ((sectionToElements η).comp (elementsProj Q (sectionMaps η))).toFunctor := rfl
  rw [show dmodPullback κ =
      dmodPullback (elementsProj Q (sectionMaps η)) ≫ dmodPullback (sectionToElements η)
    from (congrArg Prestack.underlyingPullback (deRhamMap_eq_of_toFunctor_eq hs)).trans
      (dmodPullback_comp_eq _ _)]
  exact (hF.isEquivalence_negatedSheaves hβ).comp h

/-- The same in homotopy categories. -/
theorem isEquivalence_negatedCrystals_section
    [Quasicategory (Prestack.QCoh Q.deRham : SSet.{u + 1})] :
    ((negatedCrystals (Q.hoCentre β)).ι ⋙ hoPullback κ).IsEquivalence :=
  let _ := preadditiveCrystals Q
  isEquivalence_ι_comp_hoFunctor_map (isEquivalence_negatedSheaves_section hβ η hF)
    fun F => hoCentre_app_eq_neg_iff Q β hβ F

end SatakeTheory

end
