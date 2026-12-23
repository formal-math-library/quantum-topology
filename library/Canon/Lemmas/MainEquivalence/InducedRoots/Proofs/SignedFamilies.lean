import Canon.Lemmas.SatakeTheory.CrystalMaps.Proofs.DescendedUnit
import Canon.Lemmas.SatakeTheory.Existence.Signs.Proofs.NegatedCrystals
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.PrestackWindow

/-!
# Families with signs

An involution acts on the points of a prestack.  So every family of points is one over the points
with signs, where minus one acts by the involution.  Crystals that the involutions of two prestacks
negate agree at two families when they agree on a double cover of the points with signs.

## Main definitions

* `SatakeTheory.MainEquivalence.signedFamily`: the family over the points with signs.
* `SatakeTheory.MainEquivalence.forgetSigns`: the points with signs, without their signs.

## Main results

* `SatakeTheory.MainEquivalence.nonempty_iso_of_elements`: agreement on a double cover.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry SSet LanglandsTheory
open DerivedGeometry.ClassicalPrestack (elementsProj)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] {Z Q : ClassicalPrestack k} {β : Q.baseCenter} (hβ : β * β = 1)
  (K : Z.toBasedCategory ⥤ᵇ Q.toBasedCategory)

/-- **A family with signs** as further maps. -/
def signedFamily : (signedPoints Z).toBasedCategory ⥤ᵇ Q.toBasedCategory where
  toFunctor :=
    { obj a := K.obj a.1
      map f := signed hβ (K.map f.1) (signOfHom f)
      map_id a := (congrArg (signed hβ · 1) (K.map_id a.1)).trans (signed_one hβ _)
      map_comp f g := (congrArg (signed hβ · _) (K.map_comp f.1 g.1)).trans
        (signed_comp_signed hβ _ _ (signOfHom f) (signOfHom g)).symm }
  w := Eq.trans (b := CategoryTheory.Prod.fst Z.obj (SingleObj (ULift.{u} ℤˣ)) ⋙
      K.toFunctor ⋙ Q.p)
    (CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ f =>
      heq_of_eq (map_p_signed hβ (K.map f.1) (signOfHom f)))
    (congrArg (CategoryTheory.Prod.fst Z.obj (SingleObj (ULift.{u} ℤˣ)) ⋙ ·) K.w)

variable (Z) in
/-- The points with signs, without their signs. -/
def forgetSigns : (signedPoints Z).toBasedCategory ⥤ᵇ Z.toBasedCategory where
  toFunctor := CategoryTheory.Prod.fst Z.obj (SingleObj (ULift.{u} ℤˣ))
  w := rfl

/-- Minus one of the points with signs acts by the involution. -/
theorem signedFamily_map_signedCentre (a : (signedPoints Z).obj) :
    (signedFamily hβ K).map ((signedCentre Z).1.app a) = β.1.app ((signedFamily hβ K).obj a) :=
  (congrArg (signed hβ · (-1)) (K.map_id a.1)).trans (Category.id_comp _)

/-- Without signs it is the given family. -/
theorem withoutSigns_comp_signedFamily : (withoutSigns Z).comp (signedFamily hβ K) = K := by
  have h : ((withoutSigns Z).comp (signedFamily hβ K)).toFunctor = K.toFunctor :=
    CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ f => heq_of_eq (signed_one hβ (K.map f))
  cases K
  exact (BasedFunctor.mk.injEq _ _ _ _).mpr h

attribute [local instance] preadditiveCrystals

/-- **Negated crystals that agree on a double cover agree.** -/
theorem nonempty_iso_of_elements [CharZero k] {Q' : ClassicalPrestack k} {β' : Q'.baseCenter}
    (hβ' : β' * β' = 1) (K' : Z.toBasedCategory ⥤ᵇ Q'.toBasedCategory)
    {F : (signedPoints Z).obj ⥤ Type u} (hF : IsDoubleCover (signedCentre Z) F)
    {𝒞 : Type*} [Category* 𝒞] {M : 𝒞 ⥤ HoCrystals Q} {M' : 𝒞 ⥤ HoCrystals Q'}
    (hM : ∀ c, negatedCrystals (Q.hoCentre β) (M.obj c))
    (hM' : ∀ c, negatedCrystals (Q'.hoCentre β') (M'.obj c))
    (i : M ⋙ hoPullback ((elementsProj _ F).comp (signedFamily hβ K)) ≅
      M' ⋙ hoPullback ((elementsProj _ F).comp (signedFamily hβ' K'))) :
    Nonempty (M ⋙ hoPullback K ≅ M' ⋙ hoPullback K') := by
  have := fun Y : Prestack k => Prestack.quasicategory_qcoh Y
  let N := negatedCrystals ((signedPoints Z).hoCentre (signedCentre Z))
  have := hF.isEquivalence_negatedCrystals (signedCentre_mul_self Z)
  let T := N.lift (M ⋙ hoPullback (signedFamily hβ K)) fun c =>
    negatedCrystals_hoPullback _ (signedFamily_map_signedCentre hβ K) (hM c)
  let T' := N.lift (M' ⋙ hoPullback (signedFamily hβ' K')) fun c =>
    negatedCrystals_hoPullback _ (signedFamily_map_signedCentre hβ' K') (hM' c)
  let E := N.ι ⋙ hoPullback (elementsProj (signedPoints Z) F)
  have h {P : ClassicalPrestack k} (G : (signedPoints Z).toBasedCategory ⥤ᵇ P.toBasedCategory) :
      hoPullback G ⋙ hoPullback (elementsProj (signedPoints Z) F) =
        hoPullback ((elementsProj _ F).comp G) := hoPullback_comp _ _
  have h' {P : ClassicalPrestack k} (G : (signedPoints Z).toBasedCategory ⥤ᵇ P.toBasedCategory)
      {L : Z.toBasedCategory ⥤ᵇ P.toBasedCategory} (e : (withoutSigns Z).comp G = L) :
      hoPullback G ⋙ hoPullback (withoutSigns Z) = hoPullback L :=
    (hoPullback_comp _ _).trans (congrArg hoPullback e)
  have j : T ⋙ E ≅ T' ⋙ E := Functor.isoWhiskerLeft M (eqToIso (h (signedFamily hβ K))) ≪≫ i ≪≫
    Functor.isoWhiskerLeft M' (eqToIso (h (signedFamily hβ' K')).symm)
  have j' := Functor.isoWhiskerRight (Functor.fullyFaithfulCancelRight E j) N.ι
  exact ⟨Functor.isoWhiskerLeft M (eqToIso (h' _ (withoutSigns_comp_signedFamily hβ K)).symm) ≪≫
    Functor.isoWhiskerRight j' (hoPullback (withoutSigns Z)) ≪≫
      Functor.isoWhiskerLeft M' (eqToIso (h' _ (withoutSigns_comp_signedFamily hβ' K')))⟩

end SatakeTheory.MainEquivalence

end
