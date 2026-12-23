import Canon.Lemmas.MainEquivalence.DirectImage.Proofs.FunctionMaps
import Canon.Lemmas.MainEquivalence.DirectImage.UnitExchange

/-!
# Base change for pullbacks of functions

The direct image of the structure sheaf along an affine map is compatible with base change, and so
are its endomorphisms that pull functions back along an endomorphism of the source.

Main result: `SatakeTheory.MainEquivalence.exists_directImage_iso`.
-/

universe u

open CategoryTheory MonoidalCategory SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack
  LanglandsSpectral.RankOne

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {V P T W : Prestack k}

/-- **Base change for pullbacks of functions.** -/
theorem exists_directImage_iso {p : P ⟶ V} (hp : leftFibrations (Hom.points p))
    (ha : IsAffineMorphism (Hom.points p)) {S : ColoursQCoh hm P ⥤ ColoursQCoh hm V}
    (adj : pullbackColourMap hm p ⊣ S) {t : T ⟶ V} {a : W ⟶ P} {g : W ⟶ T} (w : a ≫ p = g ≫ t)
    (hsq : IsPullback (Hom.points a) (Hom.points g) (Hom.points p) (Hom.points t))
    {Γ : ColoursQCoh hm W ⥤ ColoursQCoh hm T} (adj' : pullbackColourMap hm g ⊣ Γ)
    {h : P ⟶ P} (hh : h ≫ p = p) {h' : W ⟶ W} (hh' : h' ≫ g = g) (ww : h' ≫ a = a ≫ h) :
    ∃ i : (pullbackColourMap hm t).obj (S.obj (𝟙_ _)) ≅ Γ.obj (𝟙_ _),
      (pullbackColourMap hm t).map (directImageMap adj adj h hh) ≫ i.hom =
        i.hom ≫ directImageMap adj' adj' h' hh' := by
  obtain ⟨e, he, hs, hE⟩ := exists_baseChangeSquare hm p hp ha t w hsq
  have := hE adj adj' (𝟙_ _)
  have hi : IsIso (adj.unitExchangeMap adj' e.hom) := IsIso.comp_isIso
  let β := (pullbackColourMapOfEq hm ww).inv ≫ (pullbackColourMapOfEq hm (Eq.refl (a ≫ h))).hom
  have hβ (X) : ∃ q, β.app X = eqToHom q := by
    obtain ⟨e₁, h₁⟩ := exists_pullbackColourMapOfEq_app hm ww X
    obtain ⟨e₂, h₂⟩ := exists_pullbackColourMapOfEq_app hm (Eq.refl (a ≫ h)) X
    refine ⟨e₁.symm.trans e₂, (cancel_epi ((pullbackColourMapOfEq hm ww).hom.app X)).1 ?_⟩
    refine ((pullbackColourMapOfEq hm ww).hom_inv_id_app_assoc X _).trans ?_
    rw [h₁, h₂, eqToHom_trans]
  have key := Adjunction.map_unitImageMap_comp_unitExchangeMap adj adj' e.hom β (hs _)
    (exists_pullbackColourMapOfEq_app hm hh _) (exists_pullbackColourMapOfEq_app hm hh' _) (hβ _)
  have k₁ : adj.unitImageMap adj (pullbackColourMapOfEq hm hh).hom = directImageMap adj adj h hh :=
    rfl
  have k₂ : adj'.unitImageMap adj' (pullbackColourMapOfEq hm hh').hom =
    directImageMap adj' adj' h' hh' := rfl
  rw [k₁, k₂] at key
  exact ⟨asIso (adj.unitExchangeMap adj' e.hom), key⟩

end SatakeTheory.MainEquivalence

end
