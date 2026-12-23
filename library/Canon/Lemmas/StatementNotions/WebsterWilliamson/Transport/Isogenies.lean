import Canon.Lemmas.StatementNotions.WebsterWilliamson.Isogenies
import Mathlib.CategoryTheory.Equivalence

/-!
# Isogenies and properties of objects in equivalent categories

## Main results

* `WebsterWilliamson.isogenies_map_iff`: a fully faithful additive functor reflects isogenies.
* `WebsterWilliamson.ObjectProperty.map_inverseImage_of_iso`,
  `WebsterWilliamson.ObjectProperty.isEquivalence_lift`: corresponding properties of objects.
-/

open CategoryTheory MorphismProperty

namespace WebsterWilliamson

section

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D] {ℓ : ℕ}

/-- A fully faithful additive functor reflects isogenies. -/
theorem isogenies_map_iff (G : C ⥤ D) [G.Additive] [G.Full] [G.Faithful] {X Y : C} {f : X ⟶ Y} :
    isogenies D ℓ (G.map f) ↔ isogenies C ℓ f := by
  refine ⟨fun ⟨g, n, h₁, h₂⟩ ↦ ?_, isogenies_map G⟩
  obtain ⟨g, rfl⟩ := G.map_surjective g
  exact ⟨g, n, G.map_injective (by rw [G.map_comp, h₁, G.map_nsmul, G.map_id]),
    G.map_injective (by rw [G.map_comp, h₂, G.map_nsmul, G.map_id])⟩

end

variable {C D C' D' : Type*} [Category* C] [Category* D] [Category* C'] [Category* D']

/-- For functors `G` and `G'` between equivalent categories, an object is isomorphic to the image
under `G` of an object with a property if and only if the corresponding object is isomorphic to the
image under `G'` of an object with the corresponding property. -/
theorem ObjectProperty.map_inverseImage_of_iso {Φ : C ⥤ D} {Ψ : C' ⥤ D'} [Φ.EssSurj] [Ψ.Full]
    [Ψ.Faithful] {G : C ⥤ C'} {G' : D ⥤ D'} (e : G ⋙ Ψ ≅ Φ ⋙ G') (P : ObjectProperty D)
    [P.IsClosedUnderIsomorphisms] :
    (P.map G').inverseImage Ψ = (P.inverseImage Φ).map G := by
  ext X
  constructor
  · rintro ⟨Y, hY, ⟨i⟩⟩
    exact ⟨Φ.objPreimage Y, P.prop_of_iso (Φ.objObjPreimageIso Y).symm hY,
      ⟨Ψ.preimageIso (e.app _ ≪≫ G'.mapIso (Φ.objObjPreimageIso Y) ≪≫ i)⟩⟩
  · rintro ⟨Y, hY, ⟨i⟩⟩
    exact ⟨Φ.obj Y, hY, ⟨(e.app Y).symm ≪≫ Ψ.mapIso i⟩⟩

/-- An equivalence of categories induces an equivalence of full subcategories. -/
theorem ObjectProperty.isEquivalence_lift {P : ObjectProperty C} {P' : ObjectProperty D}
    [P'.IsClosedUnderIsomorphisms] (Φ : C ⥤ D) [Φ.IsEquivalence] (h : P'.inverseImage Φ = P)
    (h' : ∀ X, P' ((P.ι ⋙ Φ).obj X)) : (P'.lift (P.ι ⋙ Φ) h').IsEquivalence := by
  subst h
  let Φ' := P'.lift _ h'
  have : (Φ' ⋙ P'.ι).Full := inferInstanceAs ((P'.inverseImage Φ).ι ⋙ Φ).Full
  have : (Φ' ⋙ P'.ι).Faithful := inferInstanceAs ((P'.inverseImage Φ).ι ⋙ Φ).Faithful
  have : Φ'.Faithful := .of_comp Φ' P'.ι
  have : Φ'.Full := .of_comp_faithful Φ' P'.ι
  exact { essSurj := ⟨fun Y ↦ ⟨⟨Φ.objPreimage Y.obj, P'.prop_of_iso
    (Φ.objObjPreimageIso Y.obj).symm Y.property⟩, ⟨P'.isoMk (Φ.objObjPreimageIso Y.obj)⟩⟩⟩ }

end WebsterWilliamson
