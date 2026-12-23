/-
Extensions to ind-objects exist and are determined on representables, also with one entry fixed.
-/
import Canon.FoamCategories.Kirby.BandSum.ComplexColour
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.OtherColours

/-!
# Functors of ind-objects preserving filtered colimits in each variable

A functor of tuples extends to tuples of ind-objects, preserving filtered colimits in each
variable, and functors that preserve them are isomorphic as soon as their restrictions to tuples
of representables are, also with a fixed ind-object at one place.

## Main results

* `FoamCat.KirbyComplexes.exists_isIndExtension`: extensions exist.
* `FoamCat.KirbyComplexes.nonempty_iso_otherObjects`: with one entry fixed, isomorphisms on
  representables at the other places extend to all ind-objects there.
-/

noncomputable section

universe u u'

open CategoryTheory CategoryTheory.Limits

namespace FoamCat.KirbyComplexes

variable {C : Type u} [Category.{0} C] {D : Type u'} [Category.{0} D] {r : ℕ}

/-- An extension to ind-objects exists. -/
theorem exists_isIndExtension (Θ : (Fin r → C) ⥤ D) : ∃ Ψ, IsIndExtension Θ Ψ := by
  let hp := (Indization.piYoneda (Fin r) C).pointwiseLeftKanExtensionIsPointwiseLeftKanExtension
    (Θ ⋙ Ind.yoneda)
  have : IsIso ((Indization.piYoneda (Fin r) C).pointwiseLeftKanExtensionUnit (Θ ⋙ Ind.yoneda)) :=
    hp.isIso_hom
  exact ⟨_, preservesFilteredColimits_colourInsert hp,
    ⟨(asIso ((Indization.piYoneda (Fin r) C).pointwiseLeftKanExtensionUnit
      (Θ ⋙ Ind.yoneda))).symm⟩⟩

/-- Functors preserving filtered colimits in each variable are isomorphic if their restrictions
to tuples of representables are. -/
theorem nonempty_iso_of_piYoneda {Ψ Ψ' : (Fin r → Ind C) ⥤ Ind D}
    (hΨ : ∀ i Y, PreservesFilteredColimitsOfSize.{0, 0}
      (Prod.sectR Y (Ind C) ⋙ colourInsert i ⋙ Ψ))
    (hΨ' : ∀ i Y, PreservesFilteredColimitsOfSize.{0, 0}
      (Prod.sectR Y (Ind C) ⋙ colourInsert i ⋙ Ψ'))
    (t : Indization.piYoneda (Fin r) C ⋙ Ψ ≅ Indization.piYoneda (Fin r) C ⋙ Ψ') :
    Nonempty (Ψ ≅ Ψ') := by
  let K := Indization.piYoneda (Fin r) C
  have : Ψ.IsLeftKanExtension (L := K) (F := K ⋙ Ψ) (𝟙 _) :=
    (isPointwiseLeftKanExtensionOfPreserves Ψ hΨ).isLeftKanExtension
  have : Ψ'.IsLeftKanExtension (L := K) (F := K ⋙ Ψ') (𝟙 _) :=
    (isPointwiseLeftKanExtensionOfPreserves Ψ' hΨ').isLeftKanExtension
  exact ⟨Functor.leftKanExtensionUniqueOfIso Ψ (𝟙 _) t Ψ' (𝟙 _)⟩

variable {n : ℕ} (i : Fin (n + 1)) (ω : Ind C) {Ψ Ψ' : (Fin (n + 1) → Ind C) ⥤ Ind D}

/-- With a fixed ind-object at `i`, filtered colimits are preserved in each other variable. -/
theorem preserves_otherObjects
    (hΨ : ∀ i Y, PreservesFilteredColimitsOfSize.{0, 0}
      (Prod.sectR Y (Ind C) ⋙ colourInsert i ⋙ Ψ)) (j : Fin n)
    (Y : {l : Fin n // l ≠ j} → Ind C) :
    PreservesFilteredColimitsOfSize.{0, 0} (Prod.sectR Y _ ⋙ colourInsert j ⋙
      otherPlaces _ i ⋙ Prod.sectL _ ω ⋙ colourInsert i ⋙ Ψ) := by
  obtain ⟨Y', ⟨e⟩⟩ := exists_otherLine i ω j Y
  refine ⟨fun J _ _ => ?_⟩
  have := (hΨ (finSuccAboveEquiv i j).1 Y').preserves_filtered_colimits J
  exact preservesColimitsOfShape_of_natIso
    (F := Prod.sectR Y' _ ⋙ colourInsert (finSuccAboveEquiv i j).1 ⋙ Ψ)
    (Functor.isoWhiskerRight e Ψ).symm

/-- With a fixed ind-object at `i`, an isomorphism on representables at the other places extends
to all ind-objects there. -/
theorem nonempty_iso_otherObjects
    (hΨ : ∀ i Y, PreservesFilteredColimitsOfSize.{0, 0}
      (Prod.sectR Y (Ind C) ⋙ colourInsert i ⋙ Ψ))
    (hΨ' : ∀ i Y, PreservesFilteredColimitsOfSize.{0, 0}
      (Prod.sectR Y (Ind C) ⋙ colourInsert i ⋙ Ψ'))
    (e : Indization.piYoneda (Fin n) C ⋙ otherPlaces _ i ⋙ Prod.sectL _ ω ⋙ colourInsert i ⋙ Ψ ≅
      Indization.piYoneda (Fin n) C ⋙ otherPlaces _ i ⋙ Prod.sectL _ ω ⋙ colourInsert i ⋙ Ψ') :
    Nonempty (Prod.sectL ({l : Fin (n + 1) // l ≠ i} → Ind C) ω ⋙ colourInsert i ⋙ Ψ ≅
      Prod.sectL ({l : Fin (n + 1) // l ≠ i} → Ind C) ω ⋙ colourInsert i ⋙ Ψ') := by
  let E (Ψ : (Fin (n + 1) → Ind C) ⥤ Ind D) :=
    Prod.sectL ({l : Fin (n + 1) // l ≠ i} → Ind C) ω ⋙ colourInsert i ⋙ Ψ
  obtain ⟨f⟩ := nonempty_iso_of_piYoneda (preserves_otherObjects i ω hΨ)
    (preserves_otherObjects i ω hΨ') e
  exact ⟨(Functor.leftUnitor _).symm ≪≫
    Functor.isoWhiskerRight (otherPlacesIso _ i).symm (E Ψ) ≪≫
    Functor.isoWhiskerLeft (fromOtherPlaces _ i) f ≪≫
    Functor.isoWhiskerRight (otherPlacesIso _ i) (E Ψ') ≪≫ Functor.leftUnitor _⟩

end FoamCat.KirbyComplexes

end
