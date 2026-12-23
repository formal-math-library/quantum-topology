import Canon.Lemmas.MainEquivalence.Deformations.ImageTriangle
import Canon.Lemmas.MainEquivalence.Deformations.Obstruction
import Canon.Lemmas.MainEquivalence.Deformations.ShiftedFunctionals

/-!
# Direct images of the unit

Let inverse image have a section up to equivalence, and let the endomorphisms of the direct image of
the unit be determined by maps from the unit.  Then these endomorphisms are direct images, and maps
to tensor products with the direct image are maps of inverse images, through one functional.

## Main results

* `SatakeTheory.MainEquivalence.exists_map_eq_of_hom_unit`: endomorphisms.
* `SatakeTheory.MainEquivalence.exists_bijective_functionalOf`: the functional.
-/

open CategoryTheory Category MonoidalCategory
open Functor.LaxMonoidal (ε)
open Functor.OplaxMonoidal (η)

namespace SatakeTheory.MainEquivalence

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  {I : D ⥤ C} [I.Monoidal] {S : C ⥤ D} (adj : I ⊣ S)

section Endomorphisms

variable {M : Type*} [Category* M] [MonoidalCategory M] (J : M ⥤ D) [J.Monoidal] [(J ⋙ I).Full]
  (h : ∀ f g : S.obj (𝟙_ C) ⟶ S.obj (𝟙_ C), (∀ a : 𝟙_ D ⟶ _, a ≫ f = a ≫ g) → f = g)

include adj J h

/-- **Endomorphisms of the direct image of the unit** are direct images, if they are determined by
maps from the unit. -/
theorem exists_map_eq_of_hom_unit (f : S.obj (𝟙_ C) ⟶ S.obj (𝟙_ C)) : ∃ s, f = S.map s := by
  refine ⟨ε I ≫ (adj.homEquiv _ _).symm (adj.homEquiv (𝟙_ D) (𝟙_ C) (η I) ≫ f), h _ _ fun a => ?_⟩
  obtain ⟨ψ, rfl⟩ := exists_eq_comp_unit adj J a
  rw [assoc, assoc, ← adj.homEquiv_naturality_right]
  simp

/-- Maps between the direct images of shifts of the unit are direct images. -/
theorem exists_map_eq_of_hom_unit_shift [HasShift C ℤ] [HasShift D ℤ] [S.CommShift ℤ] {n : ℤ}
    {V W : C} (v : V ≅ (𝟙_ C)⟦n⟧) (w : W ≅ (𝟙_ C)⟦n⟧) (f : S.obj V ⟶ S.obj W) :
    ∃ s, f = S.map s := by
  obtain ⟨g, hg⟩ := (shiftFunctor D n).map_surjective ((S.commShiftIso n).inv.app _ ≫
    S.map v.inv ≫ f ≫ S.map w.hom ≫ (S.commShiftIso n).hom.app _)
  obtain ⟨s, rfl⟩ := exists_map_eq_of_hom_unit adj J h g
  refine ⟨v.hom ≫ s⟦n⟧' ≫ w.inv, ?_⟩
  have h₁ : S.map ((shiftFunctor C n).map s) ≫ (S.commShiftIso n).hom.app _ =
      (S.commShiftIso n).hom.app _ ≫ (S.map s)⟦n⟧' := (S.commShiftIso n).hom.naturality s
  rw [← cancel_epi (S.mapIso v).inv, ← cancel_epi ((S.commShiftIso n).inv.app _),
    ← cancel_mono (S.mapIso w).hom, ← cancel_mono ((S.commShiftIso n).hom.app _)]
  simp only [assoc, Functor.mapIso_inv, Functor.mapIso_hom, ← hg, ← S.map_comp_assoc,
    Iso.inv_hom_id_assoc, Iso.inv_hom_id, comp_id, h₁, Iso.inv_hom_id_app_assoc]

end Endomorphisms

/-- **The functional of a direct image.** -/
theorem exists_bijective_functionalOf [∀ W, IsIso (adj.projectionMap W (𝟙_ C))]
    (hS : ∀ f : S.obj (𝟙_ C) ⟶ S.obj (𝟙_ C), ∃ s, f = S.map s) {C' : Type*} [Category* C']
    [MonoidalCategory C'] (G : C ⥤ C') [G.Monoidal] [G.Full] [G.Faithful] {K : D}
    (b : K ≅ S.obj (𝟙_ C)) : ∃ κ : (I ⋙ G).obj K ⟶ 𝟙_ C',
      (∀ M W, Function.Bijective (functionalOf (I ⋙ G) κ (M := M) (W := W))) ∧
        ∀ f : (I ⋙ G).obj K ⟶ 𝟙_ C', ∃ s, f = κ ≫ s := by
  refine ⟨G.map (I.map b.hom ≫ adj.counit.app _) ≫ η G, fun M W => ?_, fun f => ?_⟩
  · have h₁ : functionalOf (I ⋙ G) (M := M) (W := W)
        (G.map (I.map b.hom ≫ adj.counit.app _) ≫ η G) =
          fun t => G.map (descend adj (t ≫ W ◁ b.hom) ≫ (ρ_ _).hom) := by
      funext t
      rw [← map_functionalOf]
      simp [functionalOf, descend]
    rw [h₁]
    exact Function.Bijective.comp (g := G.map) ⟨G.map_injective, G.map_surjective⟩
      ((ρ_ _).homToEquiv.bijective.comp ((descend_bijective adj M W _).comp
        (whiskerLeftIso W b).homToEquiv.bijective))
  · obtain ⟨g, hg⟩ := G.map_surjective (f ≫ ε G)
    obtain ⟨s, hs⟩ := hS (b.inv ≫ adj.homEquiv _ _ g)
    refine ⟨ε G ≫ G.map s ≫ η G, ?_⟩
    have h₁ : g = (I.map b.hom ≫ adj.counit.app _) ≫ s := by
      have h₂ : I.map (b.hom ≫ S.map s) ≫ adj.counit.app _ =
          I.map b.hom ≫ adj.counit.app _ ≫ s := by simp
      rw [assoc, ← h₂, ← hs, b.hom_inv_id_assoc]
      simp [adj.homEquiv_unit]
    rw [← cancel_mono (ε G), ← hg, h₁]
    simp

end SatakeTheory.MainEquivalence
