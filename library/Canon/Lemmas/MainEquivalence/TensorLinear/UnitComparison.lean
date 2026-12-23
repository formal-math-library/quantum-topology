import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# Functors that keep tensor products

A functor between monoidal categories with natural and associative isomorphisms for the tensor
products is monoidal if the tensor products with the value at the unit are equivalences: the
comparison of the units is determined by the others.

See more: Kock, *Elementary remarks on units in monoidal categories*.

## Main results

* `SatakeTheory.MainEquivalence.exists_coreMonoidal`: the monoidal structure.
-/

open CategoryTheory MonoidalCategory

namespace SatakeTheory.MainEquivalence

variable {C D : Type*} [Category* C] [MonoidalCategory C] [Category* D] [MonoidalCategory D]

/-- **A functor that keeps tensor products is monoidal**, if the value at the unit is invertible. -/
theorem exists_coreMonoidal (F : C ⥤ D) (m : ∀ X Y, F.obj X ⊗ F.obj Y ≅ F.obj (X ⊗ Y))
    (hl : ∀ {X Y} (f : X ⟶ Y) (Z), F.map f ▷ F.obj Z ≫ (m Y Z).hom = (m X Z).hom ≫ F.map (f ▷ Z))
    (hr : ∀ {X Y} (Z) (f : X ⟶ Y), F.obj Z ◁ F.map f ≫ (m Z Y).hom = (m Z X).hom ≫ F.map (Z ◁ f))
    (ha : ∀ X Y Z, (m X Y).hom ▷ F.obj Z ≫ (m (X ⊗ Y) Z).hom ≫ F.map (α_ X Y Z).hom =
      (α_ _ _ _).hom ≫ F.obj X ◁ (m Y Z).hom ≫ (m X (Y ⊗ Z)).hom)
    [(tensorLeft (F.obj (𝟙_ C))).Full] [(tensorLeft (F.obj (𝟙_ C))).Faithful]
    [(tensorRight (F.obj (𝟙_ C))).Faithful] : ∃ M : F.CoreMonoidal, M.μIso = m := by
  let e := F.obj (𝟙_ C)
  let i : e ⊗ 𝟙_ D ≅ e ⊗ e := ρ_ e ≪≫ F.mapIso (λ_ (𝟙_ C)).symm ≪≫ (m _ _).symm
  let u : 𝟙_ D ≅ e := (tensorLeft e).preimageIso i
  have hu : e ◁ u.hom ≫ (m _ _).hom ≫ F.map (ρ_ (𝟙_ C)).hom = (ρ_ e).hom := by
    have : e ◁ u.hom = i.hom := (tensorLeft e).map_preimage i.hom
    rw [this, ← unitors_equal]
    simp only [i, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc,
      Iso.inv_hom_id_assoc, Iso.map_inv_hom_id]
    exact Category.comp_id _
  have h₁ (X : C) : (λ_ (F.obj X)).hom = u.hom ▷ F.obj X ≫ (m _ X).hom ≫ F.map (λ_ X).hom := by
    refine (tensorLeft e).map_injective ((cancel_mono (m (𝟙_ C) X).hom).1 ?_)
    change e ◁ (λ_ _).hom ≫ _ = e ◁ (u.hom ▷ F.obj X ≫ (m _ X).hom ≫ F.map (λ_ X).hom) ≫ _
    have h : e ◁ (m (𝟙_ C) X).hom ≫ (m (𝟙_ C) (𝟙_ C ⊗ X)).hom = (α_ _ _ _).inv ≫
        (m _ _).hom ▷ _ ≫ (m _ X).hom ≫ F.map (α_ _ _ _).hom := by
      rw [ha, Iso.inv_hom_id_assoc]
    rw [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      Category.assoc, hr, reassoc_of% h, ← F.map_comp, triangle, ← hl,
      associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc,
      ← comp_whiskerRight_assoc, Category.assoc, hu, triangle_assoc_comp_right_assoc]
  have h₂ (X : C) : (ρ_ (F.obj X)).hom = F.obj X ◁ u.hom ≫ (m X _).hom ≫ F.map (ρ_ X).hom := by
    refine (tensorRight e).map_injective ((cancel_mono (m X (𝟙_ C)).hom).1 ?_)
    change (ρ_ _).hom ▷ e ≫ _ = (F.obj X ◁ u.hom ≫ (m X _).hom ≫ F.map (ρ_ X).hom) ▷ e ≫ _
    have h := ha X (𝟙_ C) (𝟙_ C)
    rw [comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc, hl,
      ← triangle X (𝟙_ C), F.map_comp, reassoc_of% h, ← hr, associator_naturality_middle_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
      Category.assoc, ← h₁, triangle_assoc]
  exact ⟨⟨u, m, hl, hr, ha, h₁, h₂⟩, rfl⟩

end SatakeTheory.MainEquivalence
