/-
A fusion category is indecomposable as a monoidal category.
-/
import Canon.CategoryTheory.Monoidal.Fusion.Multi.Basic
import Canon.Lemmas.CategoryTheory.Monoidal.TransitiveIndecomposable
import Canon.TensorCat.Basic

/-!
# Fusion categories are indecomposable

* `TensorCat.IsFusion.isIndecomposable`: the only idempotent endomorphisms of the unit object of
  a fusion category are zero and the identity, so it is not a product of two nonzero monoidal
  categories.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

/-- A fusion category is indecomposable as a monoidal category. -/
theorem IsFusion.isIndecomposable (k : Type w) [Field k] (C : Type u) [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [IsFusion k C] :
    MonoidalCategory.IsIndecomposable C := by
  have : MonoidalPreadditive C := IsMultitensor.monoidalPreadditiveB (k := k)
  have hunit := IsFusion.unit_end (k := k) (C := C)
  have hne : 𝟙 (𝟙_ C) ≠ 0 := fun h => one_ne_zero (α := k) (hunit.1 (by
    rw [map_one, map_zero]; exact h))
  obtain ⟨ab, -⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  obtain ⟨z, hz⟩ : ∃ z : C, IsZero z := (Abelian.hasZeroObject (C := C)).zero
  refine ⟨⟨𝟙_ C, fun h => hne (h.eq_of_src _ _)⟩, fun C₁ C₂ _ _ _ _ ⟨E⟩ => ?_⟩
  let F : C ⥤ C₁ × C₂ := E.toEquivalence.functor
  have hFz : IsZero (F.obj z) := isZero_map_of_isEquivalence F hz
  have hz₁ := isZero_fst hFz
  have hz₂ := isZero_snd hFz
  have htens : ∀ Y : C, IsZero (F.obj z ⊗ F.obj Y) := fun Y =>
    IsZero.of_iso (isZero_map_of_isEquivalence F ((tensorRight Y).map_isZero hz))
      (Functor.Monoidal.μIso F z Y)
  have key₁ : IsZero (𝟙_ C₁) → ∀ X : C₁, IsZero X := fun h X =>
    let i := F.objObjPreimageIso (X, 𝟙_ C₂)
    IsZero.of_iso (isZero_fst (htens (F.objPreimage (X, 𝟙_ C₂))))
      ((λ_ X).symm ≪≫ (h.iso hz₁ ⊗ᵢ ((CategoryTheory.Prod.fst C₁ C₂).mapIso i).symm))
  have key₂ : IsZero (𝟙_ C₂) → ∀ X : C₂, IsZero X := fun h X =>
    let i := F.objObjPreimageIso (𝟙_ C₁, X)
    IsZero.of_iso (isZero_snd (htens (F.objPreimage (𝟙_ C₁, X))))
      ((λ_ X).symm ≪≫ (h.iso hz₂ ⊗ᵢ ((CategoryTheory.Prod.snd C₁ C₂).mapIso i).symm))
  let p : 𝟙_ (C₁ × C₂) ⟶ 𝟙_ (C₁ × C₂) := Prod.mkHom (𝟙 _) (hz₂.from_ _ ≫ hz₂.to_ _)
  let e : F.obj (𝟙_ C) ≅ 𝟙_ (C₁ × C₂) := (Functor.Monoidal.εIso F).symm
  obtain ⟨t, ht⟩ := F.map_surjective (e.hom ≫ p ≫ e.inv)
  have hp : e.inv ≫ F.map t ≫ e.hom = p := by
    rw [ht]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  have hpp : p ≫ p = p := Prod.ext (Category.id_comp _) (by
    change (hz₂.from_ _ ≫ hz₂.to_ _) ≫ hz₂.from_ _ ≫ hz₂.to_ _ = hz₂.from_ _ ≫ hz₂.to_ _
    rw [Category.assoc]
    exact congrArg _ (hz₂.eq_of_src _ _))
  obtain ⟨c, hc⟩ := hunit.2 t
  have hcc : IsIdempotentElem c := hunit.1 (by
    rw [map_mul, hc]
    refine F.map_injective ?_
    change F.map (t ≫ t) = _
    rw [F.map_comp, ht]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, reassoc_of% hpp])
  rcases IsIdempotentElem.iff_eq_zero_or_one.mp hcc with rfl | rfl
  · refine Or.inl (key₁ (isZero_of_comp_eq_id hz₁ (e.inv ≫ F.map (hz.from_ _)).1
      (F.map (hz.to_ _) ≫ e.hom).1 ?_))
    have h0 : F.map (hz.from_ _) ≫ F.map (hz.to_ _) = F.map t := by
      rw [← F.map_comp, ← hc, map_zero]
      exact congrArg F.map ((congrArg (_ ≫ ·) (hz.eq_of_src (hz.to_ (𝟙_ C)) 0)).trans comp_zero)
    have h1 : (e.inv ≫ F.map (hz.from_ _)) ≫ F.map (hz.to_ _) ≫ e.hom = p := by
      rw [Category.assoc, reassoc_of% h0, hp]
    exact congrArg (fun f => f.1) h1
  · refine Or.inr (key₂ (isZero_of_comp_eq_id hz₂ (hz₂.from_ _) (hz₂.to_ _) ?_))
    have h1 : p = 𝟙 _ := by
      rw [← hp, ← hc, map_one]
      change e.inv ≫ F.map (𝟙 _) ≫ e.hom = _
      rw [F.map_id, Category.id_comp, Iso.inv_hom_id]
    exact congrArg (fun f => f.2) h1

end TensorCat
