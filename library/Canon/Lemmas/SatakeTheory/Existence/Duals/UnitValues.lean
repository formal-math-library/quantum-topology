import Canon.Lemmas.SatakeTheory.Existence.Duals.DroppedUnits

/-!
# Dropping units depends on the value at the unit

The value at the unit of a functor of one label can be dropped after objects over colours of Hecke
kind as soon as this holds for another functor with the same value at the unit.

## Main results

* `SatakeTheory.OneLabelFunctor.KeepsUnits.of_iso`
-/

universe w v₁ u₁ v₂ u₂

open CategoryTheory MonoidalCategory InfinityCat LanglandsStatement FactorisationOperad
open LanglandsTheory.UnitAssociative (steps)

namespace SatakeTheory.OneLabelFunctor

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {𝒳 : Type u₂} [Category.{v₂} 𝒳]
  {P : 𝒳 ⥤ FactorisationOperad.{w}} {hP : HasTuples P} {F G : OneLabelFunctor C P}

/-- **Units can be dropped** as soon as they can for another functor with the same value at the
unit. -/
theorem KeepsUnits.of_iso (hG : G.KeepsUnits hP)
    (e : F.toFunctor.obj (𝟙_ C) ≅ G.toFunctor.obj (𝟙_ C)) (he : P.IsHomLift (𝟙 (steps 1)) e.hom) :
    F.KeepsUnits hP := fun c hc j => by
  obtain ⟨u, hu, hn⟩ := hG hc j
  have he' : P.IsStronglyCocartesian (𝟙 (steps 1)) e.hom := inferInstance
  have key (N : 𝒳) : ∃ t : F.add hP N (𝟙_ C) ⟶ G.add hP N (𝟙_ C),
      P.IsStronglyCocartesian (𝟙 (addStep (P.obj N))) t ∧
        t ≫ G.base hP N (𝟙_ C) = F.base hP N (𝟙_ C) ∧
          t ≫ G.added hP N (𝟙_ C) = F.added hP N (𝟙_ C) ≫ e.hom := by
    have h₁ := F.isStronglyCocartesian_base hP (A := N) (V := 𝟙_ C) rfl
    have h₂ := isStronglyCocartesian_comp
      (F.isStronglyCocartesian_added hP (A := N) (V := 𝟙_ C) rfl) he' (Category.comp_id _).symm
    have hp := G.isStronglyCocartesian_base hP (A := N) (V := 𝟙_ C) rfl
    have hq := G.isStronglyCocartesian_added hP (A := N) (V := 𝟙_ C) rfl
    rw [← Category.id_comp (forgetStep (P.obj N))] at h₁
    rw [← Category.id_comp (addedStep (P.obj N))] at h₂
    obtain ⟨t, ⟨ht, e₁, e₂⟩, -⟩ := hP.existsUnique_added hp hq h₁.toIsHomLift h₂.toIsHomLift
    exact ⟨t, hP.isStronglyCocartesian_added hp hq ht (e₁ ▸ h₁) (e₂ ▸ h₂), e₁, e₂⟩
  choose t ht h₁ h₂ using key
  refine ⟨fun N hN => t N ≫ u N hN, fun N hN => ?_, fun N M hN hM f hf => ?_⟩
  · exact isStronglyCocartesian_comp (hN ▸ ht N) (hu N hN) (Category.id_comp _).symm
  · rw [Category.assoc, ← hn N M hN hM f hf, ← Category.assoc, ← Category.assoc]
    congr 1
    refine add_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, h₁, addMap_base, addMap_base, reassoc_of% h₁]
    · rw [Category.assoc, Category.assoc, h₂, addMap_added, addMap_added_assoc,
        CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp,
        Category.comp_id, h₂]

end SatakeTheory.OneLabelFunctor
