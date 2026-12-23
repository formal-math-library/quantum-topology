import Canon.Lemmas.SatakeTheory.Existence.Duals.FullFunctor

/-!
# Dropping units depends on the value at the unit

Let a functor of one label have a value at the unit that can be dropped after the objects of a
class.  The same is true for each functor of one label whose value at the unit is isomorphic to it.

## Main results

* `SatakeTheory.OneLabelFunctor.exists_dropUnit_of_unitIso`: along one operation.
* `SatakeTheory.OneLabelFunctor.KeepsUnitsIn.of_unitIso`: units joined last.
-/

universe w v₁ u₁ v₂ u₂

open CategoryTheory MonoidalCategory InfinityCat LanglandsStatement FactorisationOperad
open LanglandsTheory.UnitAssociative (steps)

namespace SatakeTheory.OneLabelFunctor

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {𝒳 : Type u₂} [Category.{v₂} 𝒳]
  {P : 𝒳 ⥤ FactorisationOperad.{w}} {F G : OneLabelFunctor C P} {𝒬 : ObjectProperty 𝒳}
  {hP : HasTuples P}

/-- **Units can be dropped along an operation** if they can for a functor with an isomorphic value
at the unit. -/
theorem exists_dropUnit_of_unitIso {c : FactorisationColour.{w}}
    {a : addStep (single c) ⟶ single c}
    (h : ∃ u : ∀ N, P.obj N = single c → 𝒬 N → (F.add hP N (𝟙_ C) ⟶ N),
      (∀ N hN h, P.IsStronglyCocartesian a (u N hN h)) ∧
        ∀ N M hN hM h h' (f : N ⟶ M), P.IsHomLift (𝟙 (single c)) f →
          F.addMap hP f (𝟙 (𝟙_ C)) ≫ u M hM h' = u N hN h ≫ f)
    (e : F.toFunctor.obj (𝟙_ C) ≅ G.toFunctor.obj (𝟙_ C))
    (he : P.IsHomLift (𝟙 (steps 1)) e.hom) :
    ∃ u : ∀ N, P.obj N = single c → 𝒬 N → (G.add hP N (𝟙_ C) ⟶ N),
      (∀ N hN h, P.IsStronglyCocartesian a (u N hN h)) ∧
        ∀ N M hN hM h h' (f : N ⟶ M), P.IsHomLift (𝟙 (single c)) f →
          G.addMap hP f (𝟙 (𝟙_ C)) ≫ u M hM h' = u N hN h ≫ f := by
  obtain ⟨u, hu, hn⟩ := h
  have he' : P.IsStronglyCocartesian (𝟙 (steps 1)) e.inv :=
    have : P.IsHomLift (𝟙 (steps 1)) e.inv := IsHomLift.lift_id_inv P (steps 1) e
    inferInstance
  have key (N : 𝒳) : ∃ t : G.add hP N (𝟙_ C) ⟶ F.add hP N (𝟙_ C),
      P.IsStronglyCocartesian (𝟙 (addStep (P.obj N))) t ∧
        t ≫ F.base hP N (𝟙_ C) = G.base hP N (𝟙_ C) ∧
          t ≫ F.added hP N (𝟙_ C) = G.added hP N (𝟙_ C) ≫ e.inv := by
    have h₁ := G.isStronglyCocartesian_base hP (A := N) (V := 𝟙_ C) rfl
    have h₂ := isStronglyCocartesian_comp (G.isStronglyCocartesian_added hP (A := N) (V := 𝟙_ C)
      rfl) he' (Category.comp_id _).symm
    have hp := F.isStronglyCocartesian_base hP (A := N) (V := 𝟙_ C) rfl
    have hq := F.isStronglyCocartesian_added hP (A := N) (V := 𝟙_ C) rfl
    obtain ⟨t, ⟨ht, e₁, e₂⟩, -⟩ := hP.existsUnique_added hp hq (h := 𝟙 _)
      (isHomLift_congr h₁.toIsHomLift (Category.id_comp _).symm)
      (isHomLift_congr h₂.toIsHomLift (Category.id_comp _).symm)
    exact ⟨t, hP.isStronglyCocartesian_added hp hq ht (by rwa [e₁, Category.id_comp])
      (by rwa [e₂, Category.id_comp]), e₁, e₂⟩
  choose t ht h₁ h₂ using key
  refine ⟨fun N hN h => t N ≫ u N hN h, fun N hN h =>
    isStronglyCocartesian_comp (hN ▸ ht N) (hu N hN h) (Category.id_comp _).symm,
    fun N M hN hM h h' f hf => ?_⟩
  have h : G.addMap hP f (𝟙 (𝟙_ C)) ≫ t M = t N ≫ F.addMap hP f (𝟙 _) := by
    refine add_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, h₁, addMap_base, addMap_base, reassoc_of% h₁]
    · rw [Category.assoc, Category.assoc, h₂, addMap_added, ← Category.assoc, addMap_added,
        CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.comp_id,
        Category.comp_id, h₂]
  rw [reassoc_of% h, Category.assoc, hn N M hN hM _ _ f hf]

/-- **Units can be dropped** if they can for a functor with an isomorphic value at the unit. -/
theorem KeepsUnitsIn.of_unitIso (h : F.KeepsUnitsIn 𝒬 hP)
    (e : F.toFunctor.obj (𝟙_ C) ≅ G.toFunctor.obj (𝟙_ C))
    (he : P.IsHomLift (𝟙 (steps 1)) e.hom) : G.KeepsUnitsIn 𝒬 hP :=
  fun _ hc j => exists_dropUnit_of_unitIso (h hc j) e he

end SatakeTheory.OneLabelFunctor
