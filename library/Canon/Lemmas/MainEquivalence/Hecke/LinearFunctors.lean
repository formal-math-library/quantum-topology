import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Functors that are linear over a monoidal category

A monoidal category with functors to two braided categories acts on both by tensor products.  Let a
functor between these take the products of one object to products.  Then it takes the product of
this object with a map from the unit to such a product.

## Main results

* `SatakeTheory.MainEquivalence.exists_map_eq_whiskerLeft`
-/

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal (ε)
open Functor.OplaxMonoidal (η)

namespace SatakeTheory.MainEquivalence

variable {Q B S E D : Type*} [Category* Q] [Category* B] [MonoidalCategory B] [Category* S]
  [Category* E] [MonoidalCategory E] [BraidedCategory E] [Category* D] [MonoidalCategory D]
  [BraidedCategory D] {M : Q ⥤ B} [M.IsEquivalence] {L : S ⥤ E} [L.Full] [L.Faithful] {p : B ⥤ E}
  [p.Monoidal] {q : B ⥤ D} [q.Monoidal] {G : S ⥤ D} {t : Q ⥤ S}

/-- **Linear functors and maps from the unit**: a functor that takes tensor products of an object to
tensor products takes the product of the object with a map from the unit to such a product. -/
theorem exists_map_eq_whiskerLeft {C C' : S} (i : M ⋙ p ⋙ tensorRight (L.obj C) ≅ t ⋙ L)
    (i' : M ⋙ q ⋙ tensorRight (G.obj C) ≅ t ⋙ G) {P : B} {v : 𝟙_ B ⟶ P} {A : E}
    (c : L.obj C ≅ A) (c' : L.obj C' ≅ A ⊗ p.obj P) {f : C ⟶ C'}
    (hf : L.map f ≫ c'.hom = c.hom ≫ (ρ_ A).inv ≫ A ◁ (ε p ≫ p.map v)) :
    ∃ (j : G.obj C ≅ G.obj C) (c'' : G.obj C' ≅ G.obj C ⊗ q.obj P),
      G.map f ≫ c''.hom = j.hom ≫ (ρ_ (G.obj C)).inv ≫ G.obj C ◁ (ε q ≫ q.map v) := by
  let o := M.objObjPreimageIso (𝟙_ B)
  let r := M.objObjPreimageIso P
  let v₀ := M.preimage (o.hom ≫ v ≫ r.inv)
  have hv₀ : M.map v₀ = o.hom ≫ v ≫ r.inv := M.map_preimage _
  let x : C ≅ t.obj (M.objPreimage (𝟙_ B)) := L.preimageIso ((λ_ (L.obj C)).symm ≪≫
    whiskerRightIso (Functor.Monoidal.εIso p ≪≫ p.mapIso o.symm) _ ≪≫ i.app _)
  let x' : C' ≅ t.obj (M.objPreimage P) := L.preimageIso (c' ≪≫ whiskerRightIso c.symm _ ≪≫
    β_ _ _ ≪≫ whiskerRightIso (p.mapIso r.symm) _ ≪≫ i.app _)
  have hx : f ≫ x'.hom = x.hom ≫ t.map v₀ := L.map_injective (by
    have h := i.hom.naturality v₀
    dsimp at h
    simp only [Functor.map_comp, x, x', Functor.preimageIso_hom, Functor.map_preimage]
    simp [← h, reassoc_of% hf, hv₀, ← whisker_exchange_assoc])
  refine ⟨G.mapIso x ≪≫ i'.symm.app _ ≪≫ whiskerRightIso (q.mapIso o ≪≫
    (Functor.Monoidal.εIso q).symm) _ ≪≫ λ_ _, G.mapIso x' ≪≫ i'.symm.app _ ≪≫
      whiskerRightIso (q.mapIso r) _ ≪≫ β_ _ _, ?_⟩
  have h := i'.inv.naturality v₀
  have hG := congrArg G.map hx
  have hb : η q ▷ G.obj C ≫ (λ_ (G.obj C)).hom ≫ (ρ_ (G.obj C)).inv ≫ G.obj C ◁ ε q =
      (β_ (q.obj (𝟙_ B)) (G.obj C)).hom := by
    rw [← braiding_tensorUnit_left_assoc, BraidedCategory.braiding_naturality_left_assoc,
      ← whiskerLeft_comp, Functor.Monoidal.η_ε, whiskerLeft_id, Category.comp_id]
  dsimp at h
  simp only [Functor.map_comp] at hG
  simp [reassoc_of% hG, reassoc_of% h, hv₀, reassoc_of% hb]

end SatakeTheory.MainEquivalence
