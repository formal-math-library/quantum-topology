import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.FibreVectors
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.PullbackMaps

/-!
# Vectors moved along several maps

A vector in the fibre at a point may be pulled back to other spaces and then moved to a point again.
The result depends on the maps only through their composites.

## Main results

* `SatakeTheory.CoarseFunctor.mapVector_id`: pullback along the identity.
* `SatakeTheory.CoarseFunctor.moveVector_mapVector`: vectors that are pulled back and then moved.
-/

universe v₁ v₂ u₁ u₂

noncomputable section

namespace SatakeTheory.CoarseFunctor

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.Monoidal

variable {𝒮 : Type u₁} [Category.{v₁} 𝒮] {𝒜 : 𝒮 → Type u₂} [∀ A, Category.{v₂} (𝒜 A)]
  [∀ A, MonoidalCategory (𝒜 A)] [∀ A, SymmetricCategory (𝒜 A)] (F : TensorPullback 𝒜)

theorem ε_map_id (T : 𝒮) : ε (F.map (𝟙 T)) = (F.idIso (𝟙_ (𝒜 T))).hom := by
  refine (F.map (𝟙 T)).map_injective ?_
  have h := NatTrans.IsMonoidal.unit (τ := (F.comp (Category.id_comp (𝟙 T))).hom)
  rw [F.map_idIso_id, ← cancel_mono ((F.comp (Category.id_comp (𝟙 T))).hom.app _),
    Iso.inv_hom_id_app, ← cancel_epi (ε (F.map (𝟙 T)))]
  exact (Category.assoc _ _ _).symm.trans (h.trans (Category.comp_id _).symm)

variable {T A B P Y : 𝒮} {a : T ⟶ A} {m : A ⟶ B} {n : T ⟶ B} {y : T ⟶ Y} {t : Y ⟶ B} {O : 𝒜 B}

/-- Pullback along the identity keeps vectors. -/
theorem mapVector_id (hn : 𝟙 T ≫ n = n) (u : 𝟙_ (𝒜 T) ⟶ (F.map n).obj O) :
    mapVector (F.map (𝟙 T)) u ≫ (F.comp hn).hom.app O = u := by
  rw [mapVector, ε_map_id, F.idIso_naturality, Category.assoc, F.idIso_comp, Category.comp_id]

/-- **Vectors that are pulled back and then moved** to a point. -/
theorem moveVector_mapVector {c : A ⟶ P} {b : T ⟶ P} {l : P ⟶ B} (hb : a ≫ c = b) (hm : c ≫ l = m)
    (hn : b ≫ l = n) (h : a ≫ m = n) (h' : y ≫ t = n) (u : 𝟙_ (𝒜 P) ⟶ (F.map l).obj O) :
    moveVector F h h' (mapVector (F.map c) u ≫ (F.comp hm).hom.app O) =
      (mapVector (F.map b) u ≫ (F.comp hn).hom.app O) ≫ (F.comp h').inv.app O := by
  have h₁ := F.comp_assoc hb hm h hn O
  have h₂ := NatTrans.IsMonoidal.unit (τ := (F.comp hb).hom)
  have h₃ := (F.comp hb).hom.naturality u
  rw [comp_ε, Category.assoc] at h₂
  dsimp only [Functor.comp_map] at h₃
  have key : ε (F.map a) ≫ (F.map a).map (mapVector (F.map c) u ≫ (F.comp hm).hom.app O) ≫
      (F.comp h).hom.app O = mapVector (F.map b) u ≫ (F.comp hn).hom.app O := by
    rw [mapVector, mapVector, Functor.map_comp, Functor.map_comp]
    simp only [Category.assoc]
    rw [h₁, reassoc_of% h₃, reassoc_of% h₂]
  rw [moveVector, ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ _) ((Category.assoc _ _ _).trans key)

end SatakeTheory.CoarseFunctor

end
