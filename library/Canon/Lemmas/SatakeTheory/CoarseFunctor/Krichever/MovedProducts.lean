import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.ColourMaps
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.MovedVectors

/-!
# Operations on moved vectors

A vector in the fibre of an object at a point can be moved to other spaces over the point.  This is
compatible with maps of the objects, with products of vectors and with pullbacks of the objects.

## Main results

* `SatakeTheory.CoarseFunctor.moveVector_map`: maps of objects.
* `SatakeTheory.CoarseFunctor.moveVector_vectorMul`: products of vectors.
* `SatakeTheory.CoarseFunctor.moveVector_comp`, `SatakeTheory.CoarseFunctor.moveVector_comp_inv`:
  pullbacks of objects.
-/

universe v₁ v₂ u₁ u₂

noncomputable section

namespace SatakeTheory.CoarseFunctor

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

variable {𝒮 : Type u₁} [Category.{v₁} 𝒮] {𝒜 : 𝒮 → Type u₂} [∀ A, Category.{v₂} (𝒜 A)]
  [∀ A, MonoidalCategory (𝒜 A)] [∀ A, SymmetricCategory (𝒜 A)] (F : TensorPullback 𝒜)
  {T A B Y : 𝒮} {a : T ⟶ A} {m : A ⟶ B} {n : T ⟶ B} {y : T ⟶ Y} {t : Y ⟶ B} (h : a ≫ m = n)
  (h' : y ≫ t = n) {K L : 𝒜 B}

theorem moveVector_eq_mapVector (u : 𝟙_ _ ⟶ (F.map m).obj K) : moveVector F h h' u =
    (mapVector (F.map a) u ≫ (F.comp h).hom.app K) ≫ (F.comp h').inv.app K := by
  simp [moveVector, mapVector]

/-- A moved vector, after a map of objects. -/
theorem moveVector_map (u : 𝟙_ _ ⟶ (F.map m).obj K) (f : K ⟶ L) :
    moveVector F h h' (u ≫ (F.map m).map f) =
      moveVector F h h' u ≫ (F.map y).map ((F.map t).map f) := by
  have h₁ := (F.comp h).hom.naturality f
  have h₂ := (F.comp h').inv.naturality f
  dsimp only [Functor.comp_map] at h₁ h₂
  simp only [moveVector, Functor.map_comp, Category.assoc]
  rw [reassoc_of% h₁, h₂]

/-- Products of moved vectors. -/
theorem moveVector_vectorMul (u : 𝟙_ _ ⟶ (F.map m).obj K) (v : 𝟙_ _ ⟶ (F.map m).obj L) :
    moveVector F h h' (vectorMul (F.map m) u v) =
      vectorMul (F.map y) (moveVector F h h' u) (moveVector F h h' v) ≫
        (F.map y).map (μ (F.map t) K L) := by
  have h₁ : NatTrans.IsMonoidal (F.comp h').inv := inferInstance
  have h₂ {M N : 𝒜 B} (a : 𝟙_ _ ⟶ (F.map t ⋙ F.map y).obj M)
      (b : 𝟙_ _ ⟶ (F.map t ⋙ F.map y).obj N) : vectorMul (F.map t ⋙ F.map y) a b =
        vectorMul (F.map y) a b ≫ (F.map y).map (μ (F.map t) M N) := by
    simp [vectorMul]
  rw [moveVector_eq_mapVector, moveVector_eq_mapVector, moveVector_eq_mapVector,
    ← vectorMul_mapVector, vectorMul_app, vectorMul_app]
  exact h₂ _ _

variable {h h'} {W : 𝒮}

/-- A vector of a pulled back object, moved. -/
theorem moveVector_comp {m' : A ⟶ W} {p : W ⟶ B} {n' : T ⟶ W} {t' : Y ⟶ W} (hm : m' ≫ p = m)
    (ht : t' ≫ p = t) (h₁ : a ≫ m' = n') (h₁' : y ≫ t' = n') (u : 𝟙_ _ ⟶ (F.map m).obj K) :
    moveVector F h₁ h₁' (u ≫ (F.comp hm).inv.app K) =
      moveVector F h h' u ≫ (F.map y).map ((F.comp ht).inv.app K) := by
  have hn : n' ≫ p = n := by rw [← h₁, Category.assoc, hm, h]
  have k₁ := F.comp_assoc h₁ hm h hn K
  have k₂ := F.comp_assoc h₁' ht h' hn K
  have k₁' : (F.map a).map ((F.comp hm).inv.app K) ≫ (F.comp h₁).hom.app ((F.map p).obj K) =
      (F.comp h).hom.app K ≫ (F.comp hn).inv.app K := by
    rw [← cancel_mono ((F.comp hn).hom.app K), Category.assoc, ← k₁, ← Functor.map_comp_assoc]
    simp
  have k₂' : (F.comp hn).inv.app K ≫ (F.comp h₁').inv.app ((F.map p).obj K) =
      (F.comp h').inv.app K ≫ (F.map y).map ((F.comp ht).inv.app K) := by
    rw [← cancel_mono ((F.comp h₁').hom.app ((F.map p).obj K)), Category.assoc,
      Iso.inv_hom_id_app, ← cancel_mono ((F.comp hn).hom.app K)]
    simp only [Category.assoc]
    rw [← k₂, ← Functor.map_comp_assoc]
    simp
  simp only [moveVector, Functor.map_comp, Category.assoc]
  rw [reassoc_of% k₁', k₂']

/-- A vector that is moved over another space. -/
theorem moveVector_comp_inv {y₁ : T ⟶ W} {y₂ : W ⟶ Y} {t' : W ⟶ B} (hy : y₁ ≫ y₂ = y)
    (ht : y₂ ≫ t = t') (h₁ : y₁ ≫ t' = n) (u : 𝟙_ _ ⟶ (F.map m).obj K) :
    moveVector F h h' u ≫ (F.comp hy).inv.app ((F.map t).obj K) =
      moveVector F h h₁ u ≫ (F.map y₁).map ((F.comp ht).inv.app K) := by
  have k := F.comp_assoc hy ht h₁ h' K
  have k' : (F.comp h').inv.app K ≫ (F.comp hy).inv.app ((F.map t).obj K) =
      (F.comp h₁).inv.app K ≫ (F.map y₁).map ((F.comp ht).inv.app K) := by
    rw [← cancel_mono ((F.comp hy).hom.app ((F.map t).obj K)), Category.assoc,
      Iso.inv_hom_id_app, ← cancel_mono ((F.comp h').hom.app K)]
    simp only [Category.assoc]
    rw [← k, ← Functor.map_comp_assoc]
    simp
  simp only [moveVector, Category.assoc]
  rw [k']

end SatakeTheory.CoarseFunctor

end
