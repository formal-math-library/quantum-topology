import Canon.Lemmas.MainEquivalence.Reducible.MapsFromWords
import Mathlib.CategoryTheory.Monoidal.Category

/-!
# Maps from words as maps from objects

A functor `S` with a left adjoint `e` reads the objects of a category as sheaves, and words have
sheaves.  Let the maps from words to an object `T`, as maps from multiples of `e D`, be maps from
the products of the sheaves of the words with `S (e D)` to `S T`.  Then they are maps from the
objects of the products of these sheaves with `D` to `T`.

## Main definitions

* `SatakeTheory.MainEquivalence.WordMaps.Map.comp`, `SatakeTheory.MainEquivalence.WordMaps.Map.comap`:
  composites and restrictions of natural maps.
* `SatakeTheory.MainEquivalence.WordMaps.Map.toObjects`: maps from words are maps from objects.

## Main results

* `SatakeTheory.MainEquivalence.map_homEquiv_eq`: readings of adjoint maps.
* `SatakeTheory.MainEquivalence.WordMaps.Map.exists_factor`: natural bijections can be inverted.
-/

open CategoryTheory Function MonoidalCategory

namespace SatakeTheory.MainEquivalence

section Adjunctions

variable {𝒞 𝒮 : Type*} [Category* 𝒞] [Category* 𝒮] {e : 𝒮 ⥤ 𝒞} {S : 𝒞 ⥤ 𝒮} {V V' : 𝒮 ⥤ 𝒮}
  {W W' : 𝒞 ⥤ 𝒞} (w : W ⋙ S ≅ S ⋙ V)

/-- An action and a left adjoint of the reading. -/
theorem unit_comp_map_inv (adj : e ⊣ S) (s : V ⋙ e ≅ e ⋙ W)
    (hs : ∀ Z, V.map (adj.unit.app Z) ≫ w.inv.app _ = adj.unit.app _ ≫ S.map (s.hom.app Z))
    {Z Z' : 𝒮} (m : V.obj Z ⟶ Z') : V.map (adj.unit.app Z) ≫ w.inv.app _ ≫
      S.map (s.inv.app Z ≫ e.map m) = m ≫ adj.unit.app Z' := by
  have h : adj.unit.app (V.obj Z) ≫ S.map (s.hom.app Z) ≫ S.map (s.inv.app Z ≫ e.map m) =
      m ≫ adj.unit.app Z' := by
    rw [← S.map_comp, Iso.hom_inv_id_app_assoc]
    exact (adj.unit.naturality m).symm
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hs Z)).trans
    ((Category.assoc _ _ _).trans h))

/-- The readings of adjoint maps are adjoint. -/
theorem map_homEquiv_eq (adjV : V ⊣ V') (adjW : W ⊣ W') (w' : W' ⋙ S ≅ S ⋙ V')
    (h : ∀ Y, S.map (adjW.unit.app Y) ≫ w'.hom.app (W.obj Y) =
      adjV.unit.app (S.obj Y) ≫ V'.map (w.inv.app Y)) {Y T : 𝒞} (g : W.obj Y ⟶ T) :
    S.map (adjW.homEquiv _ _ g) =
      adjV.homEquiv _ _ (w.inv.app Y ≫ S.map g) ≫ w'.inv.app T := by
  have h₁ := w'.hom.naturality g
  dsimp only [Functor.comp_map] at h₁
  refine (Iso.eq_comp_inv (w'.app T)).2 ?_
  rw [adjW.homEquiv_unit, adjV.homEquiv_unit, S.map_comp, Category.assoc, V'.map_comp]
  exact (congrArg (_ ≫ ·) h₁).trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (h Y)).trans (Category.assoc _ _ _)))

end Adjunctions

namespace WordMaps.Map

section General

variable {𝔚 𝒞 𝒩 : Type*} [Quiver 𝔚] [Category* 𝒞] [Category* 𝒩] {v : 𝔚 → 𝔚} {W' : 𝒞 ⥤ 𝒞}

/-- Composites of natural maps. -/
@[simps]
def comp {A B C : WordMaps 𝔚 v W'} (φ : A.Map B) (ψ : B.Map C) : A.Map C where
  app r := ψ.app (φ.app r)
  app_comp r f := by rw [φ.app_comp, ψ.app_comp]
  app_map i _ r := by rw [φ.app_map, ψ.app_map]
  app_step r := by rw [φ.app_step, ψ.app_step]

/-- Natural maps for the values of a functor. -/
@[simps]
def comap {Λ' : 𝒩 ⥤ 𝒩} {A B : WordMaps 𝔚 v Λ'} (φ : A.Map B) (J : 𝒞 ⥤ 𝒩)
    (τ : J ⋙ Λ' ⟶ W' ⋙ J) : (A.comap J τ).Map (B.comap J τ) where
  app r := φ.app r
  app_comp r _ := φ.app_comp r _
  app_map i _ r := φ.app_map i r
  app_step r := (φ.app_comp _ _).trans (congrArg (B.comp · _) (φ.app_step r))

/-- Natural maps factor through natural bijections. -/
theorem exists_factor {A B C : WordMaps 𝔚 v W'} (α : A.Map B)
    (hα : ∀ a T, Bijective (α.app (a := a) (T := T))) (β : A.Map C) :
    ∃ ρ : B.Map C, ∀ {a : 𝔚} {T : 𝒞} (r : A.Hom a T), ρ.app (α.app r) = β.app r := by
  let e (a : 𝔚) (T : 𝒞) : A.Hom a T ≃ B.Hom a T := .ofBijective _ (hα a T)
  have he {a : 𝔚} {T : 𝒞} {P : B.Hom a T → Prop} (h : ∀ r, P (α.app r)) (r : B.Hom a T) : P r :=
    (e a T).apply_symm_apply r ▸ h _
  have hs {a : 𝔚} {T : 𝒞} (r : A.Hom a T) : (e a T).symm (α.app r) = r :=
    (e a T).symm_apply_apply r
  refine ⟨⟨fun {a T} r => β.app ((e a T).symm r), fun {a T T'} => ?_, fun {a b} i {T} => ?_,
    fun {a T} => ?_⟩, fun r => congrArg _ (hs r)⟩
  · exact he fun r f => by rw [← α.app_comp, hs, hs, β.app_comp]
  · exact he fun r => by rw [← α.app_map, hs, hs, β.app_map]
  · exact he fun r => by rw [← α.app_step, hs, hs, β.app_step]

end General

variable {𝔚 𝒞 𝒮 : Type*} [Quiver 𝔚] [Category* 𝒞] [Category* 𝒮] [MonoidalCategory 𝒮] {e : 𝒮 ⥤ 𝒞}
  {S : 𝒞 ⥤ 𝒮} (adj : e ⊣ S) {K : 𝔚 ⥤q 𝒮} {D : 𝒮}
  -- products with `V`
  {v : 𝔚 → 𝔚} {V : 𝒮} {V' : 𝒮 ⥤ 𝒮} {adjV : tensorLeft V ⊣ V'} {W W' : 𝒞 ⥤ 𝒞} {adjW : W ⊣ W'}
  {w : W ⋙ S ≅ S ⋙ tensorLeft V} {σ : S ⋙ V' ⟶ W' ⋙ S}
  (hσ : ∀ {Y T : 𝒞} (g : W.obj Y ⟶ T), S.map (adjW.homEquiv _ _ g) =
    adjV.homEquiv _ _ (w.inv.app Y ≫ S.map g) ≫ σ.app T)
  {τ : ∀ a, V ⊗ K.obj a ⟶ K.obj (v a)}
  {μ : ∀ a, W.obj (e.obj (K.obj a ⊗ D)) ⟶ e.obj (K.obj (v a) ⊗ D)}
  (hμ : ∀ a, V ◁ adj.unit.app (K.obj a ⊗ D) ≫ w.inv.app _ ≫ S.map (μ a) =
    (α_ _ _ _).inv ≫ τ a ▷ D ≫ adj.unit.app (K.obj (v a) ⊗ D))
  -- the maps from words
  {A : WordMaps 𝔚 v W'} (φ : A.Map ((ofSheaves (𝟭 𝒮) (K ⋙q
    (tensorRight (S.obj (e.obj D))).toPrefunctor) adjV
      fun _ => (α_ _ _ _).inv ≫ τ _ ▷ _).comap S σ))

/-- **Maps from words are maps from objects.** -/
def toObjects : A.Map (ofSheaves e (K ⋙q (tensorRight D).toPrefunctor) adjW μ) where
  app {a T} r := (adj.homEquiv _ _).symm (K.obj a ◁ adj.unit.app D ≫ φ.app r)
  app_comp {a T T'} r f := by
    rw [φ.app_comp]
    exact (congrArg _ (Category.assoc _ _ _).symm).trans (adj.homEquiv_naturality_right_symm _ _)
  app_map {a b} i T r := by
    rw [φ.app_map]
    exact (congrArg _ (whisker_exchange_assoc (K.map i) (adj.unit.app D) (φ.app r))).trans
      (adj.homEquiv_naturality_left_symm _ _)
  app_step {a T} r := by
    let η (B : 𝒮) : B ⟶ S.obj (e.obj B) := adj.unit.app B
    let t : K.obj (v a) ⊗ S.obj (e.obj D) ⟶ S.obj T := φ.app r
    let g : e.obj (K.obj (v a) ⊗ D) ⟶ T := (adj.homEquiv _ _).symm (K.obj (v a) ◁ η D ≫ t)
    have hg : η (K.obj (v a) ⊗ D) ≫ S.map g = K.obj (v a) ◁ η D ≫ t :=
      (adj.homEquiv_unit ..).symm.trans ((adj.homEquiv _ _).apply_symm_apply _)
    have hV {B B' : 𝒮} (f : B ⟶ B') (g : V ⊗ B' ⟶ S.obj T) :
        f ≫ adjV.homEquiv _ _ g ≫ σ.app T = adjV.homEquiv _ _ (V ◁ f ≫ g) ≫ σ.app T := by
      rw [← Category.assoc, ← adjV.homEquiv_naturality_left]
      rfl
    have h : K.obj a ◁ η D ≫ adjV.homEquiv _ _ (((α_ _ _ _).inv ≫ τ a ▷ _) ≫ t) ≫ σ.app T =
        η (K.obj a ⊗ D) ≫ S.map (adjW.homEquiv _ _ (μ a ≫ g)) := by
      rw [hσ, hV, hV, S.map_comp, reassoc_of% hμ, hg, Category.assoc,
        associator_inv_naturality_right_assoc, whisker_exchange_assoc]
    exact (Equiv.symm_apply_eq _).2 ((congrArg (K.obj a ◁ η D ≫ ·) (φ.app_step r)).trans
      (h.trans (adj.homEquiv_unit ..).symm))

end WordMaps.Map

end SatakeTheory.MainEquivalence
