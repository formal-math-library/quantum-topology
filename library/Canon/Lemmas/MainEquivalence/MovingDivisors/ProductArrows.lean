import Canon.Lemmas.CategoryTheory.UniversalArrowSquare
import Canon.Lemmas.MainEquivalence.Commutators.ZeroProducts
import Mathlib.CategoryTheory.ComposableArrows.Basic
import Mathlib.CategoryTheory.Monoidal.FunctorCategory

/-!
# Universal arrows from tensor products

A functor that is read on the sources of universal arrows vanishes on a map if it does so there.
The sources are tensor products with a fixed object; a map of the second factors acts on them.

## Main results

* `SatakeTheory.MainEquivalence.map_eq_zero_of_universalArrows`: functors read on sources.
* `SatakeTheory.MainEquivalence.map_eq_zero_of_products`: the case of tensor products.
-/

open CategoryTheory MonoidalCategory

namespace SatakeTheory.MainEquivalence

/-- Isomorphisms of functors with inverse images, at a map. -/
theorem nonempty_arrow_iso {J C D E : Type*} [Category* J] [Category* C] [Category* D] [Category* E]
    {K : J ⥤ D} {Q : J ⥤ C} {P : C ⥤ D} (θ : K ≅ Q ⋙ P) {R : D ⥤ E} {P' : C ⥤ E}
    (hP : P' = P ⋙ R) {a b : J} {r : a ⟶ b} {x y : C} {m : x ⟶ y}
    (hr : Nonempty (Arrow.mk (Q.map r) ≅ Arrow.mk m)) :
    Nonempty (Arrow.mk ((K ⋙ R).map r) ≅ Arrow.mk (P'.map m)) := by
  subst hP
  obtain ⟨i⟩ := hr
  let e : Arrow.mk (K.map r) ≅ Arrow.mk ((Q ⋙ P).map r) :=
    Arrow.isoMk (θ.app a) (θ.app b) (θ.hom.naturality r).symm
  exact ⟨R.mapArrow.mapIso (e ≪≫ P.mapArrow.mapIso i)⟩

section Tensor

variable {C D : Type*} [Category* C] [MonoidalCategory C] [Category* D] [MonoidalCategory D]
  (F : C ⥤ D) [F.Monoidal]

/-- Coefficients from the first factor of a tensor product can be moved there. -/
theorem exists_iso_tensorRight [BraidedCategory D] (A : C) {T : C} {B B' B₀ : D}
    (h : Nonempty (B' ≅ B ⊗ F.obj T)) (h₀ : Nonempty (B ≅ B₀)) :
    ∃ A', Nonempty (F.obj A ⊗ B' ≅ (F ⋙ tensorRight B₀).obj A') := by
  obtain ⟨i⟩ := h
  obtain ⟨i₀⟩ := h₀
  exact ⟨A ⊗ T, ⟨whiskerLeftIso _ (i ≪≫ β_ _ _) ≪≫ (α_ _ _ _).symm ≪≫
    (Functor.Monoidal.μIso F A T ⊗ᵢ i₀)⟩⟩

/-- A tensor product of maps vanishes under a monoidal functor if the second map does. -/
theorem map_tensorHom_eq_zero [Preadditive D] [MonoidalPreadditive D] {A A' B B' : C} (f : A ⟶ A')
    {g : B ⟶ B'} (h : F.map g = 0) : F.map (f ⊗ₘ g) = 0 := by
  rw [Functor.Monoidal.map_tensor, h, MonoidalPreadditive.tensor_zero, Limits.zero_comp,
    Limits.comp_zero]

end Tensor

/-- **Functors that are read on the sources of universal arrows** vanish on a map if they do so
there. -/
theorem map_eq_zero_of_universalArrows {J C D E : Type*} [Category* J] [Category* C] [Category* D]
    [Category* E] [Preadditive E] {p : C ⥤ D} {Φ : C ⥤ E} {Θ : D ⥤ E} {Z : D → Prop}
    (h : ∀ {G : Fin 2 ⥤ D} {Ψ : Fin 2 ⥤ C} (η : G ⟶ Ψ ⋙ p), (∀ j, Z (G.obj j)) →
      (∀ j, p.IsUniversalArrowTo (η.app j)) → Nonempty (Ψ ⋙ Φ ≅ G ⋙ Θ))
    {G : J ⥤ D} {Ψ : J ⥤ C} {η : G ⟶ Ψ ⋙ p} (hη : ∀ j, p.IsUniversalArrowTo (η.app j)) {a b : J}
    (ha : Z (G.obj a)) (hb : Z (G.obj b)) {r : a ⟶ b} (hr : Θ.map (G.map r) = 0) :
    Φ.map (Ψ.map r) = 0 := by
  let F : Fin 2 ⥤ J := ComposableArrows.mk₁ r
  obtain ⟨e⟩ := h (G := F ⋙ G) (Ψ := F ⋙ Ψ) (Functor.whiskerLeft F η)
    (fun j => match j with
      | 0 => ha
      | 1 => hb) fun j => hη _
  exact Functor.map_eq_zero_of_iso e.symm (f := (homOfLE (Fin.zero_le 1) : (0 : Fin 2) ⟶ 1)) hr

/-- **Functors that are read on tensor products** with a fixed object do not see the maps of the
second factor that vanish under a monoidal functor. -/
theorem map_eq_zero_of_products {J C D D' E : Type*} [Category* J] [Category* C]
    [MonoidalCategory C] [Category* D] [MonoidalCategory D] [BraidedCategory D] [Category* D']
    [MonoidalCategory D'] [Preadditive D'] [MonoidalPreadditive D'] [Category* E] [Preadditive E]
    {F p : C ⥤ D} [F.Monoidal] {W : D ⥤ D'} [W.Monoidal] {Φ : C ⥤ E} {Θ : D ⥤ E}
    (hΘ : ∀ {A B : D} {r : A ⟶ B}, W.map r = 0 → Θ.map r = 0) {K₀ : D} {Z : D → Prop}
    (h : ∀ {G : Fin 2 ⥤ D} {Ψ : Fin 2 ⥤ C} (η : G ⟶ Ψ ⋙ p),
      (∀ j, (∃ A, Nonempty (G.obj j ≅ (F ⋙ tensorRight K₀).obj A)) ∧ Z (G.obj j)) →
      (∀ j, p.IsUniversalArrowTo (η.app j)) → Nonempty (Ψ ⋙ Φ ≅ G ⋙ Θ))
    {M N : J ⥤ C} {K : J ⥤ D} {η : (M ⋙ F) ⊗ K ⟶ N ⋙ p}
    (hη : ∀ j, p.IsUniversalArrowTo (η.app j)) (hZ : ∀ j, Z (F.obj (M.obj j) ⊗ K.obj j)) {a b : J}
    {r : a ⟶ b} {T : C} (hab : Nonempty (K.obj b ≅ K.obj a ⊗ F.obj T))
    (ha : Nonempty (K.obj a ≅ K₀)) (hr : W.map (K.map r) = 0) : Φ.map (N.map r) = 0 :=
  map_eq_zero_of_universalArrows
    (Z := fun G => (∃ A, Nonempty (G ≅ (F ⋙ tensorRight K₀).obj A)) ∧ Z G) h hη
    ⟨⟨_, ha.map fun i => whiskerLeftIso (F.obj (M.obj a)) i⟩, hZ a⟩
    ⟨exists_iso_tensorRight F (M.obj b) hab ha, hZ b⟩
    (hΘ (map_tensorHom_eq_zero W (F.map (M.map r)) hr))

end SatakeTheory.MainEquivalence
