/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.StateSum.RowLetter

/-!
# The morphisms of letters on the right of an object

The induced objects of the slits of a row stand on the right of the object at its end, and a
letter moves only them.  So the morphism of a letter, or of a word, is that on the unit object,
tensored with the identity of the end.

## Main definitions

* `StateSum.slotsObjIso`: the objects of a row as the end times those on the unit object.

## Main results

* `StateSum.eqToHom_slotsObj`, `StateSum.letterMap_eq`, `StateSum.wordMap_eq`: the morphisms at
  any end from those at the unit object.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CenterInduction TensorCat
  TensorCat.Grading.GCentre

universe u u₁ v₁ w

noncomputable section

namespace StateSum

variable {G : Type w} [Group G] {J : Type*} (deg : J → G) {k : Type u} [Field k] {C : Type u₁}
  [Category.{v₁} C] [MonoidalCategory C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [RightRigidCategory C] {γ : Grading G C} {n : G → ℕ} {R : ∀ g, Fin (n g) → C}
  [∀ g V, HasBiproduct (summand (R g) (duals (R g)) V)] (S S' : J → C)

variable (R) in
/-- The objects of a row in front of `X` as `X` times those in front of the unit object. -/
def slotsObjIso : ∀ (ts : List (G × J × J)) (X : C),
    slotsObj S S' R ts X ≅ X ⊗ slotsObj S S' R ts (𝟙_ C)
  | [], X => (ρ_ X).symm
  | t :: ts, X => whiskerRightIso (slotsObjIso ts X) (cutObj S S' R t) ≪≫ α_ _ _ _

omit [Group G] [MonoidalPreadditive C] in
/-- An equality of rows at any end is that at the unit object. -/
theorem eqToHom_slotsObj {ts ts' : List (G × J × J)} (h : ts = ts') (X : C) :
    eqToHom (congrArg (fun l => slotsObj S S' R l X) h) ≫ (slotsObjIso R S S' ts' X).hom =
      (slotsObjIso R S S' ts X).hom ≫
        X ◁ eqToHom (congrArg (fun l => slotsObj S S' R l (𝟙_ C)) h) := by
  subst h
  simp

variable [MonoidalLinear k C] [PivotalCategoryB C] {S S'}
  (hR : ∀ g, γ.IsRepresentativeSimples k g (R g))
  {tr : ∀ X : C, (X ⟶ X) →ₗ[k] k} (D : ∀ j, TraceDual tr (S j) (S' j))
  (hS : ∀ j, γ.component (deg j) (S j))

omit [MonoidalLinear k C] in
/-- **The morphism of a letter at any end** is that at the unit object beside the identity of the
end. -/
theorem letterMap_eq : ∀ (i : ℕ) (e : Bool) (ts : List (G × J × J)) (X : C),
    letterMap deg hR D hS i e ts X ≫ (slotsObjIso R S S' (letterRow deg i e ts) X).hom =
      (slotsObjIso R S S' ts X).hom ≫ X ◁ letterMap deg hR D hS i e ts (𝟙_ C)
  | i + 1, e, t :: ts, X => succ_key _ _ _ _ (letterMap_eq i e ts X)
  | 0, false, t₁ :: t₂ :: ts, X => letter_key (slotsObjIso R S S' ts X).hom _
  | 0, true, t₁ :: t₂ :: ts, X => letter_key (slotsObjIso R S S' ts X).hom _
  | _ + 1, _, [], _ => by simp [letterMap, letterRow]
  | 0, true, [], _ => by simp [letterMap, letterRow]
  | 0, true, [_], _ => by simp [letterMap, letterRow]
  | 0, false, [], _ => by simp [letterMap, letterRow]
  | 0, false, [_], _ => by simp [letterMap, letterRow]
where
  succ_key {O O' O₁ O₁' T X : C} (i : O ⟶ X ⊗ O₁) (i' : O' ⟶ X ⊗ O₁') (a : O ⟶ O')
      (b : O₁ ⟶ O₁') (h : a ≫ i' = i ≫ X ◁ b) :
      a ▷ T ≫ (i' ▷ T ≫ (α_ X O₁' T).hom) = (i ▷ T ≫ (α_ X O₁ T).hom) ≫ X ◁ (b ▷ T) := by
    rw [← comp_whiskerRight_assoc, h]
    simp
  letter_key {O O₁ A B A' B' X : C} (j : O ⟶ X ⊗ O₁) (φ : A ⊗ B ⟶ A' ⊗ B') :
      ((α_ O A B).hom ≫ O ◁ φ ≫ (α_ O A' B').inv) ≫
          ((j ▷ A' ≫ (α_ X O₁ A').hom) ▷ B' ≫ (α_ X (O₁ ⊗ A') B').hom) =
        ((j ▷ A ≫ (α_ X O₁ A).hom) ▷ B ≫ (α_ X (O₁ ⊗ A) B).hom) ≫
          X ◁ ((α_ O₁ A B).hom ≫ O₁ ◁ φ ≫ (α_ O₁ A' B').inv) := by
    calc _ = 𝟙 _ ⊗≫ (O ◁ φ ≫ j ▷ (A' ⊗ B')) ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ (j ▷ (A ⊗ B) ≫ (X ⊗ O₁) ◁ φ) ⊗≫ 𝟙 _ := by rw [whisker_exchange]
      _ = _ := by monoidal

omit [MonoidalLinear k C] in
/-- **The morphism of a word at any end** is that at the unit object beside the identity of the
end. -/
theorem wordMap_eq {m : ℕ} : ∀ (w : List (Fin (m - 1) × Bool)) (ts : List (G × J × J)) (X : C),
    wordMap deg hR D hS w ts X ≫ (slotsObjIso R S S' (wordLetters deg w ts) X).hom =
      (slotsObjIso R S S' ts X).hom ≫ X ◁ wordMap deg hR D hS w ts (𝟙_ C)
  | [], ts, X => by simp [wordMap, wordLetters]
  | a :: w, ts, X => by
    simp only [wordMap, wordLetters, Category.assoc, wordMap_eq w,
      MonoidalCategory.whiskerLeft_comp]
    rw [reassoc_of% letterMap_eq deg hR D hS a.1.val a.2 ts X]

end StateSum
