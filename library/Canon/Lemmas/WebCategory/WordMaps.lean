/-
Maps between tensor products along words, with further words on the two sides.
-/
import Canon.Lemmas.WebCategory.StrandRealization
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

/-!
# Maps between words with words beside them

A map between the tensor products along two words gives one between longer words, with the same
word added on the left, or on the right.  This respects composites, and to add two words one after
the other is to add their concatenation.

## Main definitions

* `Skein.wordLeft`, `Skein.wordRight`: a map with a word on its left, or on its right.

## Main results

* `Skein.tensorWordAppend_append`, `Skein.tensorWordAppend_nil_right`: three words side by side, and
  the empty word on the right.
* `Skein.wordLeft_append`, `Skein.wordRight_append`, `Skein.wordRight_wordLeft`: several words
  beside a map.
-/

open CategoryTheory MonoidalCategory

namespace Skein

universe v w

theorem heq_of_comp_eqToHom {C : Type v} [Category.{w} C] {X X' Y Y' : C} {φ : X ⟶ Y}
    {ψ : X' ⟶ Y'} (hX : X = X') (hY : Y = Y') (h : φ ≫ eqToHom hY = eqToHom hX ≫ ψ) :
    HEq φ ψ := by
  subst hX hY
  simpa using h

variable {C : Type v} [Category.{w} C] [MonoidalCategory C] {α : Type*} (f : α → C)

/-- Three words side by side. -/
theorem tensorWordAppend_append (b c : List α) : ∀ a : List α,
    (tensorWordAppend f a b).hom ▷ tensorWord f c ≫ (tensorWordAppend f (a ++ b) c).hom ≫
        eqToHom (congrArg (tensorWord f) (List.append_assoc a b c)) =
      (α_ (tensorWord f a) (tensorWord f b) (tensorWord f c)).hom ≫
        tensorWord f a ◁ (tensorWordAppend f b c).hom ≫ (tensorWordAppend f a (b ++ c)).hom
  | [] => by
    change (λ_ (tensorWord f b)).hom ▷ tensorWord f c ≫ (tensorWordAppend f b c).hom ≫ 𝟙 _ =
      (α_ (𝟙_ C) (tensorWord f b) (tensorWord f c)).hom ≫ 𝟙_ C ◁ (tensorWordAppend f b c).hom ≫
        (λ_ _).hom
    simp
  | x :: a => by
    have e : eqToHom (congrArg (tensorWord f) (List.append_assoc (x :: a) b c)) =
        f x ◁ eqToHom (congrArg (tensorWord f) (List.append_assoc a b c)) := by
      rw [whiskerLeft_eqToHom]
      rfl
    rw [e]
    change ((α_ _ _ _).hom ≫ f x ◁ (tensorWordAppend f a b).hom) ▷ tensorWord f c ≫
      ((α_ _ _ _).hom ≫ f x ◁ (tensorWordAppend f (a ++ b) c).hom) ≫ _ =
        (α_ (f x ⊗ tensorWord f a) (tensorWord f b) (tensorWord f c)).hom ≫
          (f x ⊗ tensorWord f a) ◁ (tensorWordAppend f b c).hom ≫
            (α_ _ _ _).hom ≫ f x ◁ (tensorWordAppend f a (b ++ c)).hom
    simp only [comp_whiskerRight, Category.assoc, whisker_assoc, Iso.inv_hom_id_assoc,
      ← whiskerLeft_comp, tensorWordAppend_append b c a]
    simp

/-- The empty word on the right. -/
theorem tensorWordAppend_nil_right : ∀ a : List α,
    (tensorWordAppend f a []).hom ≫ eqToHom (congrArg (tensorWord f) (List.append_nil a)) =
      (ρ_ (tensorWord f a)).hom
  | [] => by
    change (λ_ (𝟙_ C)).hom ≫ 𝟙 _ = (ρ_ (𝟙_ C)).hom
    rw [Category.comp_id, unitors_equal]
  | x :: a => by
    have ih : f x ◁ (tensorWordAppend f a []).hom ≫
        f x ◁ eqToHom (congrArg (tensorWord f) (List.append_nil a)) =
          f x ◁ (ρ_ (tensorWord f a)).hom :=
      (whiskerLeft_comp _ _ _).symm.trans (congrArg (f x ◁ ·) (tensorWordAppend_nil_right a))
    have e : eqToHom (congrArg (tensorWord f) (List.append_nil (x :: a))) =
        f x ◁ eqToHom (congrArg (tensorWord f) (List.append_nil a)) := by
      rw [whiskerLeft_eqToHom]
      rfl
    rw [e]
    exact (Category.assoc (α_ (f x) (tensorWord f a) (𝟙_ C)).hom
      (f x ◁ (tensorWordAppend f a []).hom) _).trans
        ((congrArg ((α_ (f x) (tensorWord f a) (𝟙_ C)).hom ≫ ·) ih).trans
          (rightUnitor_tensor_hom (f x) (tensorWord f a)).symm)

/-- A map between two words, with the word `l` on its left. -/
def wordLeft (l : List α) {x y : List α} (φ : tensorWord f x ⟶ tensorWord f y) :
    tensorWord f (l ++ x) ⟶ tensorWord f (l ++ y) :=
  (tensorWordAppend f l x).inv ≫ tensorWord f l ◁ φ ≫ (tensorWordAppend f l y).hom

/-- A map between two words, with the word `r` on its right. -/
def wordRight {x y : List α} (φ : tensorWord f x ⟶ tensorWord f y) (r : List α) :
    tensorWord f (x ++ r) ⟶ tensorWord f (y ++ r) :=
  (tensorWordAppend f x r).inv ≫ φ ▷ tensorWord f r ≫ (tensorWordAppend f y r).hom

variable {f}

theorem wordLeft_id (l x : List α) : wordLeft f l (𝟙 (tensorWord f x)) = 𝟙 _ := by
  simp [wordLeft]

theorem wordRight_id (x r : List α) : wordRight f (𝟙 (tensorWord f x)) r = 𝟙 _ := by
  simp [wordRight]

theorem wordLeft_comp (l : List α) {x y z : List α} (φ : tensorWord f x ⟶ tensorWord f y)
    (ψ : tensorWord f y ⟶ tensorWord f z) :
    wordLeft f l (φ ≫ ψ) = wordLeft f l φ ≫ wordLeft f l ψ := by
  simp [wordLeft]

theorem wordRight_comp {x y z : List α} (φ : tensorWord f x ⟶ tensorWord f y)
    (ψ : tensorWord f y ⟶ tensorWord f z) (r : List α) :
    wordRight f (φ ≫ ψ) r = wordRight f φ r ≫ wordRight f ψ r := by
  simp [wordRight]

theorem wordLeft_nil {x y : List α} (φ : tensorWord f x ⟶ tensorWord f y) :
    wordLeft f [] φ = φ :=
  (Iso.inv_comp_eq (λ_ (tensorWord f x))).2 (leftUnitor_naturality φ)

theorem wordRight_nil {x y : List α} (φ : tensorWord f x ⟶ tensorWord f y) :
    HEq (wordRight f φ []) φ := by
  refine heq_of_comp_eqToHom (congrArg (tensorWord f) (List.append_nil x))
    (congrArg (tensorWord f) (List.append_nil y)) ?_
  rw [← cancel_epi (tensorWordAppend f x []).hom, wordRight, Category.assoc, Category.assoc,
    tensorWordAppend_nil_right, Iso.hom_inv_id_assoc]
  exact (rightUnitor_naturality φ).trans
    (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ φ) (tensorWordAppend_nil_right f x))).symm)

/-- Two words on the left. -/
theorem wordLeft_append (l a : List α) {x y : List α} (φ : tensorWord f x ⟶ tensorWord f y) :
    HEq (wordLeft f (l ++ a) φ) (wordLeft f l (wordLeft f a φ)) := by
  refine heq_of_comp_eqToHom (congrArg (tensorWord f) (List.append_assoc l a x))
    (congrArg (tensorWord f) (List.append_assoc l a y)) ?_
  have hx := tensorWordAppend_append f a x l
  have hy := tensorWordAppend_append f a y l
  rw [← cancel_epi ((tensorWordAppend f l a).hom ▷ tensorWord f x ≫
    (tensorWordAppend f (l ++ a) x).hom)]
  simp only [wordLeft, Category.assoc, Iso.hom_inv_id_assoc, reassoc_of% hx]
  rw [← whisker_exchange_assoc, hy]
  simp

/-- Two words on the right. -/
theorem wordRight_append (b r : List α) {x y : List α} (φ : tensorWord f x ⟶ tensorWord f y) :
    HEq (wordRight f (wordRight f φ b) r) (wordRight f φ (b ++ r)) := by
  refine heq_of_comp_eqToHom (congrArg (tensorWord f) (List.append_assoc x b r))
    (congrArg (tensorWord f) (List.append_assoc y b r)) ?_
  have hx := tensorWordAppend_append f b r x
  have hy := tensorWordAppend_append f b r y
  rw [← cancel_epi ((tensorWordAppend f x b).hom ▷ tensorWord f r ≫
    (tensorWordAppend f (x ++ b) r).hom)]
  simp only [wordRight, Category.assoc, Iso.hom_inv_id_assoc, reassoc_of% hx]
  simp [hy, whisker_exchange_assoc]

/-- A word on the left and one on the right. -/
theorem wordRight_wordLeft (l r : List α) {x y : List α} (φ : tensorWord f x ⟶ tensorWord f y) :
    HEq (wordRight f (wordLeft f l φ) r) (wordLeft f l (wordRight f φ r)) := by
  refine heq_of_comp_eqToHom (congrArg (tensorWord f) (List.append_assoc l x r))
    (congrArg (tensorWord f) (List.append_assoc l y r)) ?_
  have hx := tensorWordAppend_append f x r l
  have hy := tensorWordAppend_append f y r l
  rw [← cancel_epi ((tensorWordAppend f l x).hom ▷ tensorWord f r ≫
    (tensorWordAppend f (l ++ x) r).hom)]
  simp only [wordRight, wordLeft, Category.assoc, Iso.hom_inv_id_assoc, reassoc_of% hx]
  simp [hy]

theorem wordRight_heq {x y x' y' : List α} {φ : tensorWord f x ⟶ tensorWord f y}
    {φ' : tensorWord f x' ⟶ tensorWord f y'} (hx : x = x') (hy : y = y') (h : HEq φ φ')
    (r : List α) : HEq (wordRight f φ r) (wordRight f φ' r) := by
  subst hx hy
  rw [eq_of_heq h]

theorem wordComp_heq {x y z x' y' z' : List α} {φ : tensorWord f x ⟶ tensorWord f y}
    {ψ : tensorWord f y ⟶ tensorWord f z} {φ' : tensorWord f x' ⟶ tensorWord f y'}
    {ψ' : tensorWord f y' ⟶ tensorWord f z'} (hx : x = x') (hy : y = y') (hz : z = z')
    (h : HEq φ φ') (h' : HEq ψ ψ') : HEq (φ ≫ ψ) (φ' ≫ ψ') := by
  subst hx hy hz
  rw [eq_of_heq h, eq_of_heq h']

end Skein
