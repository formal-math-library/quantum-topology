/-
Families of isomorphisms between the functionals of two braided categories.
-/
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Corresponding functionals

Let the objects of a category `B` be the letters of words that have a product in each of two
braided categories `A` and `B`.  Isomorphisms between the functionals of the two products,
compatible with the moves of a word and with products of functionals, relate the morphisms of one
category to those of the other.

## Main definitions

* `StatementNotions.Functional.Family`: the isomorphisms between the functionals.
* `StatementNotions.Functional.Family.Corr`: corresponding morphisms between words.

## Main results

* `StatementNotions.Functional.Family.Corr.whiskerRight`, `Corr.whiskerLeft`: products of
  corresponding morphisms with a word correspond.
* `StatementNotions.Functional.Family.map_pairing`: a pairing inserted in a word.
-/

open CategoryTheory MonoidalCategory

universe v v₀ u u₀ w t

namespace StatementNotions.Functional

variable (k : Type w) [Field k]
  {B : Type u₀} [Category.{v₀} B] [Preadditive B] [Linear k B] [MonoidalCategory B]
  [BraidedCategory B]
  {A : Type u} [Category.{v} A] [Preadditive A] [Linear k A] [MonoidalCategory A]
  [BraidedCategory A] (G : B ⥤ A) (e₀ : 𝟭 B ⟶ 𝟭 B) (e : 𝟭 A ⟶ 𝟭 A)

/-- Isomorphisms between the functionals of the products of words in two braided categories,
compatible with morphisms of letters, changes of brackets, exchanges and an endomorphism of the
identity functors in a first factor, and with products of functionals. -/
structure Family where
  /-- The words with the given products. -/
  Word : A → B → Type t
  /-- The word of one letter. -/
  of (X : B) : Word (G.obj X) X
  /-- The product of two words. -/
  mul {a b : A} {a₀ b₀ : B} : Word a a₀ → Word b b₀ → Word (a ⊗ b) (a₀ ⊗ b₀)
  /-- The isomorphism at a word. -/
  map {a : A} {a₀ : B} : Word a a₀ → ((a ⟶ 𝟙_ A) ≃ₗ[k] (a₀ ⟶ 𝟙_ B))
  map_letter {X X' : B} (g : X ⟶ X') {c : A} {c₀ : B} (w : Word c c₀)
    (φ : G.obj X' ⊗ c ⟶ 𝟙_ A) :
    map (mul (of X) w) (G.map g ▷ c ≫ φ) = g ▷ c₀ ≫ map (mul (of X') w) φ
  map_assoc {a b c d : A} {a₀ b₀ c₀ d₀ : B} (x : Word a a₀) (y : Word b b₀) (z : Word c c₀)
    (w : Word d d₀) (φ : (a ⊗ (b ⊗ c)) ⊗ d ⟶ 𝟙_ A) :
    map (mul (mul (mul x y) z) w) ((α_ a b c).hom ▷ d ≫ φ) =
      (α_ a₀ b₀ c₀).hom ▷ d₀ ≫ map (mul (mul x (mul y z)) w) φ
  map_braid {a b c : A} {a₀ b₀ c₀ : B} (x : Word a a₀) (y : Word b b₀) (w : Word c c₀)
    (φ : (b ⊗ a) ⊗ c ⟶ 𝟙_ A) :
    map (mul (mul x y) w) ((β_ a b).hom ▷ c ≫ φ) =
      (β_ a₀ b₀).hom ▷ c₀ ≫ map (mul (mul y x) w) φ
  map_end {a c : A} {a₀ c₀ : B} (x : Word a a₀) (w : Word c c₀) (φ : a ⊗ c ⟶ 𝟙_ A) :
    map (mul x w) (e.app a ▷ c ≫ φ) = e₀.app a₀ ▷ c₀ ≫ map (mul x w) φ
  map_mul {a b : A} {a₀ b₀ : B} (x : Word a a₀) (y : Word b b₀) (φ : a ⟶ 𝟙_ A) (ψ : b ⟶ 𝟙_ A) :
    map (mul x y) (φ ▷ b ≫ (λ_ b).hom ≫ ψ) = map x φ ▷ b₀ ≫ (λ_ b₀).hom ≫ map y ψ

namespace Family

variable {k G e₀ e} (T : Family.{v, v₀, u, u₀, w, t} k G e₀ e) {a b c d : A} {a₀ b₀ c₀ d₀ : B}

/-- Morphisms between the products of two words that correspond on functionals, as factors. -/
def Corr (x : T.Word a a₀) (y : T.Word b b₀) (f : a ⟶ b) (f₀ : a₀ ⟶ b₀) : Prop :=
  ∀ ⦃c : A⦄ ⦃c₀ : B⦄ (w : T.Word c c₀) (φ : b ⊗ c ⟶ 𝟙_ A),
    T.map (T.mul x w) (f ▷ c ≫ φ) = f₀ ▷ c₀ ≫ T.map (T.mul y w) φ

theorem corr_letter {X X' : B} (g : X ⟶ X') : T.Corr (T.of X) (T.of X') (G.map g) g :=
  fun _ _ => T.map_letter g

theorem corr_assoc (x : T.Word a a₀) (y : T.Word b b₀) (z : T.Word c c₀) :
    T.Corr (T.mul (T.mul x y) z) (T.mul x (T.mul y z)) (α_ a b c).hom (α_ a₀ b₀ c₀).hom :=
  fun _ _ => T.map_assoc x y z

theorem corr_braid (x : T.Word a a₀) (y : T.Word b b₀) :
    T.Corr (T.mul x y) (T.mul y x) (β_ a b).hom (β_ a₀ b₀).hom :=
  fun _ _ => T.map_braid x y

theorem corr_end (x : T.Word a a₀) : T.Corr x x (e.app a) (e₀.app a₀) :=
  fun _ _ => T.map_end x

variable {T} {x : T.Word a a₀} {y : T.Word b b₀} {z : T.Word c c₀}

theorem Corr.comp {f : a ⟶ b} {f₀ : a₀ ⟶ b₀} {g : b ⟶ c} {g₀ : b₀ ⟶ c₀} (h : T.Corr x y f f₀)
    (h' : T.Corr y z g g₀) : T.Corr x z (f ≫ g) (f₀ ≫ g₀) := fun _ _ w φ => by
  rw [comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc, h, h']

theorem Corr.inv {f : a ≅ b} {f₀ : a₀ ≅ b₀} (h : T.Corr x y f.hom f₀.hom) :
    T.Corr y x f.inv f₀.inv := fun c c₀ w φ => by
  rw [← cancel_epi (f₀.hom ▷ c₀), ← h, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc,
    f.hom_inv_id, f₀.hom_inv_id, id_whiskerRight, id_whiskerRight, Category.id_comp,
    Category.id_comp]

/-- Corresponding morphisms act on the functionals of whole words. -/
theorem Corr.map_comp {f : a ⟶ b} {f₀ : a₀ ⟶ b₀} (h : T.Corr x y f f₀) (φ : b ⟶ 𝟙_ A) :
    T.map x (f ≫ φ) = f₀ ≫ T.map y φ := by
  let υ : G.obj (𝟙_ B) ⟶ 𝟙_ A := (T.map (T.of (𝟙_ B))).symm (𝟙 _)
  have h₁ := h (T.of (𝟙_ B)) (φ ▷ _ ≫ (λ_ _).hom ≫ υ)
  rw [← comp_whiskerRight_assoc, T.map_mul, T.map_mul, LinearEquiv.apply_symm_apply,
    ← comp_whiskerRight_assoc, Category.comp_id, unitors_equal, rightUnitor_naturality,
    rightUnitor_naturality] at h₁
  exact (cancel_epi _).1 h₁

/-- Products of corresponding morphisms with a word on the right correspond. -/
theorem Corr.whiskerRight {f : a ⟶ b} {f₀ : a₀ ⟶ b₀} (h : T.Corr x y f f₀) (z : T.Word c c₀) :
    T.Corr (T.mul x z) (T.mul y z) (f ▷ c) (f₀ ▷ c₀) := fun d d₀ w φ => by
  have h₁ := (T.corr_assoc x z w).map_comp (f ▷ (c ⊗ d) ≫ (α_ b c d).inv ≫ φ)
  have h₂ := (T.corr_assoc y z w).map_comp ((α_ b c d).inv ≫ φ)
  rw [Iso.hom_inv_id_assoc] at h₂
  rw [h, ← associator_naturality_left_assoc, Iso.hom_inv_id_assoc] at h₁
  rw [h₁, h₂, associator_naturality_left_assoc]

/-- Products of corresponding morphisms with a word on the left correspond. -/
theorem Corr.whiskerLeft {f : a ⟶ b} {f₀ : a₀ ⟶ b₀} (h : T.Corr x y f f₀) (z : T.Word c c₀) :
    T.Corr (T.mul z x) (T.mul z y) (c ◁ f) (c₀ ◁ f₀) := by
  have h₁ := ((T.corr_braid z x).comp (h.whiskerRight z)).comp
    (Corr.inv (f := β_ c b) (f₀ := β_ c₀ b₀) (T.corr_braid z y))
  rwa [← BraidedCategory.braiding_naturality_right, ← BraidedCategory.braiding_naturality_right,
    Category.assoc, Category.assoc, Iso.hom_inv_id, Iso.hom_inv_id, Category.comp_id,
    Category.comp_id] at h₁

omit [Preadditive A] in
/-- A factor moved past a pairing. -/
theorem whiskerLeft_pairing (a : A) {p : A} (ν : p ⟶ 𝟙_ A) (c : A) :
    a ◁ (ν ▷ c ≫ (λ_ c).hom) = (α_ a p c).inv ≫ (β_ a p).hom ▷ c ≫ (α_ p a c).hom ≫
      ν ▷ (a ⊗ c) ≫ (λ_ (a ⊗ c)).hom := by
  have h : (β_ a p).hom ≫ ν ▷ a ≫ (λ_ a).hom = a ◁ ν ≫ (ρ_ a).hom := by
    rw [← BraidedCategory.braiding_naturality_right_assoc]
    simp
  have h₁ := congrArg (· ▷ c) h
  simp only [comp_whiskerRight] at h₁
  rw [← associator_naturality_left_assoc, leftUnitor_tensor_hom, Iso.hom_inv_id_assoc, h₁]
  monoidal

variable (T) in
/-- A pairing inserted in a word. -/
theorem map_pairing {p : A} {p₀ : B} (x : T.Word a a₀) (y : T.Word p p₀) (w : T.Word c c₀)
    (ν : p ⟶ 𝟙_ A) (φ : a ⊗ c ⟶ 𝟙_ A) :
    T.map (T.mul x (T.mul y w)) (a ◁ (ν ▷ c ≫ (λ_ c).hom) ≫ φ) =
      a₀ ◁ (T.map y ν ▷ c₀ ≫ (λ_ c₀).hom) ≫ T.map (T.mul x w) φ := by
  rw [whiskerLeft_pairing, whiskerLeft_pairing]
  simp only [Category.assoc]
  rw [(Corr.inv (f := α_ a p c) (f₀ := α_ a₀ p₀ c₀) (T.corr_assoc x y w)).map_comp,
    ((T.corr_braid x y).whiskerRight w).map_comp, (T.corr_assoc y x w).map_comp, T.map_mul]

end Family

end StatementNotions.Functional
