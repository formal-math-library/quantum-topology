/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.StateSum.RowTree

/-!
# The letters of a row

A letter exchanges two neighbouring slits of a row.  For `false` the left slit keeps its cut and
goes to the right: its induced object pushes that of the other slit, whose cut gains the degree of
the block that passed.  For `true` the right slit keeps its cut and goes to the left, by the
inverse push.

## Main definitions

* `StateSum.slotDegree`: the degree of the induced object of a slit.
* `StateSum.letterRow`, `StateSum.wordLetters`: the slits after a letter and after a word.
* `StateSum.letterMap`, `StateSum.wordMap`: the morphisms of a letter and of a word, applied from
  the head on.

## Main results

* `StateSum.component_cutObj`: the induced object of a slit has the degree of the slit.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CenterInduction TensorCat
  TensorCat.Grading.GCentre

universe u u₁ v₁ w

noncomputable section

namespace StateSum

variable {G : Type w} [Group G] {J : Type*} (deg : J → G)

/-- The degree of the induced object of a slit: that of its two labels moved by the cut. -/
def slotDegree (t : G × J × J) : G :=
  t.1⁻¹ * (deg t.2.1 * (deg t.2.2)⁻¹) * t.1

/-- The slits after the letter `e` at the position `i`. -/
def letterRow : ℕ → Bool → List (G × J × J) → List (G × J × J)
  | 0, false, t₁ :: t₂ :: ts => (t₂.1 * slotDegree deg t₁, t₂.2) :: t₁ :: ts
  | 0, true, t₁ :: t₂ :: ts => t₂ :: (t₁.1 * (slotDegree deg t₂)⁻¹, t₁.2) :: ts
  | i + 1, e, t :: ts => t :: letterRow i e ts
  | _, _, ts => ts

/-- The slits after a word, its head first. -/
def wordLetters {n : ℕ} : List (Fin (n - 1) × Bool) → List (G × J × J) → List (G × J × J)
  | [], ts => ts
  | a :: w, ts => wordLetters w (letterRow deg a.1.val a.2 ts)

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] [MonoidalPreadditive C] [RightRigidCategory C]
  {γ : Grading G C} {n : G → ℕ}
  {R : ∀ g, Fin (n g) → C} (hR : ∀ g, γ.IsRepresentativeSimples k g (R g))
  [∀ g V, HasBiproduct (summand (R g) (duals (R g)) V)] {S S' : J → C}
  {tr : ∀ X : C, (X ⟶ X) →ₗ[k] k} (D : ∀ j, TraceDual tr (S j) (S' j))
  (hS : ∀ j, γ.component (deg j) (S j))

include hR D hS

/-- The induced object of a slit has the degree of the slit. -/
theorem component_cutObj (t : G × J × J) :
    γ.component (slotDegree deg t) (cutObj S S' R t) := by
  let _ := (D t.2.2).exactPairing
  refine γ.of_forall_hom_eq_zero fun a Z ha hZ f => ?_
  refine biproduct.hom_ext' _ _ fun i => ?_
  refine Eq.trans ?_ comp_zero.symm
  have hd : γ.component t.1⁻¹ ((R t.1 i)ᘁ : C) := γ.of_exactPairing_right _ _ ((hR t.1).mem i)
  have hV := γ.tensor_mem (hS t.2.1) (γ.of_exactPairing_right _ (S' t.2.2) (hS t.2.2))
  have hmem := γ.tensor_mem hd (γ.tensor_mem hV ((hR t.1).mem i))
  rw [← mul_assoc, ← slotDegree] at hmem
  exact γ.eq_zero_of_ne (Ne.symm ha) hmem hZ _

variable [MonoidalLinear k C] [PivotalCategoryB C]

/-- **The morphism of a letter** at the position `i` of a row in front of the object `X`. -/
def letterMap : ∀ (i : ℕ) (e : Bool) (ts : List (G × J × J)) (X : C),
    slotsObj S S' R ts X ⟶ slotsObj S S' R (letterRow deg i e ts) X
  | 0, false, t₁ :: t₂ :: ts, X =>
    (α_ (slotsObj S S' R ts X) (cutObj S S' R t₂) (cutObj S S' R t₁)).hom ≫
      slotsObj S S' R ts X ◁ segHom (hR t₂.1) (hR (t₂.1 * slotDegree deg t₁))
        (S t₂.2.1 ⊗ S' t₂.2.2) (cutObj S S' R t₁) ((cutObj S S' R t₁)ᘁ : C)
        (component_cutObj deg hR D hS t₁) rfl ≫
      (α_ (slotsObj S S' R ts X) (cutObj S S' R t₁)
        (cutObj S S' R (t₂.1 * slotDegree deg t₁, t₂.2))).inv
  | 0, true, t₁ :: t₂ :: ts, X =>
    (α_ (slotsObj S S' R ts X) (cutObj S S' R t₂) (cutObj S S' R t₁)).hom ≫
      slotsObj S S' R ts X ◁ segInv (hR (t₁.1 * (slotDegree deg t₂)⁻¹)) (hR t₁.1)
        (S t₁.2.1 ⊗ S' t₁.2.2) (cutObj S S' R t₂) (component_cutObj deg hR D hS t₂)
        (inv_mul_cancel_right t₁.1 _) ≫
      (α_ (slotsObj S S' R ts X) (cutObj S S' R (t₁.1 * (slotDegree deg t₂)⁻¹, t₁.2))
        (cutObj S S' R t₂)).inv
  | i + 1, e, t :: ts, X => letterMap i e ts X ▷ cutObj S S' R t
  | _ + 1, _, [], _ => 𝟙 _
  | 0, true, [], _ => 𝟙 _
  | 0, true, [_], _ => 𝟙 _
  | 0, false, [], _ => 𝟙 _
  | 0, false, [_], _ => 𝟙 _

/-- **The morphism of a word**: those of its letters, the head first. -/
def wordMap {m : ℕ} : ∀ (w : List (Fin (m - 1) × Bool)) (ts : List (G × J × J)) (X : C),
    slotsObj S S' R ts X ⟶ slotsObj S S' R (wordLetters deg w ts) X
  | [], _, _ => 𝟙 _
  | a :: w, ts, X =>
    letterMap deg hR D hS a.1.val a.2 ts X ≫ wordMap w (letterRow deg a.1.val a.2 ts) X

end StateSum
