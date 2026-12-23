/-
The double braiding and the encircling operator in a braided monoidal category.
-/
import Canon.Lemmas.Pivotal.Trace
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Encircling a strand by a loop

In a braided monoidal category, `Pivotal.monodromy V X` is the double braiding
`c_{X,V} ∘ c_{V,X}` on `V ⊗ X`, and `Pivotal.encircle X X' V : V ⟶ V` is its partial trace over
`X`, taken with a two-sided dual `X'` of `X`: the strand `V` encircled by a loop coloured `X`.

The main lemma `Pivotal.encircle_tensor` says that a loop coloured `X ⊗ Y` is the composite of
a loop coloured `Y` and a loop coloured `X`; it is the identity behind EGNO (8.49)-(8.50)
(the S-matrix of a pre-modular category gives characters of the fusion ring).
`Pivotal.rightTrace_monodromy` computes the trace of the double braiding, i.e. an entry of the
S-matrix, as the trace of the encircling operator.
-/

open CategoryTheory MonoidalCategory

universe v u

namespace Pivotal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The double braiding (monodromy) `c_{X,V} ∘ c_{V,X}` on `V ⊗ X`. -/
def monodromy (V X : C) : V ⊗ X ⟶ V ⊗ X := (β_ V X).hom ≫ (β_ X V).hom

/-- The double braiding with a tensor product, by the hexagon identities. -/
theorem monodromy_tensor (V X Y : C) :
    (α_ V X Y).hom ≫ monodromy V (X ⊗ Y) ≫ (α_ V X Y).inv =
      (β_ V X).hom ▷ Y ≫ ((α_ X V Y).hom ≫ X ◁ monodromy V Y ≫ (α_ X V Y).inv) ≫
        (β_ X V).hom ▷ Y := by
  simp [monodromy]

/-- The double braiding is natural in the second variable. -/
theorem monodromy_naturality_right (V : C) {X Y : C} (f : X ⟶ Y) :
    V ◁ f ≫ monodromy V Y = monodromy V X ≫ V ◁ f := by
  simp [monodromy]

/-- The double braiding is natural in the first variable. -/
theorem monodromy_naturality_left {V W : C} (g : V ⟶ W) (X : C) :
    g ▷ X ≫ monodromy W X = monodromy V X ≫ g ▷ X := by
  simp [monodromy]

/-- Conjugating the double braiding on `V ⊗ X` by the braiding gives the double braiding on
`X ⊗ V`. -/
theorem braiding_comp_monodromy (V X : C) :
    (β_ V X).hom ≫ monodromy X V = monodromy V X ≫ (β_ V X).hom := by
  simp [monodromy]

variable (X X' Y Y' : C) [ExactPairing X X'] [ExactPairing X' X] [ExactPairing Y Y']
  [ExactPairing Y' Y]

/-- The endomorphism of `V` obtained by encircling the strand `V` with a loop coloured by `X`:
the partial trace over `X` of the double braiding on `V ⊗ X`. -/
def encircle (V : C) : V ⟶ V := rightPartialTrace X X' (monodromy V X)

/-- Encircling is a natural endomorphism of the identity functor. -/
theorem encircle_naturality {V W : C} (g : V ⟶ W) :
    g ≫ encircle X X' W = encircle X X' V ≫ g := by
  dsimp only [encircle]
  rw [← rightPartialTrace_comp_left, ← rightPartialTrace_comp_right, monodromy_naturality_left]

/-- A loop coloured `X ⊗ Y` (with the tensor pairings) is a loop coloured `Y` followed by a loop
coloured `X`. -/
theorem encircle_tensor (V : C) :
    encircle (X ⊗ Y) (Y' ⊗ X') V = encircle Y Y' V ≫ encircle X X' V := by
  have h1 : rightPartialTrace Y Y' ((α_ V X Y).hom ≫ monodromy V (X ⊗ Y) ≫ (α_ V X Y).inv) =
      (β_ V X).hom ≫ X ◁ encircle Y Y' V ≫ (β_ X V).hom := by
    rw [monodromy_tensor, rightPartialTrace_comp_left, rightPartialTrace_comp_right,
      rightPartialTrace_whiskerLeft]
    rfl
  have h3 : (β_ V X).hom ≫ X ◁ encircle Y Y' V ≫ (β_ X V).hom =
      encircle Y Y' V ▷ X ≫ monodromy V X := by
    simp [monodromy]
  rw [encircle, rightPartialTrace_tensor, h1, h3, rightPartialTrace_comp_left]
  rfl

/-- The trace of the double braiding on `V ⊗ X` (for the tensor pairings) is the trace on `V`
of the encircling operator. -/
theorem rightTrace_monodromy {V V' : C} [ExactPairing V V'] [ExactPairing V' V] :
    rightTrace (V ⊗ X) (X' ⊗ V') (monodromy V X) = rightTrace V V' (encircle X X' V) :=
  rightTrace_tensor X X' _

/-- In a braided monoidal category the left and the right action of an endomorphism of the
unit object on an object coincide. -/
theorem leftUnitor_conj_eq_rightUnitor_conj (s : 𝟙_ C ⟶ 𝟙_ C) (V : C) :
    (λ_ V).inv ≫ s ▷ V ≫ (λ_ V).hom = (ρ_ V).inv ≫ V ◁ s ≫ (ρ_ V).hom := by
  have h := BraidedCategory.braiding_naturality_left s V
  have h' : (β_ (𝟙_ C) V).hom = (λ_ V).hom ≫ (ρ_ V).inv := by simp
  rw [h'] at h
  calc
    _ = (λ_ V).inv ≫ (s ▷ V ≫ (λ_ V).hom ≫ (ρ_ V).inv) ≫ (ρ_ V).hom := by simp
    _ = _ := by rw [h]; simp

/-- In a braided monoidal category the trace, for the tensor pairings, of a tensor product of
endomorphisms is the product of the traces. -/
theorem rightTrace_tensorHom (f : X ⟶ X) (g : Y ⟶ Y) :
    rightTrace (X ⊗ Y) (Y' ⊗ X') (f ⊗ₘ g) = rightTrace X X' f ≫ rightTrace Y Y' g := by
  rw [rightTrace_tensor, rightPartialTrace_tensorHom, ← leftUnitor_conj_eq_rightUnitor_conj,
    rightTrace_comp_leftUnitor_conj]

end Pivotal
