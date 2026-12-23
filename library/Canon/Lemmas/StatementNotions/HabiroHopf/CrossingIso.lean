/-
The crossing closed by a pairing and a copairing is an isomorphism.
-/
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided

/-!
# The crossing closed by a pairing

In a braided category an object `X` with a copairing `𝟙 ⟶ X ⊗ X` and a pairing inverse to it is its
own dual in two ways, through the pairing and through the crossing followed by the pairing.  The
comparison of the two is the crossing closed by the pairing and the copairing, so this is an
isomorphism.

* `StatementNotions.isIso_closedCrossing`.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace StatementNotions

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] {X : C}

/-- The crossing of an object with itself, closed by a pairing and an inverse copairing, is an
isomorphism. -/
theorem isIso_closedCrossing {w : 𝟙_ C ⟶ X ⊗ X} {p : X ⊗ X ⟶ 𝟙_ C}
    (h : (λ_ X).inv ≫ w ▷ X ≫ (α_ X X X).hom ≫ X ◁ p ≫ (ρ_ X).hom = 𝟙 X)
    (h' : (ρ_ X).inv ≫ X ◁ w ≫ (α_ X X X).inv ≫ p ▷ X ≫ (λ_ X).hom = 𝟙 X) :
    IsIso ((ρ_ X).inv ≫ X ◁ w ≫ (α_ X X X).inv ≫ (β_ X X).hom ▷ X ≫ (α_ X X X).hom ≫
      X ◁ p ≫ (ρ_ X).hom) := by
  let P : ExactPairing X X :=
    { coevaluation' := w
      evaluation' := p
      coevaluation_evaluation' := by
        rw [← cancel_epi (ρ_ X).inv, ← cancel_mono (λ_ X).hom]
        simpa using h'
      evaluation_coevaluation' := by
        rw [← cancel_epi (λ_ X).inv, ← cancel_mono (ρ_ X).hom]
        simpa using h }
  have e : (rightDualIso P (BraidedCategory.exactPairing_swap X X)).hom =
      (ρ_ X).inv ≫ X ◁ w ≫ (α_ X X X).inv ≫ (β_ X X).hom ▷ X ≫ (α_ X X X).hom ≫
        X ◁ p ≫ (ρ_ X).hom := by
    have n : (β_ X X).hom ▷ X ≫ (α_ X X X).hom ≫ X ◁ p ≫ (ρ_ X).hom =
        (α_ X X X).hom ≫ X ◁ (β_ X X).inv ≫ (α_ X X X).inv ≫ p ▷ X ≫ (λ_ X).hom := by
      have k := BraidedCategory.braiding_naturality_left p X
      rw [BraidedCategory.braiding_tensor_left_hom, braiding_tensorUnit_left, ← Category.assoc,
        Iso.comp_inv_eq] at k
      rw [k]
      simp
    rw [n, Iso.inv_hom_id_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc]
    change (ρ_ X).inv ≫ X ◁ (w ≫ (β_ X X).inv) ≫ X ◁ (𝟙 X ▷ X) ≫ (α_ X X X).inv ≫ p ▷ X ≫
      (λ_ X).hom = _
    simp
  rw [← e]
  infer_instance

end StatementNotions
