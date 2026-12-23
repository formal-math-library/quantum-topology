import Canon.Lemmas.MainEquivalence.Deformations.Leibniz
import Mathlib.Tactic.CategoryTheory.Monoidal.PureCoherence

/-!
# Maps with coefficients next to an identity

A map with coefficients on the second factor of a tensor product, next to the identity of the first
factor, is whiskered.

## Main results

* `SatakeTheory.MainEquivalence.leibnizRight_id`
-/

noncomputable section

open CategoryTheory Category MonoidalCategory

namespace SatakeTheory.MainEquivalence

variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C] {L M N N' : C}

/-- A map with coefficients on the second factor, next to an identity. -/
theorem leibnizRight_id (y : N ⟶ N' ⊗ L) : leibnizRight (𝟙 M) y = M ◁ y ≫ (α_ M N' L).inv := by
  have : tensorμ M (𝟙_ C) N' L ≫ (M ⊗ N') ◁ (λ_ L).hom =
      (ρ_ M).hom ▷ (N' ⊗ L) ≫ (α_ _ _ _).inv := by
    rw [tensorμ, braiding_tensorUnit_left]
    monoidal
  rw [leibnizRight, this, id_comp, tensorHom_def', assoc, ← comp_whiskerRight_assoc,
    Iso.inv_hom_id, id_whiskerRight, id_comp]

end SatakeTheory.MainEquivalence
