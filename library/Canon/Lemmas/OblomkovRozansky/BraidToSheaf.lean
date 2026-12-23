/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.ConvolutionMonoidalBraid
import Canon.Lemmas.OblomkovRozansky.GeneratorExistence
import Canon.Lemmas.OblomkovRozansky.UnitLaw

/-!
# The braid group in the convolution category from the relations

With the unit law, the four relations of the crossings give every clause of the construction of
braids as factorisations.

## Main results

* `OblomkovRozansky.braid_to_sheaf_of_crossing_relations`.
-/

noncomputable section

open CategoryTheory MatrixFactorization Braid

namespace OblomkovRozansky

variable {n : ℕ}

/-- The relations of the crossings give the clauses of the construction of braids as
factorisations for one choice of the unit and of the crossings. -/
theorem braid_to_sheaf_of_crossing_relations
    {U : MixedFactorization (configurationSpace n 2) (potential n)}
    {P N : Fin (n - 1) → MixedFactorization (configurationSpace n 2) (potential n)}
    (hU : IsUnitFactorization U)
    (hPN : ∀ i, Nonempty ((homotopyClass n).obj (convolutionObj (P i) (N i)) ≅
        (homotopyClass n).obj U))
    (hNP : ∀ i, Nonempty ((homotopyClass n).obj (convolutionObj (N i) (P i)) ≅
        (homotopyClass n).obj U))
    (hfar : ∀ i j : Fin (n - 1), i.val + 2 ≤ j.val →
      Nonempty ((homotopyClass n).obj (convolutionObj (P i) (P j)) ≅
        (homotopyClass n).obj (convolutionObj (P j) (P i))))
    (hbraid : ∀ i j : Fin (n - 1), i.val + 1 = j.val →
      Nonempty ((homotopyClass n).obj (convolutionObj (convolutionObj (P i) (P j)) (P i)) ≅
        (homotopyClass n).obj (convolutionObj (convolutionObj (P j) (P i)) (P j)))) :
    let C := fun w => (homotopyClass n).obj (braidFactorization U P N w)
    let conv := fun X Y => (convolution n).obj (X, Y)
    (∃ M : MonoidalCategory (
        LargeHomotopyCategory (configurationSpace n 2) (potential n) (split := false)),
      Nonempty (@MonoidalCategory.tensor _ _ M ≅ convolution n) ∧
        Nonempty (M.tensorUnit ≅ (homotopyClass n).obj U)) ∧
    (∀ i, Nonempty (conv ((homotopyClass n).obj (P i)) ((homotopyClass n).obj (N i)) ≅
        (homotopyClass n).obj U) ∧
      Nonempty (conv ((homotopyClass n).obj (N i)) ((homotopyClass n).obj (P i)) ≅
        (homotopyClass n).obj U)) ∧
    (∀ i j : Fin (n - 1), i.val + 2 ≤ j.val →
      Nonempty (conv ((homotopyClass n).obj (P i)) ((homotopyClass n).obj (P j)) ≅
        conv ((homotopyClass n).obj (P j)) ((homotopyClass n).obj (P i)))) ∧
    (∀ i j : Fin (n - 1), i.val + 1 = j.val →
      Nonempty (conv (conv ((homotopyClass n).obj (P i)) ((homotopyClass n).obj (P j)))
        ((homotopyClass n).obj (P i)) ≅
        conv (conv ((homotopyClass n).obj (P j)) ((homotopyClass n).obj (P i))) ((homotopyClass
        n).obj (P j)))) ∧
    (∀ w w', Nonempty (C (w ++ w') ≅ conv (C w) (C w'))) ∧
    (∀ w w', BraidGroup.mk n (FreeGroup.mk w) = BraidGroup.mk n (FreeGroup.mk w') →
      Nonempty (C w ≅ C w') ∧
        Nonempty ((closureFunctor n).obj (C w) ≅ (closureFunctor n).obj (C w'))) := by
  obtain ⟨l⟩ := hU.nonempty_leftUnitor
  obtain ⟨r⟩ := hU.nonempty_rightUnitor
  obtain ⟨hM, happ, hwd⟩ := braid_to_sheaf_of_relations U P N l r hPN hNP hfar hbraid
  exact ⟨hM, fun i => ⟨hPN i, hNP i⟩, hfar, hbraid, happ, hwd⟩

end OblomkovRozansky
