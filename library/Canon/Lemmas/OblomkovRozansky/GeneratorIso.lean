/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.GeneratorEquations
import Canon.Lemmas.OblomkovRozansky.GeneratorUniqueness

/-!
# Uniqueness of the unit and of the crossings

The unit of convolution and the factorizations of the crossings are Koszul complexes completed by
correction differentials. Any two completions are isomorphic in the homotopy category.

## Main results

* `OblomkovRozansky.IsUnitFactorization.nonempty_iso`
* `OblomkovRozansky.IsPositiveCrossing.nonempty_iso`
* `OblomkovRozansky.IsNegativeCrossing.nonempty_iso`
-/

open MatrixFactorization

namespace OblomkovRozansky

variable {n : ℕ} {i : Fin (n - 1)} {X Y : MixedFactorization (configurationSpace n 2) (potential n)}

/-- **Two units of convolution are isomorphic up to homotopy.** -/
theorem IsUnitFactorization.nonempty_iso (hX : IsUnitFactorization X)
    (hY : IsUnitFactorization Y) :
    Nonempty (((CategoryTheory.Quotient.functor EquivariantFactorization.homotopic).obj X :
        LargeHomotopyCategory (configurationSpace n 2) (potential n) true false) ≅
      (CategoryTheory.Quotient.functor EquivariantFactorization.homotopic).obj Y) := by
  obtain ⟨l, hP⟩ := exists_isInvariantPresentation_unitRow n
  exact IsKoszulStabilisation.nonempty_iso (row := fun a => ⟨unitRow a, unitRow_mem a⟩) hX hY
    unitRowWeight_scalingElement (fun g => by simp [unitBottom])
    (fun a g => by simp [unitRowWeight]) hP (potential_mem_leftInvariants n)

/-- **Two positive crossings of the same strands are isomorphic up to homotopy.** -/
theorem IsPositiveCrossing.nonempty_iso (hX : IsPositiveCrossing i X)
    (hY : IsPositiveCrossing i Y) :
    Nonempty (((CategoryTheory.Quotient.functor EquivariantFactorization.homotopic).obj X :
        LargeHomotopyCategory (configurationSpace n 2) (potential n) true false) ≅
      (CategoryTheory.Quotient.functor EquivariantFactorization.homotopic).obj Y) := by
  obtain ⟨l, hP⟩ := exists_isInvariantPresentation_crossingRow i
  exact IsKoszulStabilisation.nonempty_iso (row := fun a => ⟨crossingRow i a, crossingRow_mem i a⟩)
    hX hY (crossingRowWeight_scalingElement i)
    (fun g => by simp [positiveBottom, crossingBottom, unitBottom])
    (fun a g => by simp [crossingRowWeight, unitRowWeight]) hP (potential_mem_leftInvariants n)

/-- **Two negative crossings of the same strands are isomorphic up to homotopy.** -/
theorem IsNegativeCrossing.nonempty_iso (hX : IsNegativeCrossing i X)
    (hY : IsNegativeCrossing i Y) :
    Nonempty (((CategoryTheory.Quotient.functor EquivariantFactorization.homotopic).obj X :
        LargeHomotopyCategory (configurationSpace n 2) (potential n) true false) ≅
      (CategoryTheory.Quotient.functor EquivariantFactorization.homotopic).obj Y) := by
  obtain ⟨l, hP⟩ := exists_isInvariantPresentation_crossingRow i
  exact IsKoszulStabilisation.nonempty_iso (row := fun a => ⟨crossingRow i a, crossingRow_mem i a⟩)
    hX hY (crossingRowWeight_scalingElement i)
    (fun g => by simp [crossingBottom, unitBottom])
    (fun a g => by simp [crossingRowWeight, unitRowWeight]) hP (potential_mem_leftInvariants n)

end OblomkovRozansky
