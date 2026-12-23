/-
The two trefoil diagrams, with their Kauffman brackets and Jones polynomials.  Tests of blackboard
cables and of both invariants use them as models.
-/
import Canon.Models.CableModels.Rings
import Canon.Models.CableModels.TorusCircles

/-!
# Bracket and Jones polynomial of the trefoils

In either trefoil diagram, a resolution's circle count is a function of the number of crossings
smoothed the second way; see `Khovanov.PlaneDiagram.CableModelsLift.negTrefoil_numCircles` and
`posTrefoil_numCircles`.  Grouping states by that number leaves four binomially weighted terms in
each state sum.  Diagrams without crossings are treated in `Canon.Models.CableModels.Rings`.

## Contents

* `posTrefoil_kauffmanBracket'` and `negTrefoil_kauffmanBracket'`, in the namespace
  `Khovanov.PlaneDiagram.CableModelsLift`, compute the brackets.
* `posTrefoil_jonesPolynomial'` and `negTrefoil_jonesPolynomial'`, in the same namespace, compute
  the Jones polynomials.
* `CableModels.posTrefoil` is the right-handed trefoil diagram under the name the tests use.
-/

noncomputable section

open LaurentPolynomial

namespace Khovanov
namespace PlaneDiagram.CableModelsLift

/-- The Kauffman bracket of a three-crossing diagram in which every state with `j` crossings
smoothed the second way has `c j` circles. -/
theorem kauffmanBracket_of_card_three
    (E : PlaneDiagram) (c : ℕ → ℕ) (hE : E.crossingFinset.card = 3)
    (hc : ∀ A ∈ E.crossingFinset.powerset, E.numCircles A = c A.card) :
    E.kauffmanBracket =
      T 3 * (-T 2 - T (-2)) ^ c 0 +
        3 * T 1 * (-T 2 - T (-2)) ^ c 1 +
        3 * T (-1) * (-T 2 - T (-2)) ^ c 2 +
        T (-3) * (-T 2 - T (-2)) ^ c 3 := by
  -- `w j` is the common weight of the states with `j` crossings smoothed the second way
  obtain ⟨w, hw⟩ : ∃ w : ℕ → ℤ[T;T⁻¹], ∀ j : ℕ,
      w j = T (((3 : ℕ) : ℤ) - 2 * (j : ℤ)) * (-T 2 - T (-2)) ^ c j :=
    ⟨_, fun _ => rfl⟩
  have collapse : E.kauffmanBracket = ∑ A ∈ E.crossingFinset.powerset, w A.card := by
    rw [kauffmanBracket]
    refine Finset.sum_congr rfl fun A hA => ?_
    rw [hc A hA, hE, hw]
  rw [collapse, Finset.sum_powerset_apply_card, hE]
  simp only [hw, nsmul_eq_mul, Finset.sum_range_zero, Finset.sum_range_succ,
    Nat.choose_zero_succ, Nat.choose_zero_right, Nat.choose_succ_succ,
    Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero]
  norm_num
  ring

/-- The state sum for the Jones polynomial of a three-crossing diagram in which every state with
`j` crossings smoothed the second way has `c j` circles. -/
theorem jonesPolynomial_of_card_three
    (E : PlaneDiagram) (c : ℕ → ℕ) (hE : E.crossingFinset.card = 3)
    (hsigns : E.numPos + E.numNeg = 3)
    (hc : ∀ A ∈ E.crossingFinset.powerset, E.numCircles A = c A.card) :
    E.jonesPolynomial =
      -(T ((E.numPos : ℤ) - 2 * E.numNeg) *
        ((-T 1 - T (-1)) ^ (c 0 - 1) +
          3 * T 1 * (-T 1 - T (-1)) ^ (c 1 - 1) +
          3 * T 2 * (-T 1 - T (-1)) ^ (c 2 - 1) +
          T 3 * (-T 1 - T (-1)) ^ (c 3 - 1))) := by
  -- again `w j` is the weight of a state, now with the factor from the signs in front
  obtain ⟨w, hw⟩ : ∃ w : ℕ → ℤ[T;T⁻¹], ∀ j : ℕ,
      w j = T ((E.numPos : ℤ) - 2 * E.numNeg) * T (j : ℤ) *
        (-T 1 - T (-1)) ^ (c j - 1) :=
    ⟨_, fun _ => rfl⟩
  have weight : ∀ A ∈ E.crossingFinset.powerset,
      T ((E.numPos : ℤ) - 2 * E.numNeg + A.card) *
        (-T 1 - T (-1)) ^ (E.numCircles A - 1) = w A.card :=
    fun A hA => by rw [hc A hA, T_add, hw]
  rw [jonesPolynomial, hsigns, Finset.sum_congr rfl weight,
    Finset.sum_powerset_apply_card, hE]
  simp only [hw, T_zero, nsmul_eq_mul, Finset.sum_range_zero, Finset.sum_range_succ,
    Nat.choose_zero_succ, Nat.choose_zero_right, Nat.choose_succ_succ,
    Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero]
  push_cast
  ring

/-- The bracket of the left-handed trefoil diagram. -/
theorem negTrefoil_kauffmanBracket' : negTrefoil.kauffmanBracket =
    -T 9 + T 1 + T (-3) + T (-7) := by
  rw [kauffmanBracket_of_card_three negTrefoil (fun j => [3, 2, 1, 2].getD j 0)
    negTrefoil_card negTrefoil_numCircles]
  simp only [← T_add, mul_assoc, neg_mul, mul_neg, sub_mul, mul_sub, one_mul,
    pow_zero, pow_succ, List.getD_cons_succ, List.getD_cons_zero]
  norm_num
  ring

/-- The bracket of the right-handed trefoil diagram. -/
theorem posTrefoil_kauffmanBracket' : posTrefoil.kauffmanBracket =
    T 7 + T 3 + T (-1) - T (-9) := by
  rw [kauffmanBracket_of_card_three posTrefoil (fun j => [2, 1, 2, 3].getD j 0)
    posTrefoil_card posTrefoil_numCircles]
  simp only [← T_add, mul_assoc, neg_mul, mul_neg, sub_mul, mul_sub, one_mul,
    pow_zero, pow_succ, List.getD_cons_succ, List.getD_cons_zero]
  norm_num
  ring

/-- The Jones polynomial of the left-handed trefoil diagram. -/
theorem negTrefoil_jonesPolynomial' : negTrefoil.jonesPolynomial =
    -T (-8) + T (-6) + T (-2) := by
  have signs : negTrefoil.numPos + negTrefoil.numNeg = 3 := by
    rw [negTrefoil_numNeg, negTrefoil_numPos]
  rw [jonesPolynomial_of_card_three negTrefoil (fun j => [3, 2, 1, 2].getD j 0)
    negTrefoil_card signs negTrefoil_numCircles, negTrefoil_numPos, negTrefoil_numNeg]
  simp only [← T_add, mul_assoc, neg_mul, mul_neg, sub_mul, mul_sub, mul_add, mul_one, one_mul,
    pow_zero, pow_succ, Nat.add_one_sub_one, Nat.cast_ofNat, Nat.cast_zero,
    List.getD_cons_succ, List.getD_cons_zero]
  norm_num
  ring

/-- The Jones polynomial of the right-handed trefoil diagram. -/
theorem posTrefoil_jonesPolynomial' :
    posTrefoil.jonesPolynomial = -T 8 + T 6 + T 2 := by
  have signs : posTrefoil.numPos + posTrefoil.numNeg = 3 := by
    rw [posTrefoil_numNeg, posTrefoil_numPos]
  rw [jonesPolynomial_of_card_three posTrefoil (fun j => [2, 1, 2, 3].getD j 0)
    posTrefoil_card signs posTrefoil_numCircles, posTrefoil_numPos, posTrefoil_numNeg]
  simp only [← T_add, mul_assoc, neg_mul, mul_neg, sub_mul, mul_sub, mul_add, mul_one, one_mul,
    pow_zero, pow_succ, Nat.add_one_sub_one, Nat.cast_ofNat, Nat.cast_zero,
    List.getD_cons_succ, List.getD_cons_zero]
  norm_num
  ring

end PlaneDiagram.CableModelsLift
end Khovanov

namespace CableModels

open Khovanov

/-- The right-handed trefoil diagram, under the name that the tests use. -/
def posTrefoil : PlaneDiagram :=
  PlaneDiagram.CableModelsLift.posTrefoil

/-- The bracket of `CableModels.posTrefoil`. -/
theorem posTrefoil_kauffmanBracket :
    posTrefoil.kauffmanBracket =
      T 7 + T 3 + T (-1) - T (-9) := by
  rw [posTrefoil, PlaneDiagram.CableModelsLift.posTrefoil_kauffmanBracket']

/-- `CableModels.posTrefoil` has three positive crossings. -/
theorem posTrefoil_numPos :
    posTrefoil.numPos = 3 := by
  rw [posTrefoil, PlaneDiagram.CableModelsLift.posTrefoil_numPos]

/-- `CableModels.posTrefoil` has no negative crossing. -/
theorem posTrefoil_numNeg :
    posTrefoil.numNeg = 0 := by
  rw [posTrefoil, PlaneDiagram.CableModelsLift.posTrefoil_numNeg]

end CableModels

end
