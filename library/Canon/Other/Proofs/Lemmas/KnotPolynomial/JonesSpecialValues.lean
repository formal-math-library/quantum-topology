import Canon.Other.Proofs.KnotPolynomial.Jones
import Canon.Other.Proofs.Lemmas.Knot.ResolutionSum
import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.SignCount
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic

/-!
# The Jones polynomial of a diagram at `1` and at a cube root of unity

At `T = 1` every circle of a state counts `-2`; at `T = exp(4πi/3)` every circle counts `1`.
-/

noncomputable section

namespace Canon

open Finset LaurentPolynomial

namespace LinkDiagram

variable (D : LinkDiagram)

theorem numPositive_add_numNegative : D.numPositive + D.numNegative = D.numCrossings := by
  have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin D.numCrossings)))
    fun c => D.isPositive c = true
  simpa [numPositive, numNegative] using h

theorem negOnePow_writhe :
    (((D.writhe.negOnePow : ℤˣ) : ℤ)) = (-1) ^ D.numCrossings := by
  rw [writhe_eq_sub, Int.negOnePow_sub, ← Int.negOnePow_add,
    ← Nat.cast_add, numPositive_add_numNegative, Int.negOnePow_def, zpow_natCast]
  simp

theorem one_le_stateCircles (hD : 1 ≤ D.numComponents) (B : Finset (Fin D.numCrossings)) :
    1 ≤ D.stateCircles B := by
  rcases Nat.eq_zero_or_pos D.numFreeCircles with h | h
  · rcases isEmpty_or_nonempty (Fin D.numCrossings × Fin 4) with he | he
    · simp [UnorientedDiagram.numComponents, numClassesUnder, h, univ_eq_empty] at hD
    · refine le_add_right ?_
      exact Nat.succ_le_of_lt (card_pos.2 (univ_nonempty.image _))
  · exact le_add_left h

theorem eval₂_jonesPolynomial_one (hD : 1 ≤ D.numComponents) :
    eval₂ (Int.castRingHom ℂ) 1 D.jonesPolynomial = (-2) ^ (D.numComponents - 1) := by
  have hs : ∑ B : Finset (Fin D.numCrossings), (-2 : ℤ) ^ (D.stateCircles B - 1) =
      (-1) ^ D.numCrossings * (-2) ^ (D.numComponents - 1) := by
    refine mul_right_cancel₀ (show (-2 : ℤ) ≠ 0 by norm_num) ?_
    rw [sum_mul, mul_assoc, ← pow_succ, Nat.sub_add_cancel hD, ← D.sum_neg_two_pow_stateCircles]
    refine sum_congr rfl fun B _ => ?_
    rw [← pow_succ, Nat.sub_add_cancel (D.one_le_stateCircles hD B)]
  have h2 : eval₂ (Int.castRingHom ℂ) 1 (-T 1 - T (-1) : ℤ[T;T⁻¹]) = ((-2 : ℤ) : ℂ) := by
    simp only [map_sub, map_neg, eval₂_T, one_zpow, Units.val_one]
    norm_num
  simp only [jonesPolynomial, map_mul, map_sum, map_pow, h2, eval₂_T, eval₂_C, one_zpow,
    Units.val_one, one_mul]
  simp only [Int.coe_castRingHom, ← Int.cast_pow, ← Int.cast_sum, ← Int.cast_mul, hs,
    negOnePow_writhe]
  rw [← mul_assoc, ← mul_pow]
  norm_num

theorem eval₂_jonesPolynomial_cubeRoot :
    eval₂ (Int.castRingHom ℂ)
      (Units.mk0 (Complex.exp (4 * Real.pi * Complex.I / 3)) (Complex.exp_ne_zero _))
        D.jonesPolynomial = 1 := by
  set u := Units.mk0 (Complex.exp (4 * Real.pi * Complex.I / 3)) (Complex.exp_ne_zero _) with hu
  have h3 : u ^ 3 = 1 := Units.ext <| by
    simp only [hu, Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one, ← Complex.exp_nat_mul]
    exact Complex.exp_eq_one_iff.2 ⟨2, by push_cast; ring⟩
  have h1 : (u : ℂ) ≠ 1 := by
    intro h
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 (by simpa [hu] using h)
    have : (2 : ℂ) = 3 * k := by
      refine mul_right_cancel₀ (show (2 * Real.pi * Complex.I : ℂ) ≠ 0 by simp) ?_
      linear_combination 3 * hk
    have : (2 : ℤ) = 3 * k := by exact_mod_cast this
    omega
  have hsum : (u : ℂ) ^ 2 + u + 1 = 0 := by
    refine (mul_eq_zero.1 ?_).resolve_left (sub_ne_zero.2 h1)
    have h := congrArg Units.val h3
    rw [Units.val_pow_eq_pow_val, Units.val_one] at h
    linear_combination h
  have h3' : (u : ℂ) ^ 3 = 1 := by rw [← Units.val_pow_eq_pow_val, h3, Units.val_one]
  have hc : eval₂ (Int.castRingHom ℂ) u (-T 1 - T (-1) : ℤ[T;T⁻¹]) = 1 := by
    have hinv : ((u ^ (-1 : ℤ) : ℂˣ) : ℂ) = (u : ℂ) ^ 2 := by
      rw [zpow_neg_one, Units.val_inv_eq_inv_val]
      exact inv_eq_of_mul_eq_one_right (by linear_combination h3')
    simp only [map_sub, map_neg, eval₂_T, zpow_one, hinv]
    linear_combination -hsum
  simp only [jonesPolynomial, map_mul, map_sum, map_pow, hc, one_pow, mul_one, eval₂_T, eval₂_C]
  set a : ℤ := (D.numPositive : ℤ) - 2 * D.numNegative
  have hB : ∀ B : Finset (Fin D.numCrossings),
      ((u ^ (a + B.card) : ℂˣ) : ℂ) = ((u ^ a : ℂˣ) : ℂ) * (u : ℂ) ^ B.card := fun B => by
    rw [zpow_add, zpow_natCast, Units.val_mul, Units.val_pow_eq_pow_val]
  simp only [hB, ← mul_sum]
  have hsum' : ∑ B : Finset (Fin D.numCrossings), (u : ℂ) ^ B.card =
      ((u : ℂ) + 1) ^ D.numCrossings := by
    simpa using Fintype.sum_pow_mul_eq_add_pow (Fin D.numCrossings) (u : ℂ) 1
  rw [hsum', negOnePow_writhe]
  have hpow : u ^ a * u ^ (2 * D.numCrossings) = 1 := by
    rw [← zpow_natCast, ← zpow_add, show a + ((2 * D.numCrossings : ℕ) : ℤ) =
      ((3 * D.numPositive : ℕ) : ℤ) by
        have := D.numPositive_add_numNegative; simp only [a]; omega,
      zpow_natCast, pow_mul, h3, one_pow]
  have h := congrArg Units.val hpow
  rw [Units.val_mul, Units.val_pow_eq_pow_val, pow_mul, Units.val_one] at h
  rw [show (u : ℂ) + 1 = -(u : ℂ) ^ 2 by linear_combination hsum, neg_pow ((u : ℂ) ^ 2)]
  simp only [Int.coe_castRingHom, Int.cast_pow, Int.cast_neg, Int.cast_one]
  have hsq : (-1 : ℂ) ^ D.numCrossings * (-1 : ℂ) ^ D.numCrossings = 1 := by
    rw [← mul_pow]; norm_num
  linear_combination (-1 : ℂ) ^ D.numCrossings * (-1 : ℂ) ^ D.numCrossings * h + hsq

end LinkDiagram

end Canon
