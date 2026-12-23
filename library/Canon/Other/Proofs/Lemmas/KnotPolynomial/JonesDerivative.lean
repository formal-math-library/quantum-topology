import Canon.Other.Proofs.Lemmas.Knot.ReidemeisterInvariance
import Canon.Other.Proofs.Lemmas.KnotPolynomial.JonesSpecialValues
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The derivative of the Jones polynomial of a diagram at `1`

At `t = 1` a circle counts `-2` and its value is stationary, so only the exponents of the states
are differentiated; what is left is the sum of the local writhes between different components.
-/

noncomputable section

namespace Canon

open Finset LaurentPolynomial

namespace LinkDiagram

variable (D : LinkDiagram)

/-- Twice the term in which only `c` is smoothed by `B`, with `-2` for every circle. -/
theorem two_mul_neg_two_pow_resolveCircles_update (c : Fin D.numCrossings) :
    2 * (-2 : ℤ) ^ D.resolveCircles (Function.update (fun _ => 2) c 1) =
      (-2) ^ D.resolveCircles (fun _ => 2) * (3 * D.sign c - 1 - 3 * D.mixedSign c) := by
  by_cases h : D.componentSetoid (c, 0) (c, 1)
  · rw [D.resolveCircles_update_of_rel h]
    cases hc : D.isPositive c <;>
      simp only [mixedSign, h, sign, hc, if_true, Bool.false_eq_true, if_false, pow_add] <;> ring
  · rw [← D.resolveCircles_update_add_one_of_not_rel h]
    cases hc : D.isPositive c <;>
      simp only [mixedSign, h, sign, hc, if_true, Bool.false_eq_true, if_false, pow_add] <;> ring

/-- With `-2` for every circle, the sum over the states of their exponents at `T` is given by
the local writhes between different components. -/
theorem two_mul_sum_exponent_mul_neg_two_pow :
    2 * ∑ B : Finset (Fin D.numCrossings),
        ((D.numPositive : ℤ) - 2 * D.numNegative + B.card) * (-2) ^ D.stateCircles B =
      (-1) ^ D.numCrossings * (-2) ^ D.numComponents * (3 * ∑ c, D.mixedSign c) := by
  classical
  have hcard : ∑ B : Finset (Fin D.numCrossings), (B.card : ℤ) * (-2) ^ D.stateCircles B =
      ∑ c, ∑ B ∈ (univ : Finset (Finset (Fin D.numCrossings))).filter (c ∈ ·),
        (-2 : ℤ) ^ D.stateCircles B := by
    simp only [sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun B _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    simp
  have hper : ∀ c : Fin D.numCrossings,
      2 * ∑ B ∈ (univ : Finset (Finset (Fin D.numCrossings))).filter (c ∈ ·),
          (-2 : ℤ) ^ D.stateCircles B =
        -((-1) ^ D.numCrossings * (-2) ^ D.numComponents) *
          (3 * D.sign c - 1 - 3 * D.mixedSign c) := fun c => by
    obtain ⟨m, hm⟩ : ∃ m, D.numCrossings = m + 1 := ⟨D.numCrossings - 1, by have := c.pos; omega⟩
    rw [D.sum_filter_mem_neg_two_pow_stateCircles c, D.numComponents_eq_resolveCircles,
      show D.numCrossings - 1 = m by omega, pow_add, pow_add,
      show (-1 : ℤ) ^ D.numCrossings = -1 * (-1) ^ m by rw [← pow_succ', hm]]
    linear_combination (-1 : ℤ) ^ m * (-2) ^ D.numFreeCircles *
      D.two_mul_neg_two_pow_resolveCircles_update c
  simp only [add_mul, sum_add_distrib, ← mul_sum, hcard, D.sum_neg_two_pow_stateCircles, mul_add]
  rw [mul_sum (univ : Finset (Fin D.numCrossings)) _ (2 : ℤ), sum_congr rfl fun c _ => hper c,
    ← mul_sum, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum]
  have hw := D.writhe_eq_sub
  rw [writhe] at hw
  have hn : (D.numPositive : ℤ) + D.numNegative = D.numCrossings := by
    exact_mod_cast D.numPositive_add_numNegative
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, hw]
  linear_combination ((-1 : ℤ) ^ D.numCrossings * (-2) ^ D.numComponents) * -hn

/-- For `t > 0` the polynomial at `√t` is the sum over the states. -/
theorem coeff_sum_jonesPolynomial_eq {t : ℝ} (ht : 0 < t) :
    (D.jonesPolynomial.coeff.sum fun n a => (a : ℝ) * Real.sqrt t ^ n) =
      (-1) ^ D.numCrossings * ∑ B : Finset (Fin D.numCrossings),
        Real.sqrt t ^ ((D.numPositive : ℤ) - 2 * D.numNegative + B.card) *
          (-Real.sqrt t - (Real.sqrt t)⁻¹) ^ (D.stateCircles B - 1) := by
  let u : ℝˣ := Units.mk0 (Real.sqrt t) (Real.sqrt_ne_zero'.2 ht)
  have h : ∀ p : ℤ[T;T⁻¹],
      eval₂ (Int.castRingHom ℝ) u p = p.coeff.sum fun n a => (a : ℝ) * Real.sqrt t ^ n := by
    intro p
    induction p using LaurentPolynomial.induction_on' with
    | add p q hp hq =>
      rw [map_add, hp, hq]
      simp [Finsupp.sum_add_index, add_mul]
    | C_mul_T n a =>
      rw [eval₂_C_mul_T, show (C a * T n : ℤ[T;T⁻¹]).coeff = Finsupp.single n a by
        rw [← single_eq_C_mul_T]; rfl, Finsupp.sum_single_index (by simp)]
      simp [u, Units.val_zpow_eq_zpow_val]
  rw [← h]
  simp only [jonesPolynomial, map_mul, map_sum, map_pow, map_sub, map_neg, eval₂_T, eval₂_C,
    negOnePow_writhe, zpow_one, zpow_neg_one]
  simp [u, Units.val_zpow_eq_zpow_val]

/-- The derivative in `t` at `1`. -/
theorem deriv_coeff_sum_jonesPolynomial (hD : 1 ≤ D.numComponents) :
    deriv (fun t => D.jonesPolynomial.coeff.sum fun n a => (a : ℝ) * Real.sqrt t ^ n) 1 =
      -3 * (-2 : ℝ) ^ D.numComponents * (D.totalLinkingNumber : ℝ) / 4 := by
  rw [Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (Ioi_mem_nhds one_pos) fun t ht =>
    D.coeff_sum_jonesPolynomial_eq ht)]
  have hs : HasDerivAt Real.sqrt (1 / 2 : ℝ) 1 := by
    simpa using Real.hasDerivAt_sqrt (one_ne_zero (α := ℝ))
  have hu : HasDerivAt (fun t : ℝ => -Real.sqrt t - (Real.sqrt t)⁻¹) 0 1 := by
    refine (hs.neg.sub (hs.inv (by simp))).congr_deriv ?_
    norm_num
  have hterm : ∀ (z : ℤ) (k : ℕ), HasDerivAt
      (fun t : ℝ => Real.sqrt t ^ z * (-Real.sqrt t - (Real.sqrt t)⁻¹) ^ k)
      ((z : ℝ) / 2 * (-2) ^ k) 1 := fun z k => by
    refine (((hasDerivAt_zpow z (Real.sqrt 1) (Or.inl (by simp))).comp 1 hs).mul
      (hu.pow k)).congr_deriv ?_
    norm_num
    ring
  rw [((HasDerivAt.fun_sum fun B _ => hterm _ (D.stateCircles B - 1)).const_mul _).deriv,
    totalLinkingNumber_eq_sum]
  have key := congrArg (Int.cast : ℤ → ℝ) D.two_mul_sum_exponent_mul_neg_two_pow
  push_cast at key ⊢
  have h2 : ∀ B, (-2 : ℝ) ^ (D.stateCircles B - 1) = -(-2) ^ D.stateCircles B / 2 := fun B => by
    obtain ⟨m, hm⟩ : ∃ m, D.stateCircles B = m + 1 :=
      ⟨_, (Nat.sub_add_cancel (D.one_le_stateCircles hD B)).symm⟩
    rw [hm, Nat.add_sub_cancel, pow_succ]
    ring
  simp only [h2]
  have hsq : (-1 : ℝ) ^ D.numCrossings * (-1) ^ D.numCrossings = 1 := by
    rw [← mul_pow]; norm_num
  simp only [div_mul_eq_mul_div, mul_div_assoc', ← sum_div, mul_neg, sum_neg_distrib]
  linear_combination (-(-1 : ℝ) ^ D.numCrossings / 8) * key -
    (3 * (-2 : ℝ) ^ D.numComponents * (∑ c, (D.mixedSign c : ℝ)) / 8) * hsq

end LinkDiagram

end Canon
