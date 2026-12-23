/-
The quantum invariants of surgeries on the figure-eight knot as double sums.
-/
import Canon.Published3.WRT.FigureEightSurgeryValue
import Canon.WRT.FigureEightSurgeryAsymptotics.Proofs.Value

/-!
# Surgeries on the figure-eight knot

The double sum `WRT.FigureEightAsymptotics.valueSum` of the proofs, whose summands are products of
sines, is the double sum in the official value of the quantum invariant of a surgery on the
figure-eight knot.

## Main results

In the namespace `Published3.Links.FigureEightSurgery`:

* `figureEightSurgeryValue_eq`: the official value by the sum of the proofs.
* `surgeryValue_eq`: the two values of the invariant.
-/

open Complex Finset WRT.FigureEightAsymptotics
open WRT.IsSO3Value (root)

namespace Published3.Links.FigureEightSurgery

/-- A power of the root of unity and its inverse. -/
theorem val_root_pow_add (r n : ℕ) : ((root r ^ (4 * n) : ℂˣ) : ℂ) + ((root r ^ (4 * n))⁻¹ : ℂˣ) =
    ((2 * Real.cos (4 * Real.pi * n / r) : ℝ) : ℂ) := by
  rw [Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, root, Units.val_mk0, ← exp_nat_mul,
    ← exp_neg, ofReal_mul, ofReal_cos, ofReal_ofNat, two_cos]
  push_cast
  ring_nf

/-- Habiro's cyclotomic factor for the colour `N` at the root of unity. -/
theorem cyclotomicFactor_root {r N : ℕ} (hN : N ≠ 0) (k : ℕ) :
    JonesFunction.cyclotomicFactor (root r ^ 4) (root r ^ (4 * N)) k =
      (VolumeConjecture.figureEightProd (2 * N / r) N k : ℂ) := by
  rw [JonesFunction.cyclotomicFactor, ColoredJones.sigma, Polynomial.eval_prod,
    VolumeConjecture.figureEightProd, ofReal_prod]
  refine prod_congr rfl fun j _ => ?_
  have h : ColoredJones.qSum (root r ^ 4) ((j + 1 : ℕ) : ℤ) =
      ((root r ^ (4 * (j + 1)) : ℂˣ) : ℂ) + ((root r ^ (4 * (j + 1)))⁻¹ : ℂˣ) := by
    rw [ColoredJones.qSum, Int.natAbs_natCast, pow_mul, ← inv_pow (root r ^ 4),
      Units.val_pow_eq_pow_val (root r ^ 4), Units.val_pow_eq_pow_val (root r ^ 4)⁻¹]
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
  have e : 4 * Real.pi * ((j + 1 : ℕ) : ℝ) / r =
      2 * Real.pi * (2 * N / r) * ((j + 1 : ℕ) : ℝ) / N := by
    rw [eq_div_iff hN']
    ring
  rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, h, val_root_pow_add,
    val_root_pow_add, ← ofReal_sub, VolumeConjecture.figureEightFactor, e,
    show 4 * Real.pi * N / r = 2 * Real.pi * (2 * N / r) by ring]

/-- **The double sum for surgeries on the figure-eight knot.** -/
theorem figureEightSurgeryValue_eq (r : ℕ) (p : ℤ) :
    figureEightSurgeryValue r p =
      2 / r * exp (p.sign * (3 / r + (r + 1) / 4) * Real.pi * I) * valueSum p r := by
  obtain _ | m := r
  · simp [figureEightSurgeryValue]
  rw [figureEightSurgeryValue, valueSum, sum_range_succ', Nat.add_sub_cancel]
  simp only [Nat.cast_zero, mul_zero, zero_div, Real.sin_zero, ofReal_zero, zero_mul, add_zero]
  refine congrArg _ (sum_congr rfl fun n _ => ?_)
  rw [ofReal_sum, mul_sum]
  refine sum_congr rfl fun k hk => ?_
  rw [← sin_mul_figureEightProd _ _ _ (mem_range.1 hk).le n.succ_ne_zero, ofReal_mul,
    ← cyclotomicFactor_root n.succ_ne_zero]
  have hA : (root (m + 1) : ℂ) = exp (Real.pi * I / (m + 1)) :=
    congrArg (fun z => exp (Real.pi * I / z)) (Nat.cast_succ m)
  push_cast
  rw [hA, show p * (((n : ℤ) + 1) ^ 2 - 1) = p * (n ^ 2 + 2 * n) by ring,
    mul_right_comm 2 (Real.pi : ℂ)]
  ring

/-- **The invariant of a surgery on the figure-eight knot.** -/
theorem surgeryValue_eq (r : ℕ) (p : ℤ) : surgeryValue p r = figureEightSurgeryValue r p := by
  rw [figureEightSurgeryValue_eq, surgeryValue]
  congr 3
  ring

end Published3.Links.FigureEightSurgery
