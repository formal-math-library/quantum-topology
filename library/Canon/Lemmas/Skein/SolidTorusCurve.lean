/-
Three-term recurrences in the skein module of the solid torus.
-/
import Canon.Lemmas.Skein.LensTensor

/-!
# Lemmas on three-term recurrences in the skein module of the solid torus

The classes of the curves `(p, q)_T` in the skein module of the solid torus, weighted by
`A^(pq)`, satisfy the recurrence `w_p = α · w_{p-1} - w_{p-2}` in `p`, with `α = (1, 0)_T`.  A
sequence indexed by the natural numbers is determined by such a recurrence and its first two
terms.

Main results:

* `Skein.eq_of_nat_three_term`: two sequences with the same recurrence and first terms agree.
* `Skein.weighted_class_zero`, `Skein.weighted_class_one`: the weighted classes for `p = 0, 1`.
* `Skein.weighted_class_recurrence`: the recurrence of the weighted classes, for every integer.
-/

namespace Skein

open QuantumTorus

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- A sequence in an abelian group is determined by a three-term recurrence
`u (n + 2) = T (u (n + 1)) - u n` and its first two terms. -/
theorem eq_of_nat_three_term {N : Type*} [AddCommGroup N] (T : N → N) (u v : ℕ → N)
    (hu : ∀ n, u (n + 2) = T (u (n + 1)) - u n) (hv : ∀ n, v (n + 2) = T (v (n + 1)) - v n)
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) (n : ℕ) : u n = v n := by
  induction n using Nat.twoStepInduction with
  | zero => exact h0
  | one => exact h1
  | more n ih0 ih1 => rw [hu, hv, ih0, ih1]

/-- The weighted class for `p = 0`: the class of `(0, q)_T` is `(-A²)^q + (-A⁻²)^q` times the
empty link. -/
theorem weighted_class_zero (q : ℤ) :
    ((A ^ ((0 : ℤ) * q) : Rˣ) : R) • solidTorusClass R A (threaded A detForm (0, q))
      = ((((-A ^ 2) ^ q : Rˣ) : R) + (((-A⁻¹ ^ 2) ^ q : Rˣ) : R)) • solidTorusClass R A 1 := by
  rw [zero_mul, zpow_zero, Units.val_one, one_smul, solidTorusClass_threaded_zero]

/-- The weighted class for `p = 1`: `A^q` times the class of `(1, q)_T` is `(-A⁻²)^q` times the
class of the longitude. -/
theorem weighted_class_one (q : ℤ) :
    ((A ^ ((1 : ℤ) * q) : Rˣ) : R) • solidTorusClass R A (threaded A detForm (1, q))
      = (((-A⁻¹ ^ 2) ^ q : Rˣ) : R) • solidTorusClass R A (threaded A detForm (1, 0)) := by
  rw [one_mul, solidTorusClass_threaded_one, smul_smul, ← Units.val_mul]
  congr 2
  rw [← mul_zpow]
  congr 1
  rw [mul_neg, neg_inj]
  group

/-- The recurrence of the weighted classes `w_p = A^(pq) (p, q)_T`, for every integer `p`:
`w_p = α · w_{p-1} - w_{p-2}`. -/
theorem weighted_class_recurrence (p q : ℤ) :
    ((A ^ (p * q) : Rˣ) : R) • solidTorusClass R A (threaded A detForm (p, q))
      = threaded A detForm (1, 0) • (((A ^ ((p - 1) * q) : Rˣ) : R) •
          solidTorusClass R A (threaded A detForm (p - 1, q)))
        - ((A ^ ((p - 2) * q) : Rˣ) : R) • solidTorusClass R A (threaded A detForm (p - 2, q)) := by
  rw [longitude_smul_weighted_class, add_sub_cancel_right]

end Skein
