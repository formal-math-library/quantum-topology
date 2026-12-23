import Canon.Lemmas.Skein.QuantumTorus
import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# Chebyshev threading in the quantum torus

For `a : Λ` with `ω a a = 0`, the symmetric element `e (n • a) + e (-(n • a))` of the quantum
torus is the Chebyshev polynomial `Polynomial.Chebyshev.C R n` (the family with `C 0 = 2`,
`C 1 = X`) evaluated at `e a + e (-a)`.
-/

namespace Skein

namespace QuantumTorus

variable {R : Type*} [CommRing R] {q : Rˣ} {Λ : Type*} [AddCommGroup Λ] {ω : Λ →+ Λ →+ ℤ}

/-- For `a` with `ω a a = 0`, multiplying `threaded (n • a)` by `threaded a` gives the sum of
the two neighbours. -/
theorem threaded_mul_threaded_zsmul (a : Λ) (h : ω a a = 0) (n : ℤ) :
    threaded q ω a * threaded q ω (n • a) =
      threaded q ω ((n + 1) • a) + threaded q ω ((n - 1) • a) := by
  have h0 : ω a (n • a) = 0 := by simp [h]
  rw [threaded_mul_threaded, h0, neg_zero, zpow_zero, Units.val_one, one_smul, one_smul,
    ← threaded_neg (a - n • a)]
  congr 2
  · rw [add_smul, one_smul, add_comm]
  · rw [sub_smul, one_smul, neg_sub]

/-- Chebyshev threading in the quantum torus: for `a` with `ω a a = 0`, the symmetric element
at `n • a` is the Chebyshev polynomial `C n` (normalised by `C 0 = 2`, `C 1 = X`) evaluated at
the symmetric element at `a`. -/
theorem threaded_zsmul (a : Λ) (h : ω a a = 0) (n : ℤ) :
    threaded q ω (n • a) =
      Polynomial.aeval (threaded q ω a) (Polynomial.Chebyshev.C R n) := by
  induction n using Polynomial.Chebyshev.induct' with
  | zero => rw [zero_smul, threaded_zero, Polynomial.Chebyshev.C_zero, map_ofNat]
  | one => simp
  | add_two n ih1 ih0 =>
    have key := threaded_mul_threaded_zsmul (q := q) a h (n + 1)
    rw [add_sub_cancel_right] at key
    rw [Polynomial.Chebyshev.C_add_two, map_sub, map_mul, Polynomial.aeval_X, ← ih1, ← ih0, key,
      add_assoc, one_add_one_eq_two]
    exact (add_sub_cancel_right (threaded q ω ((↑n + 2 : ℤ) • a)) (threaded q ω ((n : ℤ) • a))).symm
  | neg n ih => rw [neg_smul, threaded_neg, ih, Polynomial.Chebyshev.C_neg]

end QuantumTorus

end Skein
