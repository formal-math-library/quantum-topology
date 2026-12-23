/-
The value of the Chebyshev polynomial at the class of a trivial knot, at a root of unity.
-/
import Canon.Lemmas.Skein.Chebyshev
import Canon.Lemmas.Skein.TwicePuncturedDisc.ChebyshevAssembly
import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# The Chebyshev polynomial at the value of a trivial knot

In the skein module at the parameter `ξ` a trivial framed knot has the value `-(ξ² + ξ⁻²)`.  When
`ξ ^ 4` is a primitive `N`-th root of unity, the Chebyshev polynomial `T_N` takes there the value
`-(ε² + ε⁻²)` of a trivial knot at the parameter `ε = ξ ^ N²`.
-/

open Polynomial

namespace Skein

/-- If `ξ ^ 4` is a primitive `N`-th root of unity with `N ≥ 1` and `ε = ξ ^ N²`, then the
Chebyshev polynomial `T_N` takes the value `-(ε² + ε⁻²)` at `-(ξ² + ξ⁻²)`: threading `T_N` along a
trivial knot at the parameter `ξ` gives the value of a trivial knot at the parameter `ε`. -/
theorem eval_chebyshev_neg_sq_add_inv_sq {N : ℕ} (hN : 0 < N) (ξ : ℂˣ)
    (hξ : IsPrimitiveRoot ((ξ : ℂ) ^ 4) N) :
    (Chebyshev.C ℂ N).eval (-((ξ : ℂ) * (ξ : ℂ) + ((ξ⁻¹ : ℂˣ) : ℂ) * ((ξ⁻¹ : ℂˣ) : ℂ))) =
      -(((ξ ^ N ^ 2 : ℂˣ) : ℂ) * ((ξ ^ N ^ 2 : ℂˣ) : ℂ) +
        (((ξ ^ N ^ 2)⁻¹ : ℂˣ) : ℂ) * (((ξ ^ N ^ 2)⁻¹ : ℂˣ) : ℂ)) := by
  set x : ℂ := (ξ : ℂ) with hx
  have hx0 : x ≠ 0 := ξ.ne_zero
  have h := TwicePuncturedDisc.neg_one_pow_mul_pow_eq hN hξ
  have hab : -(x * x) * -(x⁻¹ * x⁻¹) = 1 := by field_simp
  have key := Chebyshev.eval_C_add_of_mul_eq_one hab N
  have hsq : ((-1 : ℂ) ^ N) * ((-1 : ℂ) ^ N) = 1 := by
    rw [← mul_pow]
    norm_num
  have e1 : (-(x * x)) ^ N = (-1) ^ N * x ^ (2 * N) := by
    rw [neg_pow (x * x) N]
    ring
  have e2 : (-(x⁻¹ * x⁻¹)) ^ N = (-1) ^ N * (x ^ (2 * N))⁻¹ := by
    rw [neg_pow (x⁻¹ * x⁻¹) N, ← mul_inv, inv_pow]
    congr 2
    ring
  have hne : x ^ (2 * N) ≠ 0 := pow_ne_zero _ hx0
  have hne' : x ^ (2 * N ^ 2) ≠ 0 := pow_ne_zero _ hx0
  have h1 : (-1 : ℂ) ^ N * x ^ (2 * N) = -x ^ (2 * N ^ 2) := by
    linear_combination (-1 : ℂ) ^ N * h - x ^ (2 * N ^ 2) * hsq
  have h2 : (-1 : ℂ) ^ N * (x ^ (2 * N))⁻¹ = -(x ^ (2 * N ^ 2))⁻¹ := by
    field_simp
    linear_combination h
  have e3 : ((ξ ^ N ^ 2 : ℂˣ) : ℂ) = x ^ N ^ 2 := by simp [hx]
  have e4 : (((ξ ^ N ^ 2)⁻¹ : ℂˣ) : ℂ) = (x ^ N ^ 2)⁻¹ := by simp [hx]
  have e5 : ((ξ⁻¹ : ℂˣ) : ℂ) = x⁻¹ := by simp [hx]
  rw [e3, e4, e5, show -(x * x + x⁻¹ * x⁻¹) = -(x * x) + -(x⁻¹ * x⁻¹) by ring, key, e1, e2, h1, h2,
    ← mul_inv, ← pow_add]
  ring_nf

end Skein
