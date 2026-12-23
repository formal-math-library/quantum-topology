import Canon.Lemmas.RingTheory.GradedCompletionLogExp
import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# The logarithm from the recursion of Euler

In a commutative graded completion `d` times the term of degree `d` of `exp x` is the sum over
`i + k = d` of `i` times the term of degree `i` of `x` times the term of degree `k` of `exp x`.
This recursion and the term `1` of degree zero determine the exponential, so it computes
logarithms.

## Main results

* `GradedCompletion.euler_exp`;
* `GradedCompletion.log_eq_of_euler`.
-/

open PowerSeries

namespace GradedCompletion

variable {R A : Type*} [CommRing R] [Algebra ℚ R] [CommRing A] [Algebra R A]
  {𝒜 : ℕ → Submodule R A} [SetLike.GradedMonoid 𝒜]

/-- The Euler operator multiplies the coefficient of degree `d` by `d`. -/
theorem coeff_X_mul_derivative (f : PowerSeries A) (d : ℕ) :
    coeff d (X * d⁄dX A f) = (d : A) * coeff d f := by
  cases d with
  | zero => simp
  | succ d => rw [coeff_succ_X_mul, coeff_derivative, Nat.cast_succ, mul_comm]

/-- The recursion of Euler for the exponential. -/
theorem euler_exp {x : GradedCompletion 𝒜} (hx : component 𝒜 0 x = 0) (d : ℕ) :
    (d : R) • component 𝒜 d (exp x) =
      ∑ p ∈ Finset.antidiagonal d, (p.1 : R) • (component 𝒜 p.1 x * component 𝒜 p.2 (exp x)) := by
  cases d with
  | zero => simp
  | succ m =>
    set f : PowerSeries A := (x : PowerSeries A)
    let c : ℕ → R := fun n => algebraMap ℚ R ((n.factorial : ℚ)⁻¹)
    have hc : ∀ n, c (n + 1) * ((n + 1 : ℕ) : R) = c n := fun n => by
      simp only [c]
      rw [← map_natCast (algebraMap ℚ R), ← map_mul]
      congr 1
      have h1 : ((n + 1 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      rw [Nat.factorial_succ, Nat.cast_mul, mul_inv, mul_comm (((n + 1 : ℕ) : ℚ))⁻¹, mul_assoc,
        inv_mul_cancel₀ h1, mul_one]
    set P : PowerSeries A := ∑ n ∈ Finset.range (m + 1), c n • f ^ n
    have hstep : ((m + 1 : ℕ) : R) • component 𝒜 (m + 1) (exp x) =
        coeff (m + 1) (X * d⁄dX A f * P) := by
      rw [component_exp, Finset.sum_range_succ']
      have h0 : coeff (m + 1) ((x ^ 0 : GradedCompletion 𝒜) : PowerSeries A) = 0 := by simp
      rw [component_apply, h0, smul_zero, add_zero, Finset.smul_sum, Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [component_apply, SubmonoidClass.coe_pow, mul_smul_comm, coeff_smul, smul_comm]
      have h := coeff_X_mul_derivative (f ^ (n + 1)) (m + 1)
      rw [derivative_pow, Nat.add_sub_cancel,
        show X * (((n + 1 : ℕ) : PowerSeries A) * f ^ n * d⁄dX A f) =
          ((n + 1 : ℕ) : PowerSeries A) * (X * d⁄dX A f * f ^ n) by ring] at h
      change algebraMap ℚ R _ • ((m + 1 : ℕ) : R) • coeff (m + 1) (f ^ (n + 1)) = _
      rw [← hc n, mul_smul, Algebra.smul_def ((m + 1 : ℕ) : R), map_natCast, ← h,
        ← map_natCast (C : A →+* PowerSeries A), coeff_C_mul, Algebra.smul_def ((n + 1 : ℕ) : R),
        map_natCast]
    rw [hstep, coeff_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [coeff_X_mul_derivative, Algebra.smul_def, map_natCast, component_apply, mul_assoc]
    rcases Nat.eq_zero_or_pos p.1 with h | h
    · simp [h]
    have hp' := Finset.mem_antidiagonal.1 hp
    rw [component_apply, coeff_exp_of_le hx (show p.2 ≤ m by omega)]

/-- A series with term `1` in degree zero that satisfies the recursion of Euler for `x` has
logarithm `x`. -/
theorem log_eq_of_euler [Module.IsTorsionFree R A] [CharZero R] [IsDomain R]
    {g x : GradedCompletion 𝒜} (hg : component 𝒜 0 g = 1) (hx : component 𝒜 0 x = 0)
    (h : ∀ d : ℕ, (d : R) • component 𝒜 d g =
      ∑ p ∈ Finset.antidiagonal d, (p.1 : R) • (component 𝒜 p.1 x * component 𝒜 p.2 g)) :
    log g = x := by
  have he : g = exp x := by
    refine GradedCompletion.ext fun d => ?_
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · rw [hg, component_zero_exp]
      · have hd0 : (d : R) ≠ 0 := Nat.cast_ne_zero.2 hd.ne'
        refine (smul_right_injective A hd0) ?_
        change (d : R) • component 𝒜 d g = (d : R) • component 𝒜 d (exp x)
        rw [h, euler_exp hx]
        refine Finset.sum_congr rfl fun p hp => ?_
        rcases Nat.eq_zero_or_pos p.1 with h1 | h1
        · simp [h1]
        · rw [ih p.2 (by have := Finset.mem_antidiagonal.1 hp; omega)]
  rw [he, log_exp hx]

end GradedCompletion
