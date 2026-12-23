/-
The coefficients of the exponential of a power series in the quantum affine algebra's definition.
-/
import Canon.QuantumGroup.QuantumAffine
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The coefficients `expCoeff`

* `map_expCoeff`: algebra maps commute with the exponential coefficients;
* `expCoeff_succ`: over `ℂ` they satisfy the recursion of the derivative of an exponential;
* `expCoeff_ratio`: the exponential of `∑ ρ^m (1 - c^m) / m u^m` is `(1 - c ρ u) / (1 - ρ u)`.
-/

namespace QuantumGroup

namespace QuantumAffine

/-- Algebra maps commute with the exponential coefficients. -/
theorem map_expCoeff {A B : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]
    (f : A →ₐ[ℂ] B) (a : ℕ → A) (n : ℕ) : f (expCoeff a n) = expCoeff (fun m => f (a m)) n := by
  simp only [expCoeff, map_sum, map_smul]
  refine Finset.sum_congr rfl fun l _ => congrArg _ ?_
  rw [show f _ = (f : A →+* B) _ from rfl, ← PowerSeries.coeff_map, map_pow]
  congr 2
  ext m
  by_cases hm : m = 0 <;> simp [hm]

/-- The series without constant term that enters `expCoeff`. -/
noncomputable def logSeries (a : ℕ → ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun m => if m = 0 then 0 else a m

/-- The `l`-th power of a series without constant term has no coefficient below `l`. -/
theorem coeff_logSeries_pow {a : ℕ → ℂ} {n l : ℕ} (h : n < l) :
    PowerSeries.coeff n (logSeries a ^ l) = 0 :=
  PowerSeries.X_pow_dvd_iff.1
    (pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.2 (by simp [logSeries])) l) n h

/-- The truncated exponential `∑_{l ≤ N} A ^ l / l!`. -/
noncomputable def expSum (a : ℕ → ℂ) (N : ℕ) : PowerSeries ℂ :=
  ∑ l ∈ Finset.range (N + 1), (l.factorial : ℂ)⁻¹ • logSeries a ^ l

/-- Any long enough truncation gives the coefficient. -/
theorem coeff_expSum (a : ℕ → ℂ) {n N : ℕ} (h : n ≤ N) :
    PowerSeries.coeff n (expSum a N) = expCoeff a n := by
  simp only [expSum, map_sum, map_smul, expCoeff]
  symm
  refine Finset.sum_subset (by intro l hl; simp at hl ⊢; omega) fun l _ hl => ?_
  rw [← logSeries, coeff_logSeries_pow (by simp at hl; omega), smul_zero]

/-- The recursion of the exponential. -/
theorem expCoeff_succ (a : ℕ → ℂ) (n : ℕ) :
    ((n : ℂ) + 1) * expCoeff a (n + 1) =
      ∑ i ∈ Finset.range (n + 1), ((i : ℂ) + 1) * a (i + 1) * expCoeff a (n - i) := by
  have hd : PowerSeries.derivative ℂ (expSum a (n + 1)) =
      PowerSeries.derivative ℂ (logSeries a) * expSum a n := by
    have h0 : PowerSeries.derivative ℂ ((((0 : ℕ).factorial : ℕ) : ℂ)⁻¹ • logSeries a ^ 0) = 0 := by
      simp
    rw [expSum, Finset.sum_range_succ', map_add, h0, add_zero, map_sum, expSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Derivation.map_smul, Derivation.leibniz_pow, Nat.add_sub_cancel, smul_eq_mul, mul_comm,
      ← smul_eq_mul, ← Nat.cast_smul_eq_nsmul ℂ (l + 1), smul_smul, mul_smul_comm, smul_eq_mul,
      mul_comm (PowerSeries.derivative ℂ (logSeries a))]
    congr 1
    rw [Nat.factorial_succ]
    push_cast
    have h1 : (l.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 l.factorial_ne_zero
    have h2 : (l : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero l
    field_simp
  have := congrArg (PowerSeries.coeff n) hd
  rw [PowerSeries.coeff_derivative, coeff_expSum a le_rfl, PowerSeries.coeff_mul] at this
  rw [mul_comm, this, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [PowerSeries.coeff_derivative, coeff_expSum a (Nat.sub_le n i)]
  simp [logSeries, mul_comm (a (i + 1))]

/-- The sum of a geometric progression, times `1 - c`. -/
theorem one_sub_mul_sum_one_sub_pow (c : ℂ) (n : ℕ) :
    (1 - c) * ∑ i ∈ Finset.range n, (1 - c ^ (i + 1)) = (1 - c) * n - c * (1 - c ^ n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

/-- The exponential of `∑ ρ^m (1 - c^m) / m u^m` is `(1 - c ρ u) / (1 - ρ u)`. -/
theorem expCoeff_ratio (a : ℕ → ℂ) (ρ c : ℂ)
    (ha : ∀ m : ℕ, m ≠ 0 → (m : ℂ) * a m = ρ ^ m * (1 - c ^ m)) (n : ℕ) :
    expCoeff a n = if n = 0 then 1 else (1 - c) * ρ ^ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · simp [expCoeff]
    · apply mul_left_cancel₀ (Nat.cast_add_one_ne_zero n : (n : ℂ) + 1 ≠ 0)
      rw [expCoeff_succ, if_neg n.succ_ne_zero, Finset.sum_range_succ]
      have h1 : ∀ i ∈ Finset.range n, ((i : ℂ) + 1) * a (i + 1) * expCoeff a (n - i) =
          ρ ^ (n + 1) * ((1 - c) * (1 - c ^ (i + 1))) := by
        intro i hi
        have hi' : i < n := Finset.mem_range.1 hi
        have := ha (i + 1) i.succ_ne_zero
        push_cast at this
        rw [ih (n - i) (by omega), if_neg (by omega), this]
        have : ρ ^ (n + 1) = ρ ^ (i + 1) * ρ ^ (n - i) := by rw [← pow_add]; congr 1; omega
        rw [this]; ring
      have h2 : ((n : ℂ) + 1) * a (n + 1) * expCoeff a (n - n) = ρ ^ (n + 1) * (1 - c ^ (n + 1)) := by
        have := ha (n + 1) n.succ_ne_zero
        push_cast at this
        rw [Nat.sub_self, ih 0 (by omega), if_pos rfl, mul_one, this]
      rw [Finset.sum_congr rfl h1, h2, ← Finset.mul_sum, ← Finset.mul_sum,
        one_sub_mul_sum_one_sub_pow]
      ring

end QuantumAffine

end QuantumGroup
