import Canon.QuantumGroup.QNumber
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Identities for quantum integers, factorials and Gaussian binomials

The working rules for `QuantumGroup.qInt`, `QuantumGroup.qFactorial` and
`QuantumGroup.qBinomial`: recursions, the product with `v - v⁻¹`, the quotient forms over a
field, the two forms of Pascal's rule, symmetry, the factorial formula, the values at `v = 1`,
invariance under `v ↦ v⁻¹` and compatibility with ring homomorphisms.
-/

namespace QuantumGroup

variable {R : Type*} [CommRing R] (v : Rˣ)

/-- The underlying element of a power of a unit with a sum as exponent. -/
theorem val_zpow_add (a b : ℤ) :
    ((v ^ (a + b) : Rˣ) : R) = ((v ^ a : Rˣ) : R) * ((v ^ b : Rˣ) : R) := by
  rw [zpow_add, Units.val_mul]

/-- A power of a unit times the power with the opposite exponent is `1`. -/
theorem val_zpow_mul_neg (a : ℤ) : ((v ^ a : Rˣ) : R) * ((v ^ (-a) : Rˣ) : R) = 1 := by
  rw [← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one]

/-- Multiplying a power of a unit by the unit raises the exponent by one. -/
theorem val_mul_val_zpow (a : ℤ) : (v : R) * ((v ^ a : Rˣ) : R) = ((v ^ (a + 1) : Rˣ) : R) := by
  rw [zpow_add_one, Units.val_mul, mul_comm]

/-- Multiplying a power of a unit by its inverse lowers the exponent by one. -/
theorem val_inv_mul_val_zpow (a : ℤ) :
    ((v⁻¹ : Rˣ) : R) * ((v ^ a : Rˣ) : R) = ((v ^ (a - 1) : Rˣ) : R) := by
  rw [zpow_sub_one, Units.val_mul, mul_comm]

/-- Powers of a unit with equal exponents are equal. -/
theorem val_zpow_congr {a b : ℤ} (h : a = b) : ((v ^ a : Rˣ) : R) = ((v ^ b : Rˣ) : R) := by
  rw [h]

/-- The quantum integer of a natural number is the balanced sum of powers. -/
theorem qInt_natCast (n : ℕ) :
    qInt v (n : ℤ) = ∑ i ∈ Finset.range n, ((v ^ ((n : ℤ) - 1 - 2 * (i : ℤ)) : Rˣ) : R) := by
  rcases Nat.eq_zero_or_pos n with rfl | h
  · simp [qInt]
  · have : ((n : ℤ)).sign = 1 := Int.sign_eq_one_of_pos (by exact_mod_cast h)
    simp [qInt, this]

/-- `[-n] = -[n]`. -/
theorem qInt_neg (n : ℤ) : qInt v (-n) = -qInt v n := by
  simp [qInt, Int.sign_neg]

/-- `[0] = 0`. -/
@[simp]
theorem qInt_zero : qInt v 0 = 0 := by
  simp [qInt]

/-- `[1] = 1`. -/
@[simp]
theorem qInt_one : qInt v 1 = 1 := by
  simp [qInt]

/-- First recursion on natural numbers: `[n + 1] = v * [n] + v ^ (-n)`. -/
theorem qInt_natCast_succ (n : ℕ) :
    qInt v ((n : ℤ) + 1) = (v : R) * qInt v (n : ℤ) + ((v ^ (-(n : ℤ)) : Rˣ) : R) := by
  have h := qInt_natCast v (n + 1)
  push_cast at h
  rw [h, qInt_natCast, Finset.sum_range_succ, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [val_mul_val_zpow]
    exact val_zpow_congr v (by ring)
  · exact val_zpow_congr v (by ring)

/-- Second recursion on natural numbers: `[n + 1] = v⁻¹ * [n] + v ^ n`. -/
theorem qInt_natCast_succ' (n : ℕ) :
    qInt v ((n : ℤ) + 1) = ((v⁻¹ : Rˣ) : R) * qInt v (n : ℤ) + ((v ^ (n : ℤ) : Rˣ) : R) := by
  have h := qInt_natCast v (n + 1)
  push_cast at h
  rw [h, qInt_natCast, Finset.sum_range_succ', Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [val_inv_mul_val_zpow]
    exact val_zpow_congr v (by push_cast; ring)
  · exact val_zpow_congr v (by push_cast; ring)

/-- The defining property: `(v - v⁻¹) * [n] = v ^ n - v ^ (-n)`. -/
theorem sub_inv_mul_qInt (n : ℤ) :
    ((v : R) - ((v⁻¹ : Rˣ) : R)) * qInt v n = ((v ^ n : Rˣ) : R) - ((v ^ (-n) : Rˣ) : R) := by
  have key : ∀ m : ℕ, ((v : R) - ((v⁻¹ : Rˣ) : R)) * qInt v (m : ℤ) =
      ((v ^ (m : ℤ) : Rˣ) : R) - ((v ^ (-(m : ℤ)) : Rˣ) : R) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have h1 := qInt_natCast_succ v m
      have h2 := qInt_natCast_succ' v m
      have e1 : ((v ^ ((m : ℤ) + 1) : Rˣ) : R) = (v : R) * ((v ^ (m : ℤ) : Rˣ) : R) := by
        rw [val_mul_val_zpow]
      have e2 : ((v ^ (-((m : ℤ) + 1)) : Rˣ) : R) =
          ((v⁻¹ : Rˣ) : R) * ((v ^ (-(m : ℤ)) : Rˣ) : R) := by
        rw [val_inv_mul_val_zpow]
        exact val_zpow_congr v (by ring)
      push_cast
      rw [e1, e2]
      linear_combination (v : R) * h2 - ((v⁻¹ : Rˣ) : R) * h1
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · exact key m
  · rw [qInt_neg, mul_neg, key m, neg_neg]
    ring

/-- Product of two powers of a unit whose exponents add up to a given integer. -/
theorem val_zpow_mul_val_zpow {a b c : ℤ} (h : a + b = c) :
    ((v ^ a : Rˣ) : R) * ((v ^ b : Rˣ) : R) = ((v ^ c : Rˣ) : R) := by
  rw [← h, val_zpow_add]

/-- The power of a unit with exponent `-1` is its inverse. -/
theorem val_zpow_neg_one' : ((v ^ (-1 : ℤ) : Rˣ) : R) = ((v⁻¹ : Rˣ) : R) := by
  rw [zpow_neg_one]

/-- First recursion: `[n + 1] = v * [n] + v ^ (-n)` for every integer `n`. -/
theorem qInt_add_one (n : ℤ) :
    qInt v (n + 1) = (v : R) * qInt v n + ((v ^ (-n) : Rˣ) : R) := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · exact qInt_natCast_succ v m
  · rcases m with _ | m
    · simp
    · have h1 : (-(((m + 1 : ℕ) : ℤ)) + 1) = -(m : ℤ) := by push_cast; ring
      have h2 := qInt_natCast_succ' v m
      have h3 : (v : R) * ((v⁻¹ : Rˣ) : R) = 1 := by simp
      have h4 : (v : R) * ((v ^ (m : ℤ) : Rˣ) : R) = ((v ^ (-(-(((m + 1 : ℕ) : ℤ)))) : Rˣ) : R) := by
        rw [val_mul_val_zpow]
        exact val_zpow_congr v (by push_cast; ring)
      rw [h1, qInt_neg, qInt_neg, ← h4]
      push_cast
      rw [h2]
      linear_combination (qInt v (m : ℤ)) * h3

/-- Second recursion: `[n + 1] = v⁻¹ * [n] + v ^ n` for every integer `n`. -/
theorem qInt_add_one' (n : ℤ) :
    qInt v (n + 1) = ((v⁻¹ : Rˣ) : R) * qInt v n + ((v ^ n : Rˣ) : R) := by
  have h1 := qInt_add_one v n
  have h2 := sub_inv_mul_qInt v n
  linear_combination h1 + h2

/-- Downward recursion: `[n - 1] = v⁻¹ * [n] - v ^ (-n)`. -/
theorem qInt_sub_one (n : ℤ) :
    qInt v (n - 1) = ((v⁻¹ : Rˣ) : R) * qInt v n - ((v ^ (-n) : Rˣ) : R) := by
  have h1 := qInt_add_one v (n - 1)
  rw [sub_add_cancel] at h1
  have h3 : ((v⁻¹ : Rˣ) : R) * (v : R) = 1 := by simp
  have h4 : ((v⁻¹ : Rˣ) : R) * ((v ^ (-(n - 1)) : Rˣ) : R) = ((v ^ (-n) : Rˣ) : R) := by
    rw [val_inv_mul_val_zpow]
    exact val_zpow_congr v (by ring)
  linear_combination (-((v⁻¹ : Rˣ) : R)) * h1 - (qInt v (n - 1)) * h3 - h4

/-- Downward recursion: `[n - 1] = v * [n] - v ^ n`. -/
theorem qInt_sub_one' (n : ℤ) :
    qInt v (n - 1) = (v : R) * qInt v n - ((v ^ n : Rˣ) : R) := by
  have h1 := qInt_add_one' v (n - 1)
  rw [sub_add_cancel] at h1
  have h3 : (v : R) * ((v⁻¹ : Rˣ) : R) = 1 := by simp
  have h4 : (v : R) * ((v ^ (n - 1) : Rˣ) : R) = ((v ^ n : Rˣ) : R) := by
    rw [val_mul_val_zpow]
    exact val_zpow_congr v (by ring)
  linear_combination (-(v : R)) * h1 - (qInt v (n - 1)) * h3 - h4

/-- Addition rule: `[m + n] = v ^ n * [m] + v ^ (-m) * [n]`. -/
theorem qInt_add (m n : ℤ) :
    qInt v (m + n) = ((v ^ n : Rˣ) : R) * qInt v m + ((v ^ (-m) : Rˣ) : R) * qInt v n := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have h1 := qInt_add_one v (m + k)
    have h2 := qInt_add_one v (k : ℤ)
    have e1 : (v : R) * ((v ^ (k : ℤ) : Rˣ) : R) = ((v ^ ((k : ℤ) + 1) : Rˣ) : R) :=
      val_mul_val_zpow v _
    have e2 : ((v ^ (-m) : Rˣ) : R) * ((v ^ (-(k : ℤ)) : Rˣ) : R) = ((v ^ (-(m + k)) : Rˣ) : R) :=
      val_zpow_mul_val_zpow v (by ring)
    rw [← add_assoc, h1, ih, h2]
    linear_combination (qInt v m) * e1 - e2
  | pred k ih =>
    have h1 := qInt_sub_one v (m + -(k : ℤ))
    have h2 := qInt_sub_one v (-(k : ℤ))
    have e1 : ((v⁻¹ : Rˣ) : R) * ((v ^ (-(k : ℤ)) : Rˣ) : R) = ((v ^ (-(k : ℤ) - 1) : Rˣ) : R) :=
      val_inv_mul_val_zpow v _
    have e2 : ((v ^ (-m) : Rˣ) : R) * ((v ^ (-(-(k : ℤ))) : Rˣ) : R) =
        ((v ^ (-(m + -(k : ℤ))) : Rˣ) : R) :=
      val_zpow_mul_val_zpow v (by ring)
    rw [← add_sub_assoc, h1, ih, h2]
    linear_combination (qInt v m) * e1 + e2

/-- Addition rule, second form: `[m + n] = v ^ (-n) * [m] + v ^ m * [n]`. -/
theorem qInt_add' (m n : ℤ) :
    qInt v (m + n) = ((v ^ (-n) : Rˣ) : R) * qInt v m + ((v ^ m : Rˣ) : R) * qInt v n := by
  rw [add_comm m n, qInt_add]
  ring

/-- `[2] = v + v⁻¹`. -/
theorem qInt_two : qInt v 2 = (v : R) + ((v⁻¹ : Rˣ) : R) := by
  have h := qInt_add_one v 1
  rw [qInt_one, val_zpow_neg_one'] at h
  rw [show (2 : ℤ) = 1 + 1 from rfl, h]
  ring

/-- `[-1] = -1`. -/
theorem qInt_neg_one : qInt v (-1) = -1 := by
  rw [qInt_neg, qInt_one]

/-- Chebyshev recursion: `[2] * [n] = [n + 1] + [n - 1]`. -/
theorem qInt_two_mul (n : ℤ) : qInt v 2 * qInt v n = qInt v (n + 1) + qInt v (n - 1) := by
  rw [qInt_two, qInt_add_one, qInt_sub_one]
  ring

/-- The quantum integers at `v⁻¹` and at `v` agree. -/
theorem qInt_inv (n : ℤ) : qInt v⁻¹ n = qInt v n := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [qInt_add_one, qInt_add_one', ih]
    congr 1
    rw [inv_zpow, ← zpow_neg, neg_neg]
  | pred k ih =>
    rw [qInt_sub_one, qInt_sub_one', ih, inv_inv]
    congr 1
    rw [inv_zpow, ← zpow_neg, neg_neg]

/-- At `v = 1` the quantum integer `[n]` is the integer `n`. -/
theorem qInt_one_unit (n : ℤ) : qInt (1 : Rˣ) n = (n : R) := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih => rw [qInt_add_one, ih]; simp
  | pred k ih => rw [qInt_sub_one, ih]; simp

/-- Ring homomorphisms carry quantum integers to quantum integers. -/
theorem map_qInt {S : Type*} [CommRing S] (f : R →+* S) (n : ℤ) :
    f (qInt v n) = qInt (Units.map (f : R →* S) v) n := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [qInt_add_one, qInt_add_one, map_add, map_mul, ih, ← map_zpow]
    rfl
  | pred k ih =>
    rw [qInt_sub_one, qInt_sub_one, map_sub, map_mul, ih, ← map_zpow, ← map_inv]
    rfl

/-- Over a field in which `v - v⁻¹` does not vanish, the quantum integer is the quotient
`(v ^ n - v ^ (-n)) / (v - v⁻¹)`. -/
theorem qInt_eq_div {K : Type*} [Field K] (v : Kˣ) (hv : (v : K) - (v : K)⁻¹ ≠ 0) (n : ℤ) :
    qInt v n = ((v : K) ^ n - (v : K) ^ (-n)) / ((v : K) - (v : K)⁻¹) := by
  rw [eq_div_iff hv, mul_comm]
  have h := sub_inv_mul_qInt v n
  simpa using h

/-- Three-term identity: `[a] * [b - c] + [b] * [c - a] + [c] * [a - b] = 0`. -/
theorem qInt_mul_qInt_sub_cyclic (a b c : ℤ) :
    qInt v a * qInt v (b - c) + qInt v b * qInt v (c - a) + qInt v c * qInt v (a - b) = 0 := by
  have h1 := qInt_add v b (-c)
  have h2 := qInt_add v c (-a)
  have h3 := qInt_add v a (-b)
  rw [qInt_neg] at h1 h2 h3
  rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, h1, h2, h3]
  ring

/-! ### Quantum factorials -/

/-- `[0]! = 1`. -/
@[simp]
theorem qFactorial_zero : qFactorial v 0 = 1 := by
  simp [qFactorial]

/-- `[n + 1]! = [n]! * [n + 1]`. -/
theorem qFactorial_succ (n : ℕ) :
    qFactorial v (n + 1) = qFactorial v n * qInt v ((n : ℤ) + 1) := by
  simp [qFactorial, Finset.prod_range_succ]

/-- `[1]! = 1`. -/
@[simp]
theorem qFactorial_one : qFactorial v 1 = 1 := by
  simp [qFactorial_succ]

/-- `[2]! = v + v⁻¹`. -/
theorem qFactorial_two : qFactorial v 2 = (v : R) + ((v⁻¹ : Rˣ) : R) := by
  have h := qInt_two v
  rw [qFactorial_succ, qFactorial_one, one_mul]
  exact h

/-- The quantum factorials at `v⁻¹` and at `v` agree. -/
theorem qFactorial_inv (n : ℕ) : qFactorial v⁻¹ n = qFactorial v n := by
  simp [qFactorial, qInt_inv]

/-- At `v = 1` the quantum factorial is the ordinary factorial. -/
theorem qFactorial_one_unit (n : ℕ) : qFactorial (1 : Rˣ) n = (n.factorial : R) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [qFactorial_succ, ih, qInt_one_unit, Nat.factorial_succ]
    push_cast
    ring

/-- Ring homomorphisms carry quantum factorials to quantum factorials. -/
theorem map_qFactorial {S : Type*} [CommRing S] (f : R →+* S) (n : ℕ) :
    f (qFactorial v n) = qFactorial (Units.map (f : R →* S) v) n := by
  simp [qFactorial, map_prod, map_qInt]

/-! ### Gaussian binomial coefficients -/

/-- The coefficient of `n` over `0` is `1`. -/
@[simp]
theorem qBinomial_zero_right (n : ℕ) : qBinomial v n 0 = 1 := by
  cases n <;> rfl

/-- The coefficient of `0` over `k + 1` is `0`. -/
@[simp]
theorem qBinomial_zero_succ (k : ℕ) : qBinomial v 0 (k + 1) = 0 := by
  rw [qBinomial]

/-- Pascal's rule, first form. -/
theorem qBinomial_succ_succ (n k : ℕ) :
    qBinomial v (n + 1) (k + 1) =
      ((v ^ (-((k : ℤ) + 1)) : Rˣ) : R) * qBinomial v n (k + 1) +
        ((v ^ ((n : ℤ) - (k : ℤ)) : Rˣ) : R) * qBinomial v n k :=
  rfl

/-- The coefficient of `n` over `k` vanishes for `k > n`. -/
theorem qBinomial_eq_zero_of_lt {n k : ℕ} (h : n < k) : qBinomial v n k = 0 := by
  induction n generalizing k with
  | zero =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp h)
    rfl
  | succ n ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp (Nat.zero_lt_of_lt h))
    rw [qBinomial_succ_succ, ih (Nat.lt_of_succ_lt_succ h),
      ih (Nat.lt_succ_of_lt (Nat.lt_of_succ_lt_succ h))]
    simp

/-- The coefficient of `n` over `n` is `1`. -/
@[simp]
theorem qBinomial_self (n : ℕ) : qBinomial v n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [qBinomial_succ_succ, ih, qBinomial_eq_zero_of_lt v (Nat.lt_succ_self n)]
    simp

/-- The coefficient of `n` over `1` is `[n]`. -/
theorem qBinomial_one_right (n : ℕ) : qBinomial v n 1 = qInt v (n : ℤ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := qInt_add_one' v (n : ℤ)
    rw [show (1 : ℕ) = 0 + 1 from rfl, qBinomial_succ_succ, qBinomial_zero_right]
    rw [show (0 + 1 : ℕ) = 1 from rfl, ih]
    push_cast
    rw [h, val_zpow_neg_one']
    simp

/-- Absorption: `[k + 1] * (n over k + 1) = [n - k] * (n over k)`. -/
theorem qInt_mul_qBinomial_succ (n k : ℕ) :
    qInt v ((k : ℤ) + 1) * qBinomial v n (k + 1) =
      qInt v ((n : ℤ) - (k : ℤ)) * qBinomial v n k := by
  induction n generalizing k with
  | zero =>
    rcases k with _ | k
    · simp
    · simp
  | succ n ih =>
    rcases k with _ | k
    · have h := qInt_add_one' v (n : ℤ)
      have h1 := qBinomial_one_right v (n + 1)
      rw [show (0 + 1 : ℕ) = 1 from rfl, h1]
      simp
    · have hk := ih k
      have hk1 := ih (k + 1)
      have a1 := qInt_add' v ((n : ℤ) - (k : ℤ)) ((k : ℤ) + 1)
      have a2 := qInt_add' v ((n : ℤ) - ((k : ℤ) + 1)) ((k : ℤ) + 1 + 1)
      have e1 : (n : ℤ) - (k : ℤ) + ((k : ℤ) + 1) = (n : ℤ) + 1 := by ring
      have e2 : (n : ℤ) - ((k : ℤ) + 1) + ((k : ℤ) + 1 + 1) = (n : ℤ) + 1 := by ring
      rw [e1] at a1
      rw [e2] at a2
      rw [qBinomial_succ_succ v n (k + 1), qBinomial_succ_succ v n k]
      push_cast at hk1 ⊢
      have e3 : ((n : ℤ) + 1 - ((k : ℤ) + 1)) = (n : ℤ) - (k : ℤ) := by ring
      rw [e3]
      linear_combination (((v ^ (-((k : ℤ) + 1 + 1)) : Rˣ) : R)) * hk1
        - (qBinomial v n (k + 1)) * a2 + (qBinomial v n (k + 1)) * a1
        + (((v ^ ((n : ℤ) - (k : ℤ)) : Rˣ) : R)) * hk

/-- Pascal's rule, second form. -/
theorem qBinomial_succ_succ' (n k : ℕ) :
    qBinomial v (n + 1) (k + 1) =
      ((v ^ ((k : ℤ) + 1) : Rˣ) : R) * qBinomial v n (k + 1) +
        ((v ^ (-((n : ℤ) - (k : ℤ))) : Rˣ) : R) * qBinomial v n k := by
  have s1 := sub_inv_mul_qInt v ((k : ℤ) + 1)
  have s2 := sub_inv_mul_qInt v ((n : ℤ) - (k : ℤ))
  have ab := qInt_mul_qBinomial_succ v n k
  rw [qBinomial_succ_succ]
  linear_combination (qBinomial v n (k + 1)) * s1 - (qBinomial v n k) * s2
    - ((v : R) - ((v⁻¹ : Rˣ) : R)) * ab

/-- Factorial formula: for `k ≤ n`, `(n over k) * ([k]! * [n - k]!) = [n]!`. -/
theorem qBinomial_mul_qFactorial {n k : ℕ} (h : k ≤ n) :
    qBinomial v n k * (qFactorial v k * qFactorial v (n - k)) = qFactorial v n := by
  induction k with
  | zero => simp
  | succ k ih =>
    have ih' := ih (Nat.le_of_succ_le h)
    have ab := qInt_mul_qBinomial_succ v n k
    obtain ⟨m, rfl⟩ : ∃ m, n = k + 1 + m := ⟨n - (k + 1), by omega⟩
    have e1 : k + 1 + m - (k + 1) = m := by omega
    have e2 : k + 1 + m - k = m + 1 := by omega
    have e3 : ((k + 1 + m : ℕ) : ℤ) - (k : ℤ) = (m : ℤ) + 1 := by push_cast; ring
    rw [e2, qFactorial_succ] at ih'
    rw [e3] at ab
    rw [e1, qFactorial_succ]
    linear_combination ih' + (qFactorial v k * qFactorial v m) * ab

/-- Over a field, the Gaussian binomial coefficient is the quotient of quantum factorials,
provided the denominator does not vanish. -/
theorem qBinomial_eq_div {K : Type*} [Field K] (v : Kˣ) {n k : ℕ} (h : k ≤ n)
    (h0 : qFactorial v k * qFactorial v (n - k) ≠ 0) :
    qBinomial v n k = qFactorial v n / (qFactorial v k * qFactorial v (n - k)) := by
  rw [eq_div_iff h0, qBinomial_mul_qFactorial v h]

/-- Symmetry: for `k ≤ n` the coefficients of `n` over `n - k` and of `n` over `k` agree. -/
theorem qBinomial_symm {n k : ℕ} (h : k ≤ n) : qBinomial v n (n - k) = qBinomial v n k := by
  induction n generalizing k with
  | zero =>
    obtain rfl : k = 0 := Nat.le_zero.mp h
    rfl
  | succ n ih =>
    rcases k with _ | j
    · simp
    · have hj : j ≤ n := Nat.le_of_succ_le_succ h
      rcases Nat.eq_or_lt_of_le hj with rfl | hlt
      · simp
      · obtain ⟨m, rfl⟩ : ∃ m, n = j + 1 + m := ⟨n - (j + 1), by omega⟩
        have e1 : j + 1 + m + 1 - (j + 1) = m + 1 := by omega
        have e2 : j + 1 + m - j = m + 1 := by omega
        have e3 : j + 1 + m - (j + 1) = m := by omega
        have i1 := ih (k := j) (by omega)
        have i2 := ih (k := j + 1) (by omega)
        rw [e2] at i1
        rw [e3] at i2
        rw [e1, qBinomial_succ_succ', qBinomial_succ_succ, i1, i2]
        rw [val_zpow_congr v (show (m : ℤ) + 1 = ((j + 1 + m : ℕ) : ℤ) - (j : ℤ) by push_cast; ring),
          val_zpow_congr v (show -(((j + 1 + m : ℕ) : ℤ) - (m : ℤ)) = -((j : ℤ) + 1) by
            push_cast; ring)]
        ring

/-- The Gaussian binomial coefficients at `v⁻¹` and at `v` agree. -/
theorem qBinomial_inv (n k : ℕ) : qBinomial v⁻¹ n k = qBinomial v n k := by
  induction n generalizing k with
  | zero =>
    rcases k with _ | k
    · rfl
    · rfl
  | succ n ih =>
    rcases k with _ | k
    · rfl
    · rw [qBinomial_succ_succ, qBinomial_succ_succ', ih, ih, inv_zpow, inv_zpow, ← zpow_neg,
        ← zpow_neg, neg_neg]

/-- A ring homomorphism carries the powers of a unit to the powers of its image. -/
theorem map_val_zpow {S : Type*} [CommRing S] (f : R →+* S) (a : ℤ) :
    f ((v ^ a : Rˣ) : R) = ((Units.map (f : R →* S) v ^ a : Sˣ) : S) := by
  rw [← map_zpow]
  rfl

/-- Ring homomorphisms carry Gaussian binomial coefficients to Gaussian binomial coefficients. -/
theorem map_qBinomial {S : Type*} [CommRing S] (f : R →+* S) (n k : ℕ) :
    f (qBinomial v n k) = qBinomial (Units.map (f : R →* S) v) n k := by
  induction n generalizing k with
  | zero =>
    rcases k with _ | k
    · simp
    · simp
  | succ n ih =>
    rcases k with _ | k
    · simp
    · rw [qBinomial_succ_succ, qBinomial_succ_succ, map_add, map_mul, map_mul, ih, ih,
        map_val_zpow, map_val_zpow]

/-- At `v = 1` the Gaussian binomial coefficient is the ordinary binomial coefficient. -/
theorem qBinomial_one_unit (n k : ℕ) : qBinomial (1 : Rˣ) n k = (n.choose k : R) := by
  induction n generalizing k with
  | zero =>
    rcases k with _ | k
    · simp
    · simp
  | succ n ih =>
    rcases k with _ | k
    · simp
    · rw [qBinomial_succ_succ, ih, ih, Nat.choose_succ_succ]
      simp [add_comm]

/-- Over a field in which `v - v⁻¹` does not vanish, `[n] = 0` exactly when `v ^ (2 * n) = 1`. -/
theorem qInt_eq_zero_iff {K : Type*} [Field K] (v : Kˣ) (hv : (v : K) - (v : K)⁻¹ ≠ 0) (n : ℤ) :
    qInt v n = 0 ↔ v ^ (2 * n) = 1 := by
  rw [qInt_eq_div v hv, div_eq_zero_iff]
  simp only [hv, or_false]
  rw [sub_eq_zero, ← Units.val_zpow_eq_zpow_val, ← Units.val_zpow_eq_zpow_val, Units.val_inj]
  constructor
  · intro h
    rw [two_mul, zpow_add]
    nth_rewrite 2 [h]
    rw [← zpow_add, add_neg_cancel, zpow_zero]
  · intro h
    rw [two_mul, zpow_add] at h
    rw [zpow_neg]
    exact eq_inv_of_mul_eq_one_left h

end QuantumGroup
