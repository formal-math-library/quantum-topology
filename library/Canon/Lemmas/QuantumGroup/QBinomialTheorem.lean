/-
The quantum binomial theorem for `q`-commuting elements.
-/
import Canon.Lemmas.QuantumGroup.QNumber
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.GroupWithZero.Action

/-!
# The quantum binomial theorem

Let `A` be an algebra over a commutative ring `k`, let `v` be a unit of `k` and let `x y : A`
satisfy `y * x = v ^ 2 • (x * y)`.  Then

* `QuantumGroup.qcomm_pow_pow`: `y ^ m * x ^ n = v ^ (2 * m * n) • (x ^ n * y ^ m)`;
* `QuantumGroup.add_pow_of_qcomm`:
  `(x + y) ^ n = ∑ s ∈ range (n + 1), (v ^ (s * (n - s)) * [n choose s]_v) • (x ^ s * y ^ (n - s))`;
* `QuantumGroup.add_pow_of_qcomm_inv`: the same power as a sum of the monomials
  `y ^ s * x ^ (n - s)`, with `v⁻¹` in place of `v`;
* `QuantumGroup.inv_qFactorial_smul_add_pow_of_qcomm`: over a field, the divided powers
  `x ^ n / [n]_v!` satisfy `(x + y)^(n) = ∑_s v ^ (s * (n - s)) x^(s) y^(n - s)`;
* `QuantumGroup.mul_pow_of_qcomm`: `(x * y) ^ n = v ^ (n * (n - 1)) • (x ^ n * y ^ n)`.

The Gaussian binomial coefficients are the balanced ones of `QuantumGroup.qBinomial`.
-/

namespace QuantumGroup

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A] (v : kˣ) {x y : A}

/-- If `y * x = v ^ 2 • (x * y)` then `y * x ^ n = v ^ (2 * n) • (x ^ n * y)`. -/
theorem qcomm_pow_right (h : y * x = ((v : k) ^ 2) • (x * y)) (n : ℕ) :
    y * x ^ n = ((v : k) ^ (2 * n)) • (x ^ n * y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, mul_assoc, h, mul_smul_comm, smul_smul,
      ← mul_assoc]
    congr 1
    ring

/-- If `y * x = v ^ 2 • (x * y)` then `y ^ m * x = v ^ (2 * m) • (x * y ^ m)`. -/
theorem qcomm_pow_left (h : y * x = ((v : k) ^ 2) • (x * y)) (m : ℕ) :
    y ^ m * x = ((v : k) ^ (2 * m)) • (x * y ^ m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, mul_assoc, h, mul_smul_comm, ← mul_assoc, ih, smul_mul_assoc, smul_smul,
      mul_assoc]
    congr 1
    ring

/-- If `y * x = v ^ 2 • (x * y)` then `y ^ m * x ^ n = v ^ (2 * m * n) • (x ^ n * y ^ m)`. -/
theorem qcomm_pow_pow (h : y * x = ((v : k) ^ 2) • (x * y)) (m n : ℕ) :
    y ^ m * x ^ n = ((v : k) ^ (2 * m * n)) • (x ^ n * y ^ m) := by
  have h' : y ^ m * x = (((v ^ m : kˣ) : k) ^ 2) • (x * y ^ m) := by
    rw [qcomm_pow_left v h m, Units.val_pow_eq_pow_val, ← pow_mul, mul_comm m 2]
  rw [qcomm_pow_right (v ^ m) h' n, Units.val_pow_eq_pow_val, ← pow_mul]
  congr 2
  ring

/-- The coefficient identity behind the quantum binomial theorem: Pascal's rule for the
coefficients `v ^ (s * (n - s)) * [n choose s]_v`. -/
theorem pow_mul_qBinomial_succ (n s : ℕ) (hs : s ≤ n) :
    (v : k) ^ ((s + 1) * (n + 1 - (s + 1))) * qBinomial v (n + 1) (s + 1) =
      (v : k) ^ (s * (n - s)) * qBinomial v n s * (v : k) ^ (2 * (n - s)) +
        (v : k) ^ ((s + 1) * (n - (s + 1))) * qBinomial v n (s + 1) := by
  rcases Nat.eq_or_lt_of_le hs with rfl | hlt
  · simp [qBinomial, qBinomial_eq_zero_of_lt v (Nat.lt_succ_self s)]
  · obtain ⟨d, rfl⟩ : ∃ d, n = s + 1 + d := ⟨n - (s + 1), by omega⟩
    have e1 : ((v ^ (-((s : ℤ) + 1)) : kˣ) : k) * (v : k) ^ (s + 1) = 1 := by
      rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast, ← zpow_add]
      simp
    have e2 : ((v ^ (((s + 1 + d : ℕ) : ℤ) - (s : ℤ)) : kˣ) : k) = (v : k) ^ (d + 1) := by
      rw [← Units.val_pow_eq_pow_val, ← zpow_natCast]
      congr 2
      push_cast
      ring
    have h1 : s + 1 + d + 1 - (s + 1) = d + 1 := by omega
    have h2 : s + 1 + d - s = d + 1 := by omega
    have h3 : s + 1 + d - (s + 1) = d := by omega
    rw [h1, h2, h3]
    simp only [qBinomial]
    rw [e2]
    linear_combination
      ((v : k) ^ ((s + 1) * d) * qBinomial v (s + 1 + d) (s + 1)) * e1

/-- **Quantum binomial theorem.**  If `y * x = v ^ 2 • (x * y)` then
`(x + y) ^ n = ∑_s v ^ (s * (n - s)) [n choose s]_v x ^ s y ^ (n - s)`. -/
theorem add_pow_of_qcomm (h : y * x = ((v : k) ^ 2) • (x * y)) (n : ℕ) :
    (x + y) ^ n = ∑ s ∈ Finset.range (n + 1),
      ((v : k) ^ (s * (n - s)) * qBinomial v n s) • (x ^ s * y ^ (n - s)) := by
  induction n with
  | zero => simp [qBinomial]
  | succ n ih =>
    have key : ∀ s ∈ Finset.range (n + 1),
        (((v : k) ^ (s * (n - s)) * qBinomial v n s) • (x ^ s * y ^ (n - s))) * (x + y) =
          ((v : k) ^ (s * (n - s)) * qBinomial v n s * (v : k) ^ (2 * (n - s))) •
            (x ^ (s + 1) * y ^ (n - s)) +
          ((v : k) ^ (s * (n - s)) * qBinomial v n s) • (x ^ s * y ^ (n + 1 - s)) := by
      intro s hs
      rw [Finset.mem_range] at hs
      have hsub : n + 1 - s = n - s + 1 := by omega
      rw [mul_add, smul_mul_assoc, smul_mul_assoc, mul_assoc, qcomm_pow_left v h, mul_smul_comm,
        smul_smul, ← mul_assoc, ← pow_succ, mul_assoc (x ^ s), ← pow_succ, hsub]
    rw [pow_succ, ih, Finset.sum_mul, Finset.sum_congr rfl key, Finset.sum_add_distrib,
      Finset.sum_range_succ' _ (n + 1),
      Finset.sum_range_succ' (fun s => ((v : k) ^ (s * (n - s)) * qBinomial v n s) •
        (x ^ s * y ^ (n + 1 - s))) n]
    have hlast : ((v : k) ^ ((n + 1) * (n - (n + 1))) * qBinomial v n (n + 1)) •
        (x ^ (n + 1) * y ^ (n + 1 - (n + 1))) = 0 := by
      rw [qBinomial_eq_zero_of_lt v (Nat.lt_succ_self n), mul_zero, zero_smul]
    have hsum : ∑ s ∈ Finset.range n, ((v : k) ^ ((s + 1) * (n - (s + 1))) *
          qBinomial v n (s + 1)) • (x ^ (s + 1) * y ^ (n + 1 - (s + 1))) =
        ∑ s ∈ Finset.range (n + 1), ((v : k) ^ ((s + 1) * (n - (s + 1))) *
          qBinomial v n (s + 1)) • (x ^ (s + 1) * y ^ (n + 1 - (s + 1))) := by
      rw [Finset.sum_range_succ, hlast, add_zero]
    rw [hsum, ← add_assoc, ← Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun s hs => ?_
      rw [Finset.mem_range] at hs
      have hsub : n + 1 - (s + 1) = n - s := by omega
      rw [pow_mul_qBinomial_succ v n s (by omega), add_smul, hsub]
    · simp [qBinomial]

/-- The quantum binomial theorem with the summands in the other order of the sum:
if `y * x = v ^ 2 • (x * y)` then
`(y + x) ^ n = ∑_s v ^ (s * (n - s)) [n choose s]_v x ^ s y ^ (n - s)`. -/
theorem add_pow_of_qcomm' (h : y * x = ((v : k) ^ 2) • (x * y)) (n : ℕ) :
    (y + x) ^ n = ∑ s ∈ Finset.range (n + 1),
      ((v : k) ^ (s * (n - s)) * qBinomial v n s) • (x ^ s * y ^ (n - s)) := by
  rw [add_comm, add_pow_of_qcomm v h n]

/-- The relation `y * x = v ^ 2 • (x * y)` read backwards:
`x * y = (v⁻¹) ^ 2 • (y * x)`. -/
theorem qcomm_symm (h : y * x = ((v : k) ^ 2) • (x * y)) :
    x * y = (((v⁻¹ : kˣ) : k) ^ 2) • (y * x) := by
  rw [h, smul_smul, ← mul_pow, Units.inv_mul, one_pow, one_smul]

/-- The quantum binomial theorem with the monomials `y ^ s * x ^ (n - s)`:
if `y * x = v ^ 2 • (x * y)` then
`(x + y) ^ n = ∑_s v ^ (-s * (n - s)) [n choose s]_v y ^ s x ^ (n - s)`. -/
theorem add_pow_of_qcomm_inv (h : y * x = ((v : k) ^ 2) • (x * y)) (n : ℕ) :
    (x + y) ^ n = ∑ s ∈ Finset.range (n + 1),
      (((v⁻¹ : kˣ) : k) ^ (s * (n - s)) * qBinomial v n s) • (y ^ s * x ^ (n - s)) := by
  rw [add_pow_of_qcomm' v⁻¹ (qcomm_symm v h) n]
  simp only [qBinomial_inv]

/-- If `y * x = v ^ 2 • (x * y)` then `(x * y) ^ n = v ^ (n * (n - 1)) • (x ^ n * y ^ n)`. -/
theorem mul_pow_of_qcomm (h : y * x = ((v : k) ^ 2) • (x * y)) (n : ℕ) :
    (x * y) ^ n = ((v : k) ^ (n * (n - 1))) • (x ^ n * y ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, smul_mul_assoc, mul_assoc, ← mul_assoc (y ^ n), qcomm_pow_left v h n,
      smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc x, ← pow_succ, ← mul_assoc, ← pow_succ,
      ← pow_add]
    congr 2
    rcases n with _ | n
    · rfl
    · simp only [Nat.add_sub_cancel]
      ring

/-- If `y * x = v ^ 2 • (x * y)` then `(y * x) ^ n = v ^ (n * (n + 1)) • (x ^ n * y ^ n)`. -/
theorem mul_pow_of_qcomm' (h : y * x = ((v : k) ^ 2) • (x * y)) (n : ℕ) :
    (y * x) ^ n = ((v : k) ^ (n * (n + 1))) • (x ^ n * y ^ n) := by
  rw [h, smul_pow, mul_pow_of_qcomm v h n, smul_smul, ← pow_mul, ← pow_add]
  congr 2
  rcases n with _ | n
  · rfl
  · simp only [Nat.add_sub_cancel]
    ring

section Field

variable {K B : Type*} [Field K] [Ring B] [Algebra K B] (v : Kˣ) {x y : B}

/-- **Quantum binomial theorem for divided powers.**  Over a field, if `y * x = v ^ 2 • (x * y)`
and `[n]_v! ≠ 0`, then the divided powers `z^(m) = z ^ m / [m]_v!` satisfy
`(x + y)^(n) = ∑_s v ^ (s * (n - s)) x^(s) y^(n - s)`. -/
theorem inv_qFactorial_smul_add_pow_of_qcomm (h : y * x = ((v : K) ^ 2) • (x * y)) (n : ℕ)
    (hn : qFactorial v n ≠ 0) :
    (qFactorial v n)⁻¹ • (x + y) ^ n = ∑ s ∈ Finset.range (n + 1),
      ((v : K) ^ (s * (n - s))) •
        (((qFactorial v s)⁻¹ • x ^ s) * ((qFactorial v (n - s))⁻¹ • y ^ (n - s))) := by
  rw [add_pow_of_qcomm v h n, Finset.smul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [Finset.mem_range] at hs
  have hf := qBinomial_mul_qFactorial v (show s ≤ n by omega)
  have h0 : qFactorial v s * qFactorial v (n - s) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hf
    exact hn hf.symm
  have hs0 : qFactorial v s ≠ 0 := left_ne_zero_of_mul h0
  have hns0 : qFactorial v (n - s) ≠ 0 := right_ne_zero_of_mul h0
  have hB : qBinomial v n s ≠ 0 := by
    intro hB
    rw [hB, zero_mul] at hf
    exact hn hf.symm
  rw [smul_mul_smul_comm, smul_smul, smul_smul]
  congr 1
  rw [← hf]
  field_simp

end Field

end QuantumGroup
