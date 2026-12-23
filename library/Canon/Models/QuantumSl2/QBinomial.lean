import Canon.Models.QuantumSl2.Basis
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic.LinearCombination

noncomputable section

namespace UqSl2

universe u

namespace Gaussian

variable {k : Type u} [Field k]

/-- The Gaussian binomial `[n choose i]_p`, by the `p`-Pascal rule
`[n+1 choose i+1] = [n choose i] + p^{i+1} [n choose i+1]`. -/
def qBinom (p : k) : ℕ → ℕ → k
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, i + 1 => qBinom p n i + p ^ (i + 1) * qBinom p n (i + 1)

/-- The quantum integer `[m]_p = 1 + p + ⋯ + p^{m-1}`. -/
def qInt (p : k) (m : ℕ) : k := ∑ j ∈ Finset.range m, p ^ j

/-- The quantum factorial `[m]_p! = [1]_p ⋯ [m]_p`. -/
def qFact (p : k) (m : ℕ) : k := ∏ j ∈ Finset.range m, qInt p (j + 1)

variable (p : k)

/-- `[n choose 0]_p = 1`. -/
@[simp] theorem qBinom_zero_right (n : ℕ) : qBinom p n 0 = 1 := by cases n <;> rfl

/-- `[0 choose i + 1]_p = 0`. -/
@[simp] theorem qBinom_zero_succ (i : ℕ) : qBinom p 0 (i + 1) = 0 := rfl

/-- The `p`-Pascal rule `[n+1 choose i+1] = [n choose i] + p^{i+1} [n choose i+1]`. -/
theorem qBinom_succ_succ (n i : ℕ) :
    qBinom p (n + 1) (i + 1) = qBinom p n i + p ^ (i + 1) * qBinom p n (i + 1) := rfl

/-- `[n choose i]_p = 0` for `n < i`. -/
theorem qBinom_eq_zero_of_lt {n i : ℕ} (h : n < i) : qBinom p n i = 0 := by
  induction n generalizing i with
  | zero => obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0); rfl
  | succ n ih =>
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    rw [qBinom_succ_succ, ih (by omega), ih (by omega), mul_zero, add_zero]

/-- `[n choose n]_p = 1`. -/
@[simp] theorem qBinom_self (n : ℕ) : qBinom p n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [qBinom_succ_succ, ih, qBinom_eq_zero_of_lt p (by omega), mul_zero, add_zero]

/-- `[a + b]_p = [a]_p + p^a [b]_p`. -/
theorem qInt_add (a b : ℕ) : qInt p (a + b) = qInt p a + p ^ a * qInt p b := by
  simp [qInt, Finset.sum_range_add, pow_add, Finset.mul_sum]

/-- `[m + 1]_p! = [m]_p! [m + 1]_p`. -/
theorem qFact_succ (m : ℕ) : qFact p (m + 1) = qFact p m * qInt p (m + 1) :=
  Finset.prod_range_succ _ _

/-- `[n choose i]_p [i]_p! [n-i]_p! = [n]_p!`. -/
theorem qBinom_mul_qFact {n i : ℕ} (h : i ≤ n) :
    qBinom p n i * qFact p i * qFact p (n - i) = qFact p n := by
  induction n generalizing i with
  | zero =>
    obtain rfl : i = 0 := by omega
    simp [qFact]
  | succ n ih =>
    rcases i with _ | i
    · simp [qFact]
    rw [qBinom_succ_succ, Nat.succ_sub_succ, qFact_succ, qFact_succ]
    rcases Nat.lt_or_ge n (i + 1) with hn | hn
    · obtain rfl : i = n := by omega
      have h1 := ih (i := i) le_rfl
      rw [qBinom_eq_zero_of_lt p (n := i) (i := i + 1) (by omega), Nat.sub_self] at *
      linear_combination qInt p (i + 1) * h1
    · obtain ⟨m, rfl⟩ : ∃ m, n = i + 1 + m := ⟨n - (i + 1), by omega⟩
      have h1 := ih (i := i) (by omega)
      have h2 := ih (i := i + 1) (by omega)
      rw [show i + 1 + m - i = m + 1 by omega, qFact_succ] at h1
      have e3 := qInt_add p (i + 1) (m + 1)
      rw [show i + 1 + (m + 1) = i + 1 + m + 1 by omega] at e3
      rw [show i + 1 + m - i = m + 1 by omega, qFact_succ, e3]
      rw [show i + 1 + m - (i + 1) = m by omega, qFact_succ p i] at h2
      linear_combination qInt p (i + 1) * h1 + p ^ (i + 1) * qInt p (m + 1) * h2

variable {p}

/-- `[m]_p ≠ 0` for `0 < m < ℓ` when `p` is a primitive `ℓ`-th root of unity. -/
theorem qInt_ne_zero {ℓ m : ℕ} (hp : IsPrimitiveRoot p ℓ) (h0 : 0 < m) (hm : m < ℓ) :
    qInt p m ≠ 0 := by
  intro h
  have := geom_sum_mul p m
  rw [← qInt, h, zero_mul, eq_comm, sub_eq_zero] at this
  exact hp.pow_ne_one_of_pos_of_lt h0.ne' hm this

/-- `[m]_p! ≠ 0` for `m < ℓ` when `p` is a primitive `ℓ`-th root of unity. -/
theorem qFact_ne_zero {ℓ m : ℕ} (hp : IsPrimitiveRoot p ℓ) (hm : m < ℓ) : qFact p m ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun j hj =>
    qInt_ne_zero hp j.succ_pos (by have := Finset.mem_range.mp hj; omega)

/-- At a primitive `ℓ`-th root of unity, `[ℓ choose i]_p = 0` for `0 < i < ℓ`. -/
theorem qBinom_eq_zero {ℓ i : ℕ} (hp : IsPrimitiveRoot p ℓ) (h0 : 0 < i) (hi : i < ℓ) :
    qBinom p ℓ i = 0 := by
  have h := qBinom_mul_qFact p hi.le
  have hℓ : qFact p ℓ = 0 := by
    obtain ⟨n, rfl⟩ : ∃ n, ℓ = n + 1 := ⟨ℓ - 1, by omega⟩
    rw [qFact_succ, qInt, hp.geom_sum_eq_zero (by omega), mul_zero]
  rw [hℓ, mul_assoc] at h
  exact (mul_eq_zero.mp h).resolve_right
    (mul_ne_zero (qFact_ne_zero hp hi) (qFact_ne_zero hp (by omega)))

variable {A : Type*} [Ring A] [Algebra k A]

/-- If `y x = p x y`, then `y x^i = p^i x^i y`. -/
theorem mul_pow_comm {x y : A} (h : y * x = p • (x * y)) (i : ℕ) :
    y * x ^ i = p ^ i • (x ^ i * y) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, mul_assoc, h, mul_smul_comm, smul_smul,
      ← mul_assoc, pow_succ]

/-- The `p`-binomial theorem for `y x = p x y`. -/
theorem add_pow_eq_sum {x y : A} (h : y * x = p • (x * y)) (n : ℕ) :
    (x + y) ^ n = ∑ i ∈ Finset.range (n + 1), qBinom p n i • (x ^ i * y ^ (n - i)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ih, Finset.mul_sum, Finset.sum_range_succ' _ (n + 1)]
    simp only [qBinom_succ_succ, add_smul, Finset.sum_add_distrib, add_mul,
      mul_smul_comm, ← mul_assoc, mul_pow_comm h, ← pow_succ', smul_mul_assoc]
    simp only [smul_add, Finset.sum_add_distrib, smul_smul, Nat.succ_sub_succ, mul_assoc,
      ← pow_succ']
    rw [add_assoc]
    congr 1
    rw [Finset.sum_range_succ' (fun i => (qBinom p n i * p ^ i) • _),
      Finset.sum_range_succ (fun i => (p ^ (i + 1) * qBinom p n (i + 1)) • _),
      qBinom_eq_zero_of_lt p (Nat.lt_succ_self n), mul_zero, zero_smul, add_zero]
    simp only [qBinom_zero_right, pow_zero, mul_one, one_smul, one_mul, Nat.sub_zero]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [mul_comm, show n - (i + 1) + 1 = n - i by omega]

/-- `(x + y)^ℓ = x^ℓ + y^ℓ` when `y x = p x y` and `p` is a primitive `ℓ`-th root of unity. -/
theorem add_pow_of_isPrimitiveRoot {x y : A} (h : y * x = p • (x * y)) {ℓ : ℕ}
    (hp : IsPrimitiveRoot p ℓ) (hℓ : 0 < ℓ) : (x + y) ^ ℓ = x ^ ℓ + y ^ ℓ := by
  obtain ⟨n, rfl⟩ : ∃ n, ℓ = n + 1 := ⟨ℓ - 1, by omega⟩
  rw [add_pow_eq_sum h, Finset.sum_range_succ, Finset.sum_range_succ',
    Finset.sum_eq_zero fun i hi => by
      rw [qBinom_eq_zero hp i.succ_pos (by have := Finset.mem_range.mp hi; omega), zero_smul]]
  simp [add_comm]

end Gaussian

end UqSl2
