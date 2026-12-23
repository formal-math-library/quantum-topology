import Canon.Models.QuantumSl2.Basis
import Canon.Models.QuantumSl2.QBinomial
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Tactic.LinearCombination
import Mathlib.FieldTheory.RatFunc.AsPolynomial


noncomputable section

open Finset

namespace UqSl2

universe u

variable {k : Type u} [Field k]

def qInt (q : kˣ) : ℕ → k
  | 0 => 0
  | n + 1 => (q : k) ^ n + (q : k)⁻¹ * qInt q n

def qFact (q : kˣ) : ℕ → k
  | 0 => 1
  | n + 1 => qInt q (n + 1) * qFact q n

def qBinom (q : kˣ) : ℕ → ℕ → k
  | 0, _ => 1
  | _ + 1, 0 => 1
  | a + 1, b + 1 =>
    (q : k) ^ (a + 1) * qBinom q (a + 1) b + (q : k)⁻¹ ^ (b + 1) * qBinom q a (b + 1)

variable {q : kˣ}

@[simp] theorem qBinom_zero_left (b : ℕ) : qBinom q 0 b = 1 := by simp [qBinom]

@[simp] theorem qBinom_zero_right (a : ℕ) : qBinom q a 0 = 1 := by cases a <;> simp [qBinom]

theorem qInt_add (a b : ℕ) :
    qInt q (a + b) = (q : k) ^ a * qInt q b + (q : k)⁻¹ ^ b * qInt q a := by
  induction b with
  | zero => simp [qInt]
  | succ b ih => rw [← add_assoc, qInt, qInt, ih]; ring

theorem qInt_mul_sub (n : ℕ) :
    qInt q n * ((q : k) - (q : k)⁻¹) = (q : k) ^ n - (q : k)⁻¹ ^ n := by
  induction n with
  | zero => simp [qInt]
  | succ n ih => rw [qInt, add_mul, mul_assoc, ih]; ring

theorem qFact_succ (n : ℕ) : qFact q (n + 1) = qInt q (n + 1) * qFact q n := rfl

theorem qBinom_mul_qFact : ∀ a b : ℕ,
    qBinom q a b * qFact q a * qFact q b = qFact q (a + b)
  | 0, b => by simp [qFact]
  | a + 1, 0 => by simp [qFact]
  | a + 1, b + 1 => by
    have h1 := qBinom_mul_qFact (a + 1) b
    have h2 := qBinom_mul_qFact a (b + 1)
    have h3 := qInt_add (q := q) (a + 1) (b + 1)
    rw [show a + 1 + b = a + b + 1 by omega] at h1
    rw [show a + (b + 1) = a + b + 1 by omega] at h2
    rw [show a + 1 + (b + 1) = a + b + 1 + 1 by omega] at h3 ⊢
    rw [qBinom, qFact_succ a, qFact_succ b, qFact_succ (a + b + 1), h3]
    rw [qFact_succ] at h1 h2
    linear_combination ((q : k) ^ (a + 1) * qInt q (b + 1)) * h1 +
      ((q : k)⁻¹ ^ (b + 1) * qInt q (a + 1)) * h2

theorem qBinom_eq_zero {a b : ℕ} (hab : 0 < a + b) (h : qInt q (a + b) = 0)
    (ha : qFact q a ≠ 0) (hb : qFact q b ≠ 0) : qBinom q a b = 0 := by
  have hm := qBinom_mul_qFact (q := q) a b
  obtain ⟨n, hn⟩ : ∃ n, a + b = n + 1 := ⟨a + b - 1, by omega⟩
  rw [hn, qFact_succ, ← hn, h, zero_mul] at hm
  simpa [ha, hb] using hm

theorem add_pow_of_mul_eq {R : Type*} [Ring R] [Algebra k R] {x y : R}
    (h : x * y = (q : k) ^ 2 • (y * x)) (n : ℕ) :
    (x + y) ^ n = ∑ p ∈ antidiagonal n,
      ((q : k)⁻¹ ^ (p.1 * p.2) * qBinom q p.1 p.2) • (x ^ p.1 * y ^ p.2) := by
  have h0 : (q : k) ≠ 0 := q.ne_zero
  have hyx : y * x = (q : k)⁻¹ ^ 2 • (x * y) := by
    rw [h, smul_smul, ← mul_pow, inv_mul_cancel₀ h0, one_pow, one_smul]
  have hpow (b : ℕ) : y ^ b * x = (q : k)⁻¹ ^ (2 * b) • (x * y ^ b) := by
    induction b with
    | zero => simp
    | succ b ih =>
      rw [pow_succ, mul_assoc, hyx, mul_smul_comm, ← mul_assoc, ih, smul_mul_assoc, smul_smul,
        mul_assoc, ← pow_add]
      congr 2; ring
  induction n with
  | zero => simp
  | succ n ih =>
    let F1 : ℕ × ℕ → R := fun p => if p.1 = 0 then 0 else
      ((q : k)⁻¹ ^ ((p.1 - 1) * p.2) * qBinom q (p.1 - 1) p.2 * (q : k)⁻¹ ^ (2 * p.2)) •
        (x ^ p.1 * y ^ p.2)
    let F2 : ℕ × ℕ → R := fun p => if p.2 = 0 then 0 else
      ((q : k)⁻¹ ^ (p.1 * (p.2 - 1)) * qBinom q p.1 (p.2 - 1)) • (x ^ p.1 * y ^ p.2)
    have e1 : ∑ p ∈ antidiagonal n,
        ((q : k)⁻¹ ^ (p.1 * p.2) * qBinom q p.1 p.2) • (x ^ p.1 * y ^ p.2 * x) =
        ∑ p ∈ antidiagonal (n + 1), F1 p := by
      rw [Nat.sum_antidiagonal_succ]
      simp only [F1, if_pos, add_eq_zero, one_ne_zero, and_false, if_false,
        Nat.add_sub_cancel, zero_add]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [mul_assoc, hpow, mul_smul_comm, smul_smul, ← mul_assoc, ← pow_succ]
    have e2 : ∑ p ∈ antidiagonal n,
        ((q : k)⁻¹ ^ (p.1 * p.2) * qBinom q p.1 p.2) • (x ^ p.1 * y ^ p.2 * y) =
        ∑ p ∈ antidiagonal (n + 1), F2 p := by
      rw [Nat.sum_antidiagonal_succ']
      simp only [F2, add_eq_zero, one_ne_zero, and_false, if_false,
        Nat.add_sub_cancel, zero_add, if_pos, mul_assoc, ← pow_succ]
    rw [pow_succ, ih, Finset.sum_mul]
    simp only [mul_add, smul_mul_assoc, Finset.sum_add_distrib]
    rw [e1, e2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [mem_antidiagonal] at hp
    obtain ⟨a, b⟩ := p
    simp only [F1, F2]
    rcases a with _ | a <;> rcases b with _ | b
    · simp at hp
    · simp
    · simp
    · simp only [add_eq_zero, one_ne_zero, and_false, if_false, Nat.add_sub_cancel, ← add_smul]
      congr 1
      have hinv : (q : k)⁻¹ ^ (a + 1) * (q : k) ^ (a + 1) = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ h0, one_pow]
      simp only [qBinom]
      linear_combination (-(q : k)⁻¹ ^ ((a + 1) * b) * qBinom q (a + 1) b) * hinv

theorem qFact_ne_zero (h : ∀ m : ℕ, 0 < m → (q : k) ^ m ≠ 1) (n : ℕ) : qFact q n ≠ 0 := by
  have h0 : (q : k) ≠ 0 := q.ne_zero
  induction n with
  | zero => simp [qFact]
  | succ n ih =>
    refine mul_ne_zero (fun hn => h (2 * (n + 1)) (by omega) ?_) ih
    have := qInt_mul_sub (q := q) (n + 1)
    rw [hn, zero_mul, eq_comm, sub_eq_zero] at this
    rw [two_mul, pow_add]; nth_rewrite 1 [this]; rw [← mul_pow, inv_mul_cancel₀ h0, one_pow]

theorem qBinom_eq_gaussian : ∀ a b : ℕ,
    qBinom q a b = (q : k)⁻¹ ^ (a * b) * Gaussian.qBinom ((q : k) ^ 2) (a + b) a
  | 0, b => by simp
  | a + 1, 0 => by simp
  | a + 1, b + 1 => by
    have h0 : (q : k) ≠ 0 := q.ne_zero
    rw [qBinom, qBinom_eq_gaussian (a + 1) b, qBinom_eq_gaussian a (b + 1),
      show a + 1 + (b + 1) = (a + b + 1) + 1 by omega, Gaussian.qBinom_succ_succ,
      show a + 1 + b = a + b + 1 by omega, show a + (b + 1) = a + b + 1 by omega]
    simp only [inv_pow]
    field_simp
    ring


def genericUnit : (RatFunc ℚ)ˣ := Units.mk0 RatFunc.X RatFunc.X_ne_zero

theorem genericUnit_pow_ne_one {m : ℕ} (hm : 0 < m) :
    ((genericUnit : (RatFunc ℚ)ˣ) : RatFunc ℚ) ^ m ≠ 1 := by
  intro h
  rw [genericUnit, Units.val_mk0, ← RatFunc.algebraMap_X, ← map_pow,
    ← map_one (algebraMap (Polynomial ℚ) (RatFunc ℚ))] at h
  have := congrArg Polynomial.natDegree (RatFunc.algebraMap_injective ℚ h)
  simp at this
  omega

theorem qFact_genericUnit_ne_zero (n : ℕ) : qFact genericUnit n ≠ 0 :=
  qFact_ne_zero (fun _ hm => genericUnit_pow_ne_one hm) n

end UqSl2
