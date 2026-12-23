/-
The elements `[K; c choose t]` of a quantum `sl₂`-triple and the commutation formula for
divided powers.
-/
import Canon.Lemmas.QuantumGroup.QNumber
import Canon.QuantumGroup.DividedPower
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.Module.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-!
# Binomial elements of a quantum `sl₂`-triple

Let `U` be an algebra over a field `k`, let `v` be a unit of `k` which is not a root of unity,
and let `E`, `F`, `K`, `K'` be elements of `U` with

* `K * K' = 1 = K' * K`,
* `K * E = v ^ 2 • (E * K)` and `K * F = v ^ (-2) • (F * K)`,
* `E * F - F * E = (v - v⁻¹)⁻¹ • (K - K')`.

(For every index `i` of a quantum group the elements `E_i`, `F_i`, `K_i`, `K_i⁻¹` are of this
kind, with `v = q_i`.)  This file defines the elements

* `QuantumGroup.kBracket v K K' c = [K; c] = (v ^ c K - v ^ (-c) K') / (v - v⁻¹)`,
* `QuantumGroup.kBinom v K K' c t = [K; c choose t] = ∏_{j = 1}^{t} [K; c - j + 1] / [j]`,

and proves, in the namespace `QuantumGroup.KBinomial`:

* `mul_dividedPower_F`: `E F^(s+1) = F^(s+1) E + F^(s) [K; -s]`;
* `dividedPower_mul_dividedPower`: the commutation formula
  `E^(r) F^(s) = ∑_t F^(s-t) [K; 2t - r - s choose t] E^(r-t)`;
* `kBinom_succ_succ`: the Pascal rule for `[K; c + 1 choose t + 1]`;
* `kBinom_mem`: every subring of `U` that contains the divided powers of `E` and `F`, the
  elements `K`, `K'`, and is stable under multiplication by `v` and `v⁻¹`, contains all
  `[K; c choose t]`;
* `kBinom_smul_eq`: on a vector with `K x = v ^ m x` and `K' x = v ^ (-m) x` the element
  `[K; c choose t]` acts as the scalar `∏_{j = 1}^{t} [m + c - j + 1] / [j]`.
-/

namespace QuantumGroup

variable {k U : Type*} [Field k] [Ring U] [Algebra k U]

/-- The element `[K; c] = (v ^ c K - v ^ (-c) K') / (v - v⁻¹)` of an algebra `U` over a field
`k`, for a unit `v` of `k`, two elements `K`, `K'` of `U` (in use `K' = K⁻¹`) and an integer
`c`. -/
noncomputable def kBracket (v : kˣ) (K K' : U) (c : ℤ) : U :=
  ((v : k) - (v : k)⁻¹)⁻¹ • ((v : k) ^ c • K - (v : k) ^ (-c) • K')

/-- The element `[K; c choose t] = ∏_{j = 1}^{t} [K; c - j + 1] / [j]_v` of an algebra `U`
over a field `k`, for a unit `v` of `k`, two elements `K`, `K'` of `U` (in use `K' = K⁻¹`),
an integer `c` and a natural number `t`.  The factors are multiplied in the order
`j = 1, …, t`; they commute when `K` and `K'` do. -/
noncomputable def kBinom (v : kˣ) (K K' : U) (c : ℤ) : ℕ → U
  | 0 => 1
  | t + 1 => kBinom v K K' c t * ((qInt v ((t : ℤ) + 1))⁻¹ • kBracket v K K' (c - t))

section Map

variable {U' : Type*} [Ring U'] [Algebra k U']

/-- Algebra homomorphisms commute with the elements `[K; c]`. -/
theorem map_kBracket (f : U →ₐ[k] U') (v : kˣ) (K K' : U) (c : ℤ) :
    f (kBracket v K K' c) = kBracket v (f K) (f K') c := by
  rw [kBracket, kBracket, map_smul, map_sub, map_smul, map_smul]

/-- Algebra homomorphisms commute with the binomial elements `[K; c choose t]`. -/
theorem map_kBinom (f : U →ₐ[k] U') (v : kˣ) (K K' : U) (c : ℤ) (t : ℕ) :
    f (kBinom v K K' c t) = kBinom v (f K) (f K') c t := by
  induction t with
  | zero => rw [kBinom, kBinom, map_one]
  | succ t ih => rw [kBinom, kBinom, map_mul, map_smul, ih, map_kBracket]

end Map

namespace KBinomial

section Scalars

variable {v : kˣ}

/-- If `v` is not a root of unity then `v - v⁻¹` does not vanish. -/
theorem sub_inv_ne_zero (hv : ∀ n : ℕ, n ≠ 0 → v ^ n ≠ 1) : (v : k) - (v : k)⁻¹ ≠ 0 := by
  intro h
  have h2 : (v : k) * (v : k) = 1 := by
    have hv0 : (v : k) ≠ 0 := v.ne_zero
    field_simp at h
    linear_combination h
  apply hv 2 (by norm_num)
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, pow_two, h2, Units.val_one]

/-- If `v` is not a root of unity then the quantum integers `[n]`, `n ≠ 0`, do not vanish. -/
theorem qInt_ne_zero (hv : ∀ n : ℕ, n ≠ 0 → v ^ n ≠ 1) {n : ℤ} (hn : n ≠ 0) : qInt v n ≠ 0 := by
  rw [Ne, qInt_eq_zero_iff v (sub_inv_ne_zero hv)]
  intro h
  have h1 : v ^ (2 * n).natAbs = 1 := by
    rcases Int.natAbs_eq (2 * n) with h2 | h2
    · rw [← zpow_natCast, ← h2, h]
    · rw [← zpow_natCast]
      have : ((2 * n).natAbs : ℤ) = -(2 * n) := by omega
      rw [this, zpow_neg, h, inv_one]
  exact hv _ (by omega) h1

/-- If `v` is not a root of unity then the quantum factorials do not vanish. -/
theorem qFactorial_ne_zero (hv : ∀ n : ℕ, n ≠ 0 → v ^ n ≠ 1) (n : ℕ) : qFactorial v n ≠ 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [qFactorial_succ]
    exact mul_ne_zero ih (qInt_ne_zero hv (by omega))

end Scalars

section DividedPower

variable (v : kˣ)

/-- The zeroth divided power is `1`. -/
theorem dividedPower_zero (x : U) : dividedPowerB v x 0 = 1 := by
  simp [dividedPowerB]

/-- The first divided power is the element itself. -/
theorem dividedPower_one (x : U) : dividedPowerB v x 1 = x := by
  simp [dividedPowerB]

variable {v}

/-- `x^(n) x = [n + 1] x^(n+1)` when `v` is not a root of unity. -/
theorem dividedPower_mul (hv : ∀ n : ℕ, n ≠ 0 → v ^ n ≠ 1) (x : U) (n : ℕ) :
    dividedPowerB v x n * x = qInt v ((n : ℤ) + 1) • dividedPowerB v x (n + 1) := by
  have h1 := qFactorial_ne_zero hv n
  have h2 : qInt v ((n : ℤ) + 1) ≠ 0 := qInt_ne_zero hv (by omega)
  simp only [dividedPowerB, Ring.inverse_eq_inv', qFactorial_succ, smul_smul, smul_mul_assoc,
    ← pow_succ]
  congr 1
  field_simp

/-- `x x^(n) = [n + 1] x^(n+1)` when `v` is not a root of unity. -/
theorem mul_dividedPower (hv : ∀ n : ℕ, n ≠ 0 → v ^ n ≠ 1) (x : U) (n : ℕ) :
    x * dividedPowerB v x n = qInt v ((n : ℤ) + 1) • dividedPowerB v x (n + 1) := by
  have h1 := qFactorial_ne_zero hv n
  have h2 : qInt v ((n : ℤ) + 1) ≠ 0 := qInt_ne_zero hv (by omega)
  simp only [dividedPowerB, Ring.inverse_eq_inv', qFactorial_succ, smul_smul, mul_smul_comm,
    ← pow_succ']
  congr 1
  field_simp

end DividedPower

section Bracket

variable (v : kˣ) {E F K K' : U}

/-- The elements `[K; a]` and `[K; b]` commute when `K` and `K'` are mutually inverse. -/
theorem commute_kBracket (hKK' : K * K' = 1) (hK'K : K' * K = 1) (a b : ℤ) :
    Commute (kBracket v K K' a) (kBracket v K K' b) := by
  have hc : Commute K K' := by
    rw [Commute, SemiconjBy, hKK', hK'K]
  unfold kBracket
  refine Commute.smul_left (Commute.smul_right ?_ _) _
  refine Commute.sub_left (Commute.sub_right ?_ ?_) (Commute.sub_right ?_ ?_)
  · exact ((Commute.refl K).smul_right _).smul_left _
  · exact (hc.smul_right _).smul_left _
  · exact (hc.symm.smul_right _).smul_left _
  · exact ((Commute.refl K').smul_right _).smul_left _

/-- The element `[K; a]` commutes with `[K; c choose t]`. -/
theorem commute_kBracket_kBinom (hKK' : K * K' = 1) (hK'K : K' * K = 1) (a c : ℤ) (t : ℕ) :
    Commute (kBracket v K K' a) (kBinom v K K' c t) := by
  induction t with
  | zero => exact Commute.one_right _
  | succ t ih =>
    rw [kBinom]
    exact ih.mul_right ((commute_kBracket v hKK' hK'K _ _).smul_right _)

/-- Peeling off the first factor: `[K; c choose t + 1] = [K; c] / [t + 1] * [K; c - 1 choose t]`. -/
theorem kBinom_succ_left (c : ℤ) (t : ℕ) :
    kBinom v K K' c (t + 1) =
      ((qInt v ((t : ℤ) + 1))⁻¹ • kBracket v K K' c) * kBinom v K K' (c - 1) t := by
  induction t with
  | zero => simp [kBinom]
  | succ t ih =>
    rw [kBinom, ih, kBinom]
    have e : c - ((t + 1 : ℕ) : ℤ) = c - 1 - (t : ℤ) := by push_cast; ring
    rw [e]
    simp only [smul_mul_assoc, mul_smul_comm, mul_assoc, smul_smul]
    rw [mul_comm]

variable {v}

/-- The three-term relation
`[m - T] [K; c - T] + [T] [K; c - T + m] = [m] [K; c]` between the elements `[K; c]`. -/
theorem qInt_smul_kBracket_add (hv : ∀ n : ℕ, n ≠ 0 → v ^ n ≠ 1) (m T c : ℤ) :
    qInt v (m - T) • kBracket v K K' (c - T) + qInt v T • kBracket v K K' (c - T + m) =
      qInt v m • kBracket v K K' c := by
  have hd := sub_inv_ne_zero hv
  have hv0 : (v : k) ≠ 0 := v.ne_zero
  have h1 : qInt v (m - T) * (((v : k) - (v : k)⁻¹)⁻¹ * (v : k) ^ (c - T)) +
      qInt v T * (((v : k) - (v : k)⁻¹)⁻¹ * (v : k) ^ (c - T + m)) =
      qInt v m * (((v : k) - (v : k)⁻¹)⁻¹ * (v : k) ^ c) := by
    rw [qInt_eq_div v hd, qInt_eq_div v hd, qInt_eq_div v hd]
    simp only [zpow_sub₀ hv0, zpow_add₀ hv0, zpow_neg]
    field_simp
    ring
  have h2 : qInt v (m - T) * (((v : k) - (v : k)⁻¹)⁻¹ * (v : k) ^ (-(c - T))) +
      qInt v T * (((v : k) - (v : k)⁻¹)⁻¹ * (v : k) ^ (-(c - T + m))) =
      qInt v m * (((v : k) - (v : k)⁻¹)⁻¹ * (v : k) ^ (-c)) := by
    rw [qInt_eq_div v hd, qInt_eq_div v hd, qInt_eq_div v hd]
    simp only [zpow_sub₀ hv0, zpow_add₀ hv0, zpow_neg]
    field_simp
    ring
  calc qInt v (m - T) • kBracket v K K' (c - T) + qInt v T • kBracket v K K' (c - T + m)
      = (qInt v (m - T) * (((v : k) - (v : k)⁻¹)⁻¹ * (v : k) ^ (c - T)) +
          qInt v T * (((v : k) - (v : k)⁻¹)⁻¹ * (v : k) ^ (c - T + m))) • K -
        (qInt v (m - T) * (((v : k) - (v : k)⁻¹)⁻¹ * (v : k) ^ (-(c - T))) +
          qInt v T * (((v : k) - (v : k)⁻¹)⁻¹ * (v : k) ^ (-(c - T + m)))) • K' := by
        unfold kBracket
        module
    _ = qInt v m • kBracket v K K' c := by
        rw [h1, h2]
        unfold kBracket
        module

/-- The relation `[m - (t + 1)] [K; c - 1 choose t + 1] + [K; c - (t + 1) + m] [K; c - 1 choose t]
= [m] [K; c choose t + 1]` behind the commutation formula for divided powers. -/
theorem qInt_smul_kBinom_add (hv : ∀ n : ℕ, n ≠ 0 → v ^ n ≠ 1) (hKK' : K * K' = 1)
    (hK'K : K' * K = 1) (c m : ℤ) (t : ℕ) :
    qInt v (m - ((t : ℤ) + 1)) • kBinom v K K' (c - 1) (t + 1) +
        kBracket v K K' (c - ((t : ℤ) + 1) + m) * kBinom v K K' (c - 1) t =
      qInt v m • kBinom v K K' c (t + 1) := by
  have ht : qInt v ((t : ℤ) + 1) ≠ 0 := qInt_ne_zero hv (by omega)
  have hLI := qInt_smul_kBracket_add (K := K) (K' := K') hv m ((t : ℤ) + 1) c
  have hLI' : kBracket v K K' (c - ((t : ℤ) + 1) + m) =
      (qInt v ((t : ℤ) + 1))⁻¹ • (qInt v m • kBracket v K K' c -
        qInt v (m - ((t : ℤ) + 1)) • kBracket v K K' (c - ((t : ℤ) + 1))) := by
    rw [← hLI, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ ht, one_smul]
  have hcomm := commute_kBracket_kBinom v hKK' hK'K (c - 1 - (t : ℤ)) (c - 1) t
  have e : c - ((t : ℤ) + 1) = c - 1 - (t : ℤ) := by ring
  rw [kBinom_succ_left v c t, hLI', kBinom, e, mul_smul_comm, ← hcomm.eq]
  simp only [smul_mul_assoc, sub_mul, smul_sub, smul_smul]
  module

end Bracket

section Triple

variable {v : kˣ} {E F K K' : U}

/-- From `K E = v² E K` and `K K' = 1 = K' K`: `K' E = v⁻² E K'`. -/
theorem K'_mul_E (hKK' : K * K' = 1) (hK'K : K' * K = 1)
    (hKE : K * E = (v : k) ^ (2 : ℤ) • (E * K)) :
    K' * E = (v : k) ^ (-2 : ℤ) • (E * K') := by
  have hv0 : (v : k) ≠ 0 := v.ne_zero
  have h1 : E * K = (v : k) ^ (-2 : ℤ) • (K * E) := by
    rw [hKE, smul_smul, ← zpow_add₀ hv0]
    simp
  calc K' * E = K' * (E * K) * K' := by rw [mul_assoc, mul_assoc, hKK', mul_one]
    _ = (v : k) ^ (-2 : ℤ) • (K' * K * E * K') := by
        rw [h1, mul_smul_comm, smul_mul_assoc, mul_assoc K' K E]
    _ = (v : k) ^ (-2 : ℤ) • (E * K') := by rw [hK'K, one_mul]

/-- From `K F = v⁻² F K` and `K K' = 1 = K' K`: `K' F = v² F K'`. -/
theorem K'_mul_F (hKK' : K * K' = 1) (hK'K : K' * K = 1)
    (hKF : K * F = (v : k) ^ (-2 : ℤ) • (F * K)) :
    K' * F = (v : k) ^ (2 : ℤ) • (F * K') := by
  have hv0 : (v : k) ≠ 0 := v.ne_zero
  have h1 : F * K = (v : k) ^ (2 : ℤ) • (K * F) := by
    rw [hKF, smul_smul, ← zpow_add₀ hv0]
    simp
  calc K' * F = K' * (F * K) * K' := by rw [mul_assoc, mul_assoc, hKK', mul_one]
    _ = (v : k) ^ (2 : ℤ) • (K' * K * F * K') := by
        rw [h1, mul_smul_comm, smul_mul_assoc, mul_assoc K' K F]
    _ = (v : k) ^ (2 : ℤ) • (F * K') := by rw [hK'K, one_mul]

/-- Moving `E` to the right of `[K; c]` lowers `c` by two: `E [K; c] = [K; c - 2] E`. -/
theorem E_mul_kBracket (hKK' : K * K' = 1) (hK'K : K' * K = 1)
    (hKE : K * E = (v : k) ^ (2 : ℤ) • (E * K)) (c : ℤ) :
    E * kBracket v K K' c = kBracket v K K' (c - 2) * E := by
  have hv0 : (v : k) ≠ 0 := v.ne_zero
  have h1 : E * K = (v : k) ^ (-2 : ℤ) • (K * E) := by
    rw [hKE, smul_smul, ← zpow_add₀ hv0]
    simp
  have h2 : E * K' = (v : k) ^ (2 : ℤ) • (K' * E) := by
    rw [K'_mul_E hKK' hK'K hKE, smul_smul, ← zpow_add₀ hv0]
    simp
  have e1 : (v : k) ^ c * (v : k) ^ (-2 : ℤ) = (v : k) ^ (c - 2) := by
    rw [← zpow_add₀ hv0]
    rfl
  have e2 : (v : k) ^ (-c) * (v : k) ^ (2 : ℤ) = (v : k) ^ (-(c - 2)) := by
    rw [← zpow_add₀ hv0]
    congr 1
    ring
  unfold kBracket
  rw [mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_smul_comm, mul_smul_comm,
    smul_mul_assoc, smul_mul_assoc, h1, h2, smul_smul, smul_smul, e1, e2]

/-- Moving `F` to the left of `[K; c]` lowers `c` by two: `[K; c] F = F [K; c - 2]`. -/
theorem kBracket_mul_F (hKK' : K * K' = 1) (hK'K : K' * K = 1)
    (hKF : K * F = (v : k) ^ (-2 : ℤ) • (F * K)) (c : ℤ) :
    kBracket v K K' c * F = F * kBracket v K K' (c - 2) := by
  have hv0 : (v : k) ≠ 0 := v.ne_zero
  have h2 := K'_mul_F hKK' hK'K hKF
  have e1 : (v : k) ^ c * (v : k) ^ (-2 : ℤ) = (v : k) ^ (c - 2) := by
    rw [← zpow_add₀ hv0]
    rfl
  have e2 : (v : k) ^ (-c) * (v : k) ^ (2 : ℤ) = (v : k) ^ (-(c - 2)) := by
    rw [← zpow_add₀ hv0]
    congr 1
    ring
  unfold kBracket
  rw [mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_smul_comm, mul_smul_comm,
    smul_mul_assoc, smul_mul_assoc, hKF, h2, smul_smul, smul_smul, e1, e2]

/-- Moving `E` to the right of `[K; c choose t]` lowers `c` by two. -/
theorem E_mul_kBinom (hKK' : K * K' = 1) (hK'K : K' * K = 1)
    (hKE : K * E = (v : k) ^ (2 : ℤ) • (E * K)) (c : ℤ) (t : ℕ) :
    E * kBinom v K K' c t = kBinom v K K' (c - 2) t * E := by
  induction t with
  | zero => simp [kBinom]
  | succ t ih =>
    have e : c - 2 - (t : ℤ) = c - (t : ℤ) - 2 := by ring
    rw [kBinom, kBinom, ← mul_assoc, ih, mul_assoc, mul_smul_comm,
      E_mul_kBracket hKK' hK'K hKE, e, mul_assoc, smul_mul_assoc]

/-- The commutator of `E` with a divided power of `F`:
`E F^(s+1) = F^(s+1) E + F^(s) [K; -s]`. -/
theorem mul_dividedPower_F (hv : ∀ n : ℕ, n ≠ 0 → v ^ n ≠ 1) (hKK' : K * K' = 1)
    (hK'K : K' * K = 1) (hKF : K * F = (v : k) ^ (-2 : ℤ) • (F * K))
    (hEF : E * F - F * E = ((v : k) - (v : k)⁻¹)⁻¹ • (K - K')) (s : ℕ) :
    E * dividedPowerB v F (s + 1) =
      dividedPowerB v F (s + 1) * E + dividedPowerB v F s * kBracket v K K' (-(s : ℤ)) := by
  have hEF' : E * F = F * E + kBracket v K K' 0 := by
    rw [eq_add_of_sub_eq' hEF]
    simp [kBracket]
  induction s with
  | zero =>
    simp [dividedPower_one, dividedPower_zero, hEF']
  | succ s ih =>
    have hs : qInt v (((s + 1 : ℕ) : ℤ) + 1) ≠ 0 := qInt_ne_zero hv (by omega)
    have hLI := qInt_smul_kBracket_add (K := K) (K' := K') hv ((s : ℤ) + 2) 1 (-((s : ℤ) + 1))
    have e1 : (s : ℤ) + 2 - 1 = (s : ℤ) + 1 := by ring
    have e2 : -((s : ℤ) + 1) - 1 = -(s : ℤ) - 2 := by ring
    have e3 : -(s : ℤ) - 2 + ((s : ℤ) + 2) = 0 := by ring
    rw [e1, e2, e3, qInt_one, one_smul] at hLI
    have key : qInt v (((s + 1 : ℕ) : ℤ) + 1) • (E * dividedPowerB v F (s + 1 + 1)) =
        qInt v (((s + 1 : ℕ) : ℤ) + 1) • (dividedPowerB v F (s + 1 + 1) * E +
          dividedPowerB v F (s + 1) * kBracket v K K' (-((s + 1 : ℕ) : ℤ))) := by
      have e4 : (((s + 1 : ℕ) : ℤ) + 1) = (s : ℤ) + 2 := by push_cast; ring
      have e5 : -((s + 1 : ℕ) : ℤ) = -((s : ℤ) + 1) := by push_cast; ring
      rw [← mul_smul_comm, ← dividedPower_mul hv F (s + 1), ← mul_assoc, ih, add_mul, mul_assoc,
        hEF', mul_add, ← mul_assoc, dividedPower_mul hv F (s + 1), mul_assoc (dividedPowerB v F s),
        kBracket_mul_F hKK' hK'K hKF, ← mul_assoc, dividedPower_mul hv F s, e4, e5, smul_add,
        ← mul_smul_comm _ (dividedPowerB v F (s + 1)) (kBracket v K K' (-((s : ℤ) + 1))), ← hLI]
      simp only [smul_mul_assoc, mul_add, mul_smul_comm]
      abel
    exact smul_right_injective U hs key

end Triple

/-- The divided power `x^(n)` with an integer index: it is `0` when `n` is negative. -/
noncomputable def zDividedPower (v : kˣ) (x : U) (n : ℤ) : U :=
  if 0 ≤ n then dividedPowerB v x n.toNat else 0

section ZDividedPower

variable {v : kˣ} {E F K K' : U}

/-- At a natural number the integer-indexed divided power is the divided power. -/
theorem zDividedPower_natCast (x : U) (n : ℕ) :
    zDividedPower v x (n : ℤ) = dividedPowerB v x n := by
  simp [zDividedPower]

/-- The integer-indexed divided power vanishes at negative indices. -/
theorem zDividedPower_of_neg (x : U) {n : ℤ} (h : n < 0) : zDividedPower v x n = 0 := by
  simp [zDividedPower, not_le.mpr h]

/-- The commutator of `E` with a divided power of `F`, for an integer index:
`E F^(n) = F^(n) E + F^(n-1) [K; 1 - n]`. -/
theorem mul_zDividedPower_F (hv : ∀ n : ℕ, n ≠ 0 → v ^ n ≠ 1) (hKK' : K * K' = 1)
    (hK'K : K' * K = 1) (hKF : K * F = (v : k) ^ (-2 : ℤ) • (F * K))
    (hEF : E * F - F * E = ((v : k) - (v : k)⁻¹)⁻¹ • (K - K')) (n : ℤ) :
    E * zDividedPower v F n =
      zDividedPower v F n * E + zDividedPower v F (n - 1) * kBracket v K K' (1 - n) := by
  rcases lt_trichotomy n 0 with h | rfl | h
  · rw [zDividedPower_of_neg F h, zDividedPower_of_neg F (by omega : n - 1 < 0)]
    simp
  · rw [zDividedPower_of_neg F (by omega : (0 : ℤ) - 1 < 0)]
    have : zDividedPower v F 0 = 1 := by
      have := zDividedPower_natCast (v := v) F 0
      simpa [dividedPower_zero] using this
    simp [this]
  · obtain ⟨s, rfl⟩ : ∃ s : ℕ, n = ((s + 1 : ℕ) : ℤ) := ⟨(n - 1).toNat, by push_cast; omega⟩
    have e1 : ((s + 1 : ℕ) : ℤ) - 1 = (s : ℤ) := by push_cast; ring
    have e2 : 1 - ((s + 1 : ℕ) : ℤ) = -(s : ℤ) := by push_cast; ring
    rw [e1, e2, zDividedPower_natCast, zDividedPower_natCast]
    exact mul_dividedPower_F hv hKK' hK'K hKF hEF s

/-- The commutation formula for divided powers,
`E^(r) F^(s) = ∑_{t = 0}^{r} F^(s-t) [K; 2t - r - s choose t] E^(r-t)`,
where `s` is any integer and divided powers of `F` with a negative index are `0`. -/
theorem dividedPower_mul_zDividedPower (hv : ∀ n : ℕ, n ≠ 0 → v ^ n ≠ 1) (hKK' : K * K' = 1)
    (hK'K : K' * K = 1) (hKE : K * E = (v : k) ^ (2 : ℤ) • (E * K))
    (hKF : K * F = (v : k) ^ (-2 : ℤ) • (F * K))
    (hEF : E * F - F * E = ((v : k) - (v : k)⁻¹)⁻¹ • (K - K')) (r : ℕ) (s : ℤ) :
    dividedPowerB v E r * zDividedPower v F s =
      ∑ t ∈ Finset.range (r + 1), zDividedPower v F (s - t) *
        kBinom v K K' (2 * t - r - s) t * dividedPowerB v E (r - t) := by
  induction r with
  | zero => simp [dividedPower_zero, kBinom]
  | succ r ih =>
    have hr : qInt v ((r : ℤ) + 1) ≠ 0 := qInt_ne_zero hv (by omega)
    apply smul_right_injective U hr
    show qInt v ((r : ℤ) + 1) • (dividedPowerB v E (r + 1) * zDividedPower v F s) =
      qInt v ((r : ℤ) + 1) • ∑ t ∈ Finset.range (r + 1 + 1), zDividedPower v F (s - t) *
        kBinom v K K' (2 * t - (r + 1 : ℕ) - s) t * dividedPowerB v E (r + 1 - t)
    rw [← smul_mul_assoc, ← mul_dividedPower hv E r, mul_assoc, ih, Finset.mul_sum,
      Finset.smul_sum]
    -- the three families of terms
    set f : ℕ → U := fun t => qInt v ((r : ℤ) + 1 - t) • (zDividedPower v F (s - t) *
      kBinom v K K' (2 * t - r - s - 2) t * dividedPowerB v E (r + 1 - t)) with hf
    set g : ℕ → U := fun t => zDividedPower v F (s - t - 1) *
      (kBracket v K K' (1 - s + t) * kBinom v K K' (2 * t - r - s) t) *
        dividedPowerB v E (r - t) with hg
    have step1 : ∀ t ∈ Finset.range (r + 1), E * (zDividedPower v F (s - t) *
        kBinom v K K' (2 * t - r - s) t * dividedPowerB v E (r - t)) = f t + g t := by
      intro t ht
      have htr : t ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
      have e1 : (((r - t : ℕ) : ℤ) + 1) = (r : ℤ) + 1 - t := by
        rw [Nat.cast_sub htr]; ring
      have e2 : r - t + 1 = r + 1 - t := by omega
      have e3 : 1 - (s - (t : ℤ)) = 1 - s + t := by ring
      rw [hf, hg]
      simp only
      rw [← mul_assoc, ← mul_assoc, mul_zDividedPower_F hv hKK' hK'K hKF hEF, add_mul, add_mul,
        mul_assoc (zDividedPower v F (s - t)) E, E_mul_kBinom hKK' hK'K hKE,
        mul_assoc (zDividedPower v F (s - t)), mul_assoc (kBinom v K K' (2 * t - r - s - 2) t) E,
        mul_dividedPower hv E (r - t), e1, e2, e3]
      simp only [mul_smul_comm, mul_assoc]
    rw [Finset.sum_congr rfl step1, Finset.sum_add_distrib]
    have hf_last : f (r + 1) = 0 := by
      rw [hf]
      simp
    have hsum_f : ∑ t ∈ Finset.range (r + 1), f t =
        f 0 + ∑ t ∈ Finset.range (r + 1), f (t + 1) := by
      have h1 := Finset.sum_range_succ f (r + 1)
      have h2 := Finset.sum_range_succ' f (r + 1)
      rw [hf_last, add_zero] at h1
      rw [← h1, h2, add_comm]
    rw [hsum_f, Finset.sum_range_succ' _ (r + 1), add_assoc, ← Finset.sum_add_distrib, add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun t ht => ?_
      have htr : t ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
      have hKI := qInt_smul_kBinom_add (K := K) (K' := K') hv hKK' hK'K
        (2 * (t : ℤ) + 1 - r - s) ((r : ℤ) + 1) t
      have e1 : 2 * (t : ℤ) + 1 - r - s - 1 = 2 * t - r - s := by ring
      have e2 : 2 * (t : ℤ) + 1 - r - s - ((t : ℤ) + 1) + ((r : ℤ) + 1) = 1 - s + t := by ring
      have e3 : (r : ℤ) + 1 - ((t : ℤ) + 1) = (r : ℤ) - t := by ring
      rw [e1, e2, e3] at hKI
      have e4 : (r : ℤ) + 1 - ((t + 1 : ℕ) : ℤ) = (r : ℤ) - t := by push_cast; ring
      have e5 : 2 * ((t + 1 : ℕ) : ℤ) - r - s - 2 = 2 * t - r - s := by push_cast; ring
      have e6 : s - ((t + 1 : ℕ) : ℤ) = s - t - 1 := by push_cast; ring
      have e7 : 2 * ((t + 1 : ℕ) : ℤ) - ((r + 1 : ℕ) : ℤ) - s = 2 * (t : ℤ) + 1 - r - s := by
        push_cast; ring
      have e8 : r + 1 - (t + 1) = r - t := by omega
      rw [hf, hg]
      simp only
      rw [e4, e5, e6, e7, e8]
      have e9 : qInt v ((r : ℤ) + 1) • (zDividedPower v F (s - t - 1) *
          kBinom v K K' (2 * (t : ℤ) + 1 - r - s) (t + 1) * dividedPowerB v E (r - t)) =
          zDividedPower v F (s - t - 1) * (qInt v ((r : ℤ) + 1) •
            kBinom v K K' (2 * (t : ℤ) + 1 - r - s) (t + 1)) * dividedPowerB v E (r - t) := by
        simp only [mul_smul_comm, smul_mul_assoc]
      rw [e9, ← hKI]
      simp only [smul_mul_assoc, mul_smul_comm, mul_add, add_mul, mul_assoc]

/-- The commutation formula for divided powers,
`E^(r) F^(s) = ∑_{t = 0}^{min r s} F^(s-t) [K; 2t - r - s choose t] E^(r-t)`. -/
theorem dividedPower_mul_dividedPower (hv : ∀ n : ℕ, n ≠ 0 → v ^ n ≠ 1) (hKK' : K * K' = 1)
    (hK'K : K' * K = 1) (hKE : K * E = (v : k) ^ (2 : ℤ) • (E * K))
    (hKF : K * F = (v : k) ^ (-2 : ℤ) • (F * K))
    (hEF : E * F - F * E = ((v : k) - (v : k)⁻¹)⁻¹ • (K - K')) (r s : ℕ) :
    dividedPowerB v E r * dividedPowerB v F s =
      ∑ t ∈ Finset.range (min r s + 1), dividedPowerB v F (s - t) *
        kBinom v K K' (2 * t - r - s) t * dividedPowerB v E (r - t) := by
  have h := dividedPower_mul_zDividedPower hv hKK' hK'K hKE hKF hEF r (s : ℤ)
  rw [zDividedPower_natCast] at h
  rw [h]
  symm
  have hsub : Finset.range (min r s + 1) ⊆ Finset.range (r + 1) := by
    intro t ht
    rw [Finset.mem_range] at ht ⊢
    omega
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun t ht => ?_
    have hts : t ≤ s := by
      rw [Finset.mem_range] at ht
      omega
    rw [← Nat.cast_sub hts, zDividedPower_natCast]
  · intro t ht ht'
    rw [Finset.mem_range] at ht ht'
    have : (s : ℤ) - t < 0 := by omega
    rw [zDividedPower_of_neg F this, zero_mul, zero_mul]

end ZDividedPower

section Pascal

variable {v : kˣ} {K K' : U}

/-- `[K; c + 1] = v ^ n [K; c + 1 - n] + v ^ (n - 1 - c) [n] K'`. -/
theorem kBracket_add_one (hv : ∀ n : ℕ, n ≠ 0 → v ^ n ≠ 1) (c n : ℤ) :
    kBracket v K K' (c + 1) = (v : k) ^ n • kBracket v K K' (c + 1 - n) +
      ((v : k) ^ (n - 1 - c) * qInt v n) • K' := by
  have hd := sub_inv_ne_zero hv
  have hv0 : (v : k) ≠ 0 := v.ne_zero
  have h1 : ((v : k) - (v : k)⁻¹)⁻¹ * (v : k) ^ (c + 1) =
      (v : k) ^ n * (((v : k) - (v : k)⁻¹)⁻¹ * (v : k) ^ (c + 1 - n)) := by
    simp only [zpow_sub₀ hv0, zpow_add₀ hv0]
    field_simp
  have h2 : ((v : k) - (v : k)⁻¹)⁻¹ * (v : k) ^ (-(c + 1)) =
      (v : k) ^ n * (((v : k) - (v : k)⁻¹)⁻¹ * (v : k) ^ (-(c + 1 - n))) -
        (v : k) ^ (n - 1 - c) * qInt v n := by
    rw [qInt_eq_div v hd]
    simp only [zpow_sub₀ hv0, zpow_add₀ hv0, zpow_neg, zpow_one]
    field_simp
    ring
  calc kBracket v K K' (c + 1)
      = (((v : k) - (v : k)⁻¹)⁻¹ * (v : k) ^ (c + 1)) • K -
          (((v : k) - (v : k)⁻¹)⁻¹ * (v : k) ^ (-(c + 1))) • K' := by
        unfold kBracket
        module
    _ = (v : k) ^ n • kBracket v K K' (c + 1 - n) + ((v : k) ^ (n - 1 - c) * qInt v n) • K' := by
        rw [h1, h2]
        unfold kBracket
        module

/-- Pascal's rule for the binomial elements:
`[K; c + 1 choose t + 1] = v ^ (t + 1) [K; c choose t + 1] + v ^ (t - c) [K; c choose t] K'`. -/
theorem kBinom_succ_succ (hv : ∀ n : ℕ, n ≠ 0 → v ^ n ≠ 1) (hKK' : K * K' = 1)
    (hK'K : K' * K = 1) (c : ℤ) (t : ℕ) :
    kBinom v K K' (c + 1) (t + 1) = (v : k) ^ ((t : ℤ) + 1) • kBinom v K K' c (t + 1) +
      (v : k) ^ ((t : ℤ) - c) • (kBinom v K K' c t * K') := by
  have ht : qInt v ((t : ℤ) + 1) ≠ 0 := qInt_ne_zero hv (by omega)
  have hcomm := commute_kBracket_kBinom v hKK' hK'K (c + 1) c t
  have hb := kBracket_add_one (K := K) (K' := K') hv c ((t : ℤ) + 1)
  have e1 : c + 1 - ((t : ℤ) + 1) = c - t := by ring
  have e2 : (t : ℤ) + 1 - 1 - c = t - c := by ring
  rw [e1, e2] at hb
  rw [kBinom_succ_left v (c + 1) t, add_sub_cancel_right, smul_mul_assoc, hcomm.eq, hb, kBinom]
  simp only [mul_add, mul_smul_comm, smul_add, smul_smul]
  congr 1
  · rw [mul_comm]
  · congr 1
    field_simp

end Pascal

section Membership

variable {v : kˣ} {E F K K' : U}

/-- A subring stable under multiplication by `v` and by `v⁻¹` is stable under multiplication by
every integer power of `v`. -/
theorem zpow_smul_mem (S : Subring U) (hvS : ∀ x ∈ S, (v : k) • x ∈ S)
    (hvS' : ∀ x ∈ S, (v : k)⁻¹ • x ∈ S) (n : ℤ) {x : U} (hx : x ∈ S) : (v : k) ^ n • x ∈ S := by
  have hv0 : (v : k) ≠ 0 := v.ne_zero
  induction n using Int.induction_on with
  | zero => simpa using hx
  | succ n ih =>
    rw [zpow_add_one₀ hv0, mul_comm, mul_smul]
    exact hvS _ ih
  | pred n ih =>
    rw [zpow_sub_one₀ hv0, mul_comm, mul_smul]
    exact hvS' _ ih

/-- **Integrality of the binomial elements.**  Let `S` be a subring of `U` that contains all
divided powers `E^(n)`, `F^(n)` and the element `K'`, and is stable under multiplication
by `v` and by `v⁻¹`.  Then `S` contains every `[K; c choose t]`. -/
theorem kBinom_mem (hv : ∀ n : ℕ, n ≠ 0 → v ^ n ≠ 1) (hKK' : K * K' = 1)
    (hK'K : K' * K = 1) (hKE : K * E = (v : k) ^ (2 : ℤ) • (E * K))
    (hKF : K * F = (v : k) ^ (-2 : ℤ) • (F * K))
    (hEF : E * F - F * E = ((v : k) - (v : k)⁻¹)⁻¹ • (K - K')) (S : Subring U)
    (hE : ∀ n, dividedPowerB v E n ∈ S) (hF : ∀ n, dividedPowerB v F n ∈ S)
    (hK' : K' ∈ S) (hvS : ∀ x ∈ S, (v : k) • x ∈ S) (hvS' : ∀ x ∈ S, (v : k)⁻¹ • x ∈ S)
    (c : ℤ) (t : ℕ) : kBinom v K K' c t ∈ S := by
  have hv0 : (v : k) ≠ 0 := v.ne_zero
  have hzF : ∀ n : ℤ, zDividedPower v F n ∈ S := by
    intro n
    unfold zDividedPower
    split_ifs
    · exact hF _
    · exact S.zero_mem
  induction t using Nat.strong_induction_on generalizing c with
  | _ t IH =>
    rcases t with _ | t
    · exact S.one_mem
    · -- the case `c = 0`, from the commutation formula for `E^(t+1) F^(t+1)`
      have h0 : kBinom v K K' 0 (t + 1) ∈ S := by
        have h := dividedPower_mul_zDividedPower hv hKK' hK'K hKE hKF hEF (t + 1)
          ((t + 1 : ℕ) : ℤ)
        rw [zDividedPower_natCast, Finset.sum_range_succ] at h
        have e1 : ((t + 1 : ℕ) : ℤ) - ((t + 1 : ℕ) : ℤ) = 0 := sub_self _
        have e2 : 2 * ((t + 1 : ℕ) : ℤ) - ((t + 1 : ℕ) : ℤ) - ((t + 1 : ℕ) : ℤ) = 0 := by ring
        have e3 : zDividedPower v F 0 = 1 := by
          have := zDividedPower_natCast (v := v) F 0
          simpa [dividedPower_zero] using this
        rw [e1, e2, e3, Nat.sub_self, dividedPower_zero, one_mul, mul_one] at h
        rw [eq_sub_of_add_eq' h.symm]
        refine S.sub_mem (S.mul_mem (hE _) (hF _)) (S.sum_mem fun j hj => ?_)
        exact S.mul_mem (S.mul_mem (hzF _) (IH j (Finset.mem_range.mp hj) _)) (hE _)
      induction c using Int.induction_on with
      | zero => exact h0
      | succ c ih =>
        rw [kBinom_succ_succ hv hKK' hK'K]
        exact S.add_mem (zpow_smul_mem S hvS hvS' _ ih)
          (zpow_smul_mem S hvS hvS' _ (S.mul_mem (IH t (Nat.lt_succ_self t) _) hK'))
      | pred c ih =>
        have h := kBinom_succ_succ (K := K) (K' := K') hv hKK' hK'K (-(c : ℤ) - 1) t
        rw [sub_add_cancel] at h
        have h' : kBinom v K K' (-(c : ℤ) - 1) (t + 1) =
            (v : k) ^ (-((t : ℤ) + 1)) • (kBinom v K K' (-(c : ℤ)) (t + 1) -
              (v : k) ^ ((t : ℤ) - (-(c : ℤ) - 1)) • (kBinom v K K' (-(c : ℤ) - 1) t * K')) := by
          rw [h, add_sub_cancel_right, smul_smul, ← zpow_add₀ hv0, neg_add_cancel, zpow_zero,
            one_smul]
        rw [h']
        exact zpow_smul_mem S hvS hvS' _ (S.sub_mem ih
          (zpow_smul_mem S hvS hvS' _ (S.mul_mem (IH t (Nat.lt_succ_self t) _) hK')))

end Membership

section Eigenvalue

variable {v : kˣ} {K K' : U} {M : Type*} [AddCommGroup M] [Module k M] [Module U M]
  [IsScalarTower k U M]

/-- On a vector `x` with `K x = v ^ m x` and `K' x = v ^ (-m) x` the element `[K; c]` acts as the
quantum integer `[m + c]`. -/
theorem kBracket_smul_eq (hv : ∀ n : ℕ, n ≠ 0 → v ^ n ≠ 1) {x : M} (m : ℤ)
    (hK : K • x = (v : k) ^ m • x) (hK' : K' • x = (v : k) ^ (-m) • x) (c : ℤ) :
    kBracket v K K' c • x = qInt v (m + c) • x := by
  have hd := sub_inv_ne_zero hv
  have hv0 : (v : k) ≠ 0 := v.ne_zero
  have h1 : ((v : k) - (v : k)⁻¹)⁻¹ * ((v : k) ^ c * (v : k) ^ m - (v : k) ^ (-c) * (v : k) ^ (-m))
      = qInt v (m + c) := by
    rw [qInt_eq_div v hd]
    simp only [zpow_add₀ hv0, zpow_neg]
    field_simp
  unfold kBracket
  rw [smul_assoc, sub_smul, smul_assoc, smul_assoc, hK, hK', smul_smul, smul_smul, ← sub_smul,
    smul_smul, h1]

/-- On a vector `x` with `K x = v ^ m x` and `K' x = v ^ (-m) x` the element `[K; c choose t]`
acts as the scalar `∏_{j = 0}^{t - 1} [m + c - j] / [j + 1]`. -/
theorem kBinom_smul_eq (hv : ∀ n : ℕ, n ≠ 0 → v ^ n ≠ 1) {x : M} (m : ℤ)
    (hK : K • x = (v : k) ^ m • x) (hK' : K' • x = (v : k) ^ (-m) • x) (c : ℤ) (t : ℕ) :
    kBinom v K K' c t • x =
      (∏ j ∈ Finset.range t, (qInt v ((j : ℤ) + 1))⁻¹ * qInt v (m + c - j)) • x := by
  induction t with
  | zero => simp [kBinom]
  | succ t ih =>
    have e : m + (c - (t : ℤ)) = m + c - t := by ring
    rw [kBinom, mul_smul, smul_assoc, kBracket_smul_eq hv m hK hK', smul_comm, smul_comm _ _ x,
      ih, smul_smul, smul_smul, Finset.prod_range_succ, e]
    congr 1
    ring

/-- For a natural number `n` the scalar `∏_{j = 0}^{t - 1} [n - j] / [j + 1]` is the Gaussian
binomial coefficient `n` over `t`, when `v` is not a root of unity. -/
theorem prod_qInt_eq_qBinomial (hv : ∀ n : ℕ, n ≠ 0 → v ^ n ≠ 1) (n t : ℕ) :
    ∏ j ∈ Finset.range t, (qInt v ((j : ℤ) + 1))⁻¹ * qInt v ((n : ℤ) - j) = qBinomial v n t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have ht : qInt v ((t : ℤ) + 1) ≠ 0 := qInt_ne_zero hv (by omega)
    have h := qInt_mul_qBinomial_succ v n t
    rw [Finset.prod_range_succ, ih]
    field_simp
    linear_combination -h

/-- For an integer `m` the scalar `∏_{j = 0}^{t - 1} [m - j] / [j + 1]` is the Gaussian binomial
coefficient with upper argument `m`: it is `[m choose t]` for `m ≥ 0` and
`(-1) ^ t [t - m - 1 choose t]` for `m < 0`, when `v` is not a root of unity. -/
theorem prod_qInt_eq_ite (hv : ∀ n : ℕ, n ≠ 0 → v ^ n ≠ 1) (m : ℤ) (t : ℕ) :
    ∏ j ∈ Finset.range t, (qInt v ((j : ℤ) + 1))⁻¹ * qInt v (m - j) =
      if 0 ≤ m then qBinomial v m.toNat t
      else (-1) ^ t * qBinomial v ((-m).toNat + t - 1) t := by
  split_ifs with hm
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hm
    rw [Int.toNat_natCast]
    exact prod_qInt_eq_qBinomial hv n t
  · obtain ⟨a, ha⟩ : ∃ a : ℕ, m = -((a : ℤ) + 1) := ⟨(-m - 1).toNat, by omega⟩
    subst ha
    have e1 : (-(-((a : ℤ) + 1))).toNat + t - 1 = a + t := by omega
    rw [e1, ← prod_qInt_eq_qBinomial hv (a + t) t, Finset.prod_mul_distrib,
      Finset.prod_mul_distrib, ← mul_assoc, mul_comm ((-1 : k) ^ t), mul_assoc]
    congr 1
    have e2 : ∀ j ∈ Finset.range t, qInt v (-((a : ℤ) + 1) - j) = -1 * qInt v ((a : ℤ) + 1 + j) := by
      intro j _
      rw [neg_one_mul, ← qInt_neg]
      congr 1
      ring
    rw [Finset.prod_congr rfl e2, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    congr 1
    rw [← Finset.prod_range_reflect]
    refine Finset.prod_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    congr 1
    push_cast [Nat.cast_sub (by omega : j ≤ t - 1), Nat.cast_sub (by omega : 1 ≤ t)]
    ring

end Eigenvalue

end KBinomial

end QuantumGroup
