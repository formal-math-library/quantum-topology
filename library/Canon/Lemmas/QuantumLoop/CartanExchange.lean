/-
Exchange relations of the Cartan series with a current.
-/
import Canon.Lemmas.QuantumAffine.Exchange
import Canon.Lemmas.QuantumLoop.Exponential
import Canon.Lemmas.QuantumLoop.Relations

/-!
# Exchange relations of the Cartan series

For `φ n = k (exp G) n` with `k x l = t x l k` and `[m G m, x l] = (t^m - t^(-m)) x (l + m)`, the
series `φ`, continued by zero to negative modes, satisfies
`φ (n+1) x l - t φ n x (l+1) = t x l φ (n+1) - x (l+1) φ n` for all integers `n`, and so does the
series in the opposite direction.  Such a relation moves a mode of `φ` to the right of a current
with the coefficients `shiftCoeff t`.

## Main statements

* `QuantumLoop.exchange_expCoeff`, `QuantumLoop.exchange_expCoeff_neg`.
* `QuantumLoop.move_of_exchange`.
-/

namespace QuantumLoop

open PowerSeries Finset

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

/-- An exchange relation moves a mode of a series to the right of a current. -/
theorem move_of_exchange {t : K} {φ x : ℤ → A} (hneg : ∀ n < 0, φ n = 0)
    (hexch : ∀ n l, φ (n + 1) * x l - t • (φ n * x (l + 1)) =
      t • (x l * φ (n + 1)) - x (l + 1) * φ n)
    (m : ℕ) (l : ℤ) :
    φ m * x l = ∑ e ∈ range (m + 1), shiftCoeff t e • (x (l + e) * φ ((m - e : ℕ) : ℤ)) := by
  induction m generalizing l with
  | zero =>
    have h := hexch (-1) l
    rw [hneg (-1) (by norm_num), zero_mul, mul_zero, smul_zero, sub_zero, sub_zero,
      show (-1 : ℤ) + 1 = 0 by norm_num] at h
    simpa [shiftCoeff] using h
  | succ m ih =>
    have h := hexch m l
    rw [sub_eq_iff_eq_add, ih (l + 1), smul_sum, sum_range_succ' _ m] at h
    have h2 : ∀ e : ℕ, t • shiftCoeff t (e + 1) • (x (l + 1 + ((e + 1 : ℕ) : ℤ)) *
        φ ((m - (e + 1) : ℕ) : ℤ)) = shiftCoeff t (e + 1 + 1) •
        (x (l + ((e + 1 + 1 : ℕ) : ℤ)) * φ ((m + 1 - (e + 1 + 1) : ℕ) : ℤ)) := fun e => by
      rw [smul_smul, show m + 1 - (e + 1 + 1) = m - (e + 1) by omega,
        show l + ((e + 1 + 1 : ℕ) : ℤ) = l + 1 + ((e + 1 : ℕ) : ℤ) by push_cast; ring]
      congr 1
      simp only [shiftCoeff]
      ring
    rw [sum_congr rfl fun e _ => h2 e] at h
    rw [Nat.cast_succ, h, sum_range_succ' _ (m + 1), sum_range_succ' _ m]
    simp only [shiftCoeff, Nat.sub_zero, Nat.cast_zero, add_zero, pow_zero, mul_one,
      Nat.add_sub_cancel, zero_add, Nat.cast_succ]
    rw [smul_smul, show (t * t : K) = (t ^ 2 - 1) + 1 by ring, add_smul, one_smul]
    abel

variable [CharZero K] {t : K} {k : A} {G : A⟦X⟧}

/-- The exchange relation of `k exp G`, continued by zero to negative modes. -/
theorem exchange_expCoeff (ht : t ≠ 0) (h0 : coeff 0 G = 0)
    (hcomm : ∀ i j, Commute (coeff i G) (coeff j G)) (x : ℤ → A)
    (hkx : ∀ l, k * x l = t • (x l * k))
    (hGx : ∀ (m : ℕ) (l : ℤ), ((m + 1 : ℕ) : K) • (coeff (m + 1) G * x l - x l * coeff (m + 1) G)
      = (t ^ (m + 1) - t⁻¹ ^ (m + 1)) • x (l + (m + 1)))
    (n l : ℤ) :
    (if 0 ≤ n + 1 then k * expCoeff K G (n + 1).toNat else 0) * x l -
        t • ((if 0 ≤ n then k * expCoeff K G n.toNat else 0) * x (l + 1)) =
      t • (x l * (if 0 ≤ n + 1 then k * expCoeff K G (n + 1).toNat else 0)) -
        x (l + 1) * (if 0 ≤ n then k * expCoeff K G n.toNat else 0) := by
  have hE0 : expCoeff K G 0 = 1 := by simp [expCoeff]
  rcases lt_trichotomy n (-1) with hn | rfl | hn
  · rw [if_neg (by omega), if_neg (by omega)]
    simp
  · simp [hE0, hkx]
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ n by omega)
  rw [if_pos (by omega), if_pos (by omega), Int.toNat_natCast,
    show ((m : ℤ) + 1).toNat = m + 1 by omega]
  have hex := _root_.QuantumAffine.exchange_of_commutator ht
    (fun r => (r : K) • coeff r G) (fun s => expCoeff K G s) x hE0
    (fun s => by
      rw [natCast_smul_expCoeff h0 hcomm]
      simp)
    (fun r s => by rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, hGx])
    m l
  have h := congrArg (k * ·) hex
  simp only [mul_sub, mul_smul_comm, ← mul_assoc, hkx, smul_mul_assoc, smul_smul,
    inv_mul_cancel₀ ht, one_smul] at h
  simpa only [mul_assoc, smul_smul] using h

/-- The exchange relation of the series in the opposite direction: `k exp G` with
`k x l = t⁻¹ x l k`, read at the modes `-n`. -/
theorem exchange_expCoeff_neg (ht : t ≠ 0) (h0 : coeff 0 G = 0)
    (hcomm : ∀ i j, Commute (coeff i G) (coeff j G)) (x : ℤ → A)
    (hkx : ∀ l, k * x l = t⁻¹ • (x l * k))
    (hGx : ∀ (m : ℕ) (l : ℤ), ((m + 1 : ℕ) : K) • (coeff (m + 1) G * x l - x l * coeff (m + 1) G)
      = (t⁻¹ ^ (m + 1) - t ^ (m + 1)) • x (l - (m + 1)))
    (n l : ℤ) :
    (if 0 ≤ -(n + 1) then k * expCoeff K G (-(n + 1)).toNat else 0) * x l -
        t • ((if 0 ≤ -n then k * expCoeff K G (-n).toNat else 0) * x (l + 1)) =
      t • (x l * (if 0 ≤ -(n + 1) then k * expCoeff K G (-(n + 1)).toNat else 0)) -
        x (l + 1) * (if 0 ≤ -n then k * expCoeff K G (-n).toNat else 0) := by
  have h := exchange_expCoeff (inv_ne_zero ht) h0 hcomm (fun j => x (-j)) (fun j => hkx (-j))
    (fun m j => by rw [hGx, inv_inv, show -j - ((m : ℤ) + 1) = -(j + (m + 1)) by ring])
    (-(n + 1)) (-(l + 1))
  rw [show -(n + 1) + 1 = -n by ring, show -(-(l + 1)) = l + 1 by ring,
    show -(-(l + 1) + 1) = l by ring] at h
  have h' := congrArg (t • ·) h
  simp only [smul_sub, smul_smul, mul_inv_cancel₀ ht, one_smul] at h'
  rw [← neg_sub, h', neg_sub]

end QuantumLoop
