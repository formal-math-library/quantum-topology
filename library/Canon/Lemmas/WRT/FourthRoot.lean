/-
Fourth roots of complex roots of unity.
-/
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Fourth roots of complex roots of unity

The invariants of Witten, Reshetikhin and Turaev at a root of unity `ζ` of order `r` are computed
from a fourth root `A` of `ζ` that is a primitive `4r`-th root of unity, the variable of the
Kauffman bracket. This file collects the elementary facts on such fourth roots.

## Main results

* `WRT.exists_isPrimitiveRoot_pow_four_eq`: every complex root of unity `ζ`, of order `r`, is the
  fourth power of a primitive `4r`-th root of unity.
* `WRT.isPrimitiveRoot_neg_of_four_mul`: the negative of a primitive `4r`-th root of unity is a
  primitive `4r`-th root of unity; it has the same fourth power.
-/

namespace WRT

/-- Every complex root of unity `ζ`, of order `r`, is the fourth power of a primitive `4r`-th
root of unity. -/
theorem exists_isPrimitiveRoot_pow_four_eq {ζ : ℂ} (hζ : IsOfFinOrder ζ) :
    ∃ A : ℂˣ, (A : ℂ) ^ 4 = ζ ∧ IsPrimitiveRoot (A : ℂ) (4 * orderOf ζ) := by
  have hr : 0 < orderOf ζ := orderOf_pos_iff.mpr hζ
  have h4r : 4 * orderOf ζ ≠ 0 := by omega
  have hB := Complex.isPrimitiveRoot_exp (4 * orderOf ζ) h4r
  set B : ℂ := Complex.exp (2 * Real.pi * Complex.I / (4 * orderOf ζ : ℕ)) with hBdef
  have hB4 : IsPrimitiveRoot (B ^ 4) (orderOf ζ) := hB.pow (by omega) rfl
  have : NeZero (orderOf ζ) := ⟨hr.ne'⟩
  obtain ⟨k, -, hk, hkζ⟩ := (hB4.isPrimitiveRoot_iff).mp (IsPrimitiveRoot.orderOf ζ)
  obtain ⟨k', hk'odd, hk'cop, hk'ζ⟩ : ∃ k' : ℕ, Odd k' ∧ k'.Coprime (orderOf ζ) ∧
      (B ^ 4) ^ k' = ζ := by
    rcases Nat.even_or_odd k with hev | hodd
    · refine ⟨k + orderOf ζ, ?_, ?_, ?_⟩
      · have hrodd : Odd (orderOf ζ) := by
          rcases Nat.even_or_odd (orderOf ζ) with h | h
          · exfalso
            have h2 : 2 ∣ Nat.gcd k (orderOf ζ) := Nat.dvd_gcd hev.two_dvd h.two_dvd
            rw [hk] at h2
            omega
          · exact h
        exact hev.add_odd hrodd
      · simpa using hk
      · rw [pow_add, hkζ, hB4.pow_eq_one, mul_one]
    · exact ⟨k, hodd, hk, hkζ⟩
  have hcop : k'.Coprime (4 * orderOf ζ) :=
    Nat.Coprime.mul_right ((Nat.coprime_two_right.mpr hk'odd).pow_right 2) hk'cop
  have hA := hB.pow_of_coprime k' hcop
  have hA0 : B ^ k' ≠ 0 := hA.ne_zero h4r
  refine ⟨Units.mk0 (B ^ k') hA0, ?_, hA⟩
  rw [Units.val_mk0, ← pow_mul, mul_comm, pow_mul, hk'ζ]

/-- The negative of a primitive `4r`-th root of unity, `r ≠ 0`, is a primitive `4r`-th root of
unity. -/
theorem isPrimitiveRoot_neg_of_four_mul {a : ℂ} {r : ℕ} (hr : r ≠ 0)
    (ha : IsPrimitiveRoot a (4 * r)) : IsPrimitiveRoot (-a) (4 * r) := by
  have h2 : a ^ (2 * r) = -1 :=
    (ha.pow (by omega) (by ring : 4 * r = 2 * r * 2)).eq_neg_one_of_two_right
  have hneg : -a = a ^ (1 + 2 * r) := by
    rw [pow_add, pow_one, h2]
    ring
  rw [hneg]
  refine ha.pow_of_coprime _ (Nat.Coprime.mul_right ?_ ?_)
  · exact (Nat.coprime_two_right.mpr ⟨r, by ring⟩).pow_right 2
  · simp

end WRT
