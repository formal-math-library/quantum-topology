/-
The pairing with the modes of a rational series as a sum of residues.
-/
import Canon.Lemmas.Cluster.ResidueRank.TopCoeff
import Canon.Lemmas.QuantumAffine.HernandezLeclerc.Truncated.PairingValue
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.Inductions

/-!
# The modes of a rational series

When `s` is the expansion of `num / den` at infinity and `s'` its value at zero, the pairing of a
polynomial `P` with the modes is the sum of the residues of `(num / den - s') / u * P`.

## Main results

* `QuantumAffine.modeFunctional_eq_topCoeff`.
-/

open Polynomial Cluster.ResidueRank

namespace QuantumAffine

variable {R : Type*} [CommRing R]

/-- **The modes of a rational series**: the pairing with them is a sum of residues. -/
theorem modeFunctional_eq_topCoeff [Nontrivial R] {num den : R[X]} {s : PowerSeries R} {s' : R}
    (hden : den.Monic) (hdeg : num.natDegree ≤ den.natDegree) (hm : den.natDegree ≠ 0)
    (hs : s * (den.reflect den.natDegree : R[X]) =
      ((num.reflect den.natDegree : R[X]) : PowerSeries R))
    (h0 : num.coeff 0 = s' * den.coeff 0) (P : R[X]) :
    modeFunctional s s' P = topCoeff den ((num - C s' * den).divX * P) := by
  set m := den.natDegree with hmdef
  set H := (num - C s' * den).divX with hH
  set S := s - PowerSeries.C s' with hS
  set B : PowerSeries R := ((den.reflect m : R[X]) : PowerSeries R) with hB
  have hBc : ∀ i, PowerSeries.coeff i B = den.coeff (revAt m i) := fun i => by
    rw [hB, Polynomial.coeff_coe, coeff_reflect]
  have hHc : ∀ i, m ≤ i → H.coeff i = 0 := fun i hi => by
    rw [hH, coeff_divX, coeff_sub, coeff_C_mul,
      coeff_eq_zero_of_natDegree_lt (p := num) (by omega),
      coeff_eq_zero_of_natDegree_lt (p := den) (by omega), mul_zero, sub_zero]
  have hrc : ∀ n i, m ≤ i → ((H * X ^ n) %ₘ den).coeff i = 0 := fun n i hi =>
    coeff_eq_zero_of_natDegree_lt ((natDegree_modByMonic_lt _ hden fun h => hm (by
      rw [hmdef, h, natDegree_one])).trans_le hi)
  have hsucc : ∀ n, (H * X ^ (n + 1)) %ₘ den =
      (H * X ^ n) %ₘ den * X - C (((H * X ^ n) %ₘ den).coeff (m - 1)) * den := fun n => by
    refine (div_modByMonic_unique ((H * X ^ n) /ₘ den * X +
      C (((H * X ^ n) %ₘ den).coeff (m - 1))) _ hden ⟨?_, ?_⟩).2
    · rw [pow_succ, ← mul_assoc]
      conv_rhs => rw [← modByMonic_add_div (H * X ^ n) den]
      ring
    · rw [degree_eq_natDegree hden.ne_zero, degree_lt_iff_coeff_zero]
      intro i hi
      change m ≤ i at hi
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      rw [coeff_sub, coeff_mul_X, coeff_C_mul]
      rcases eq_or_ne m (j + 1) with h | h
      · rw [show j = m - 1 by omega, show den.coeff (m - 1 + 1) = 1 by
          rw [show m - 1 + 1 = den.natDegree by omega]; exact hden.coeff_natDegree, mul_one,
          sub_self]
      · rw [hrc n j (by omega), coeff_eq_zero_of_natDegree_lt (p := den) (by omega), mul_zero,
          sub_zero]
  set T : ℕ → PowerSeries R :=
    fun n => PowerSeries.mk fun i => PowerSeries.coeff (n + i) S with hT
  have key : ∀ n k, PowerSeries.coeff k (B * T n) =
      if k < m then ((H * X ^ n) %ₘ den).coeff (m - 1 - k) else 0 := by
    intro n
    induction n with
    | zero =>
      intro k
      have hT0 : T 0 = S := PowerSeries.ext fun i => by simp [hT]
      have hH0 : H %ₘ den = H := (modByMonic_eq_self_iff hden).2 (by
        rw [degree_eq_natDegree hden.ne_zero, degree_lt_iff_coeff_zero]
        exact hHc)
      have hBS : B * S = ((num.reflect m : R[X]) : PowerSeries R) - PowerSeries.C s' * B := by
        rw [hS, mul_sub, mul_comm B s, hB, hs]
        ring
      rw [hT0, hBS, map_sub, PowerSeries.coeff_C_mul, hBc, Polynomial.coeff_coe, coeff_reflect,
        pow_zero, mul_one, hH0]
      split_ifs with hk
      · rw [revAt_le hk.le, hH, coeff_divX, coeff_sub, coeff_C_mul,
          show m - 1 - k + 1 = m - k by omega]
      · rcases eq_or_lt_of_le (not_lt.1 hk) with h | h
        · rw [← h, revAt_le le_rfl, Nat.sub_self, h0, sub_self]
        · rw [revAt_eq_self_of_lt h, coeff_eq_zero_of_natDegree_lt (p := num) (by omega),
            coeff_eq_zero_of_natDegree_lt (p := den) (by omega), mul_zero, sub_zero]
    | succ n ih =>
      intro k
      have hsplit : T n =
          PowerSeries.C (PowerSeries.coeff n S) + PowerSeries.X * T (n + 1) := by
        refine PowerSeries.ext fun i => ?_
        rcases i with - | i
        · simp [hT]
        · rw [map_add, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C, if_neg i.succ_ne_zero,
            zero_add]
          simp only [hT, PowerSeries.coeff_mk]
          congr 2
          omega
      have hz := ih 0
      rw [if_pos (Nat.pos_of_ne_zero hm), Nat.sub_zero, PowerSeries.coeff_zero_eq_constantCoeff,
        map_mul, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, hBc, revAt_le (Nat.zero_le _),
        Nat.sub_zero, hmdef, hden.coeff_natDegree, one_mul] at hz
      have hk := ih (k + 1)
      rw [hsplit, mul_add, map_add, PowerSeries.coeff_mul_C, mul_left_comm B,
        PowerSeries.coeff_succ_X_mul, hBc] at hk
      rw [eq_sub_of_add_eq' hk, hsucc]
      have hz' : PowerSeries.coeff n S = ((H * X ^ n) %ₘ den).coeff (m - 1) := by
        rw [← hz]
        simp [hT]
      rw [hz']
      split_ifs with h1 h2 h2
      · rw [coeff_sub, coeff_C_mul, revAt_le h1.le, show m - 1 - k = m - (k + 1) - 1 + 1 by omega,
          coeff_mul_X, show m - (k + 1) = m - 1 - (k + 1) + 1 by omega,
          Nat.add_sub_cancel, mul_comm]
        ring
      · exact absurd (show k < m by omega) h2
      · rw [coeff_sub, coeff_C_mul, show m - 1 - k = 0 by omega, mul_coeff_zero, coeff_X_zero,
          mul_zero, show revAt m (k + 1) = 0 by rw [revAt_le (by omega)]; omega, mul_comm]
      · rw [revAt_eq_self_of_lt (by omega), coeff_eq_zero_of_natDegree_lt (p := den) (by omega),
          zero_mul, sub_zero]
  have hval : ∀ n, topCoeff den (H * X ^ n) = PowerSeries.coeff n S := fun n => by
    have h := key n 0
    rw [if_pos (Nat.pos_of_ne_zero hm), Nat.sub_zero, PowerSeries.coeff_zero_eq_constantCoeff,
      map_mul, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, hBc, revAt_le (Nat.zero_le _),
      Nat.sub_zero, hmdef, hden.coeff_natDegree, one_mul] at h
    rw [topCoeff_apply, ← hmdef, ← h]
    simp [hT]
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => rw [map_add, mul_add, map_add, hP, hQ]
  | monomial n r =>
    rw [modeFunctional_apply, sum_monomial_index r _ (zero_mul _), ← C_mul_X_pow_eq_monomial,
      mul_left_comm _ (C r), show C r * (H * X ^ n) = r • (H * X ^ n) from (smul_eq_C_mul r).symm,
      map_smul, hval, coeff_C_mul_X_pow, hS, map_sub,
      PowerSeries.coeff_C, smul_eq_mul]
    split_ifs <;> first | omega | ring

end QuantumAffine
