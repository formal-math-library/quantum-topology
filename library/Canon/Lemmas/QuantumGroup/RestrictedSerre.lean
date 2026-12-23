/-
The quantum Serre relations of the restricted quantum group, written with divided powers.
-/
import Canon.Lemmas.QuantumGroup.RestrictedCharacter

/-!
# The Serre relations with divided powers

The quantum Serre relation between `x` and `y` with exponent `n` at `v` reads, after division by
the quantum factorial `[n]!`, `∑_s (-1)^s x^(s) y x^(n - s) = 0` with the divided powers
`x^(s) = x ^ s / [s]!`.  In this form it holds in the integral form of the generic quantum group
and so in the restricted quantum group at every parameter, also where `[n]!` vanishes.

* `QuantumGroup.sum_dividedPower_mul_mul_dividedPower`: the passage between the two forms in an
  algebra over a field, where `[n]! ≠ 0`.
* `QuantumGroup.RestrictedUq.sum_E_mul_E_mul_E`, `QuantumGroup.RestrictedUq.sum_F_mul_F_mul_F`:
  the Serre relations with divided powers in the restricted quantum group.
-/

namespace QuantumGroup

/-- In an algebra over a field, where `[n]! ≠ 0`: if the quantum Serre element of `x` and `y`
vanishes, then `∑_s (-1)^s x^(s) y x^(n - s) = 0`, the sum over `s = 0, …, n` and `x^(s)` the
divided powers. -/
theorem sum_dividedPower_mul_mul_dividedPower {k U : Type*} [Field k] [Ring U] [Algebra k U]
    (v : kˣ) (n : ℕ) (hn : qFactorial v n ≠ 0) (x y : U) (h : qSerre k v n x y = 0) :
    ∑ s ∈ Finset.range (n + 1),
      (-1 : U) ^ s * (dividedPowerB v x s * y * dividedPowerB v x (n - s)) = 0 := by
  have hterm : ∀ s ∈ Finset.range (n + 1),
      qFactorial v n • ((-1 : U) ^ s * (dividedPowerB v x s * y * dividedPowerB v x (n - s))) =
        (-1 : k) ^ n • (((-1 : k) ^ (n - s) * qBinomial v n (n - s)) •
          (x ^ (n - (n - s)) * y * x ^ (n - s))) := by
    intro s hs
    have hsn : s ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    have hfac := qBinomial_mul_qFactorial v hsn
    have h1 : qFactorial v s ≠ 0 := by
      intro h0
      rw [h0, zero_mul, mul_zero] at hfac
      exact hn hfac.symm
    have h2 : qFactorial v (n - s) ≠ 0 := by
      intro h0
      rw [h0, mul_zero, mul_zero] at hfac
      exact hn hfac.symm
    have hsign : (-1 : k) ^ s = (-1) ^ n * (-1) ^ (n - s) := by
      have h3 : n + (n - s) = s + 2 * (n - s) := by omega
      rw [← pow_add, h3, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
    have hU : (-1 : U) ^ s = algebraMap k U ((-1) ^ s) := by
      rw [map_pow, map_neg, map_one]
    rw [Nat.sub_sub_self hsn, qBinomial_symm v hsn, ← qFactorial_smul_dividedPower v x h1,
      ← qFactorial_smul_dividedPower v x h2, hU, ← Algebra.smul_def, smul_mul_assoc,
      smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul, smul_smul, smul_smul]
    congr 1
    rw [hsign, ← hfac]
    ring
  have hsum : qFactorial v n • ∑ s ∈ Finset.range (n + 1),
      (-1 : U) ^ s * (dividedPowerB v x s * y * dividedPowerB v x (n - s)) = 0 := by
    rw [Finset.smul_sum, Finset.sum_congr rfl hterm, ← Finset.smul_sum]
    have hr := Finset.sum_range_reflect
      (fun l => ((-1 : k) ^ l * qBinomial v n l) • (x ^ (n - l) * y * x ^ l)) (n + 1)
    simp only [Nat.add_sub_cancel] at hr
    rw [hr]
    change (-1 : k) ^ n • qSerre k v n x y = 0
    rw [h, smul_zero]
  exact (smul_eq_zero.mp hsum).resolve_left hn

namespace RestrictedUq

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} (R : LatticeDatum C Λ)
  (B : Type*) [CommRing B] (ζ : Bˣ)

/-- The quantum Serre relation between `E_i` and `E_j`, `i ≠ j`, with divided powers:
`∑_s (-1)^s E_i^(s) E_j E_i^(1 - a_ij - s) = 0` in the restricted quantum group at any `ζ`, the
sum over `s = 0, …, 1 - a_ij`. -/
theorem sum_E_mul_E_mul_E {i j : I} (hij : i ≠ j) :
    ∑ s ∈ Finset.range (C.serreExp i j + 1), (-1 : RestrictedUq R B ζ) ^ s *
      (E R B ζ i s * E R B ζ j 1 * E R B ζ i (C.serreExp i j - s)) = 0 := by
  have hgen : qFactorial (genericParameter ℚ ^ C.d i) (C.serreExp i j) ≠ 0 :=
    qFactorial_ne_zero _ (pow_zpow_eq_one (genericParameter ℚ) ratFuncX_zpow_eq_one
      (C.d_pos i).ne') _
  have h : ∑ s ∈ Finset.range (C.serreExp i j + 1), (-1 : Uq.lusztigForm ℤ ℚ R) ^ s *
      ((⟨dividedPowerB (genericParameter ℚ ^ C.d i)
          (Uq.E (RatFunc ℚ) (genericParameter ℚ) R i) s,
            Algebra.subset_adjoin (Or.inl (Or.inl ⟨i, s, rfl⟩))⟩ : Uq.lusztigForm ℤ ℚ R) *
        ⟨dividedPowerB (genericParameter ℚ ^ C.d j)
          (Uq.E (RatFunc ℚ) (genericParameter ℚ) R j) 1,
            Algebra.subset_adjoin (Or.inl (Or.inl ⟨j, 1, rfl⟩))⟩ *
        ⟨dividedPowerB (genericParameter ℚ ^ C.d i)
          (Uq.E (RatFunc ℚ) (genericParameter ℚ) R i) (C.serreExp i j - s),
            Algebra.subset_adjoin (Or.inl (Or.inl ⟨i, C.serreExp i j - s, rfl⟩))⟩) = 0 := by
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum]
    have h1 := sum_dividedPower_mul_mul_dividedPower (genericParameter ℚ ^ C.d i)
      (C.serreExp i j) hgen (Uq.E (RatFunc ℚ) (genericParameter ℚ) R i)
      (Uq.E (RatFunc ℚ) (genericParameter ℚ) R j) (Uq.qSerre_E hij)
    refine Eq.trans (Finset.sum_congr rfl fun s _ => ?_) h1
    change (-1 : Uq (RatFunc ℚ) (genericParameter ℚ) R) ^ s *
      (dividedPowerB (genericParameter ℚ ^ C.d i)
          (Uq.E (RatFunc ℚ) (genericParameter ℚ) R i) s *
        dividedPowerB (genericParameter ℚ ^ C.d j)
          (Uq.E (RatFunc ℚ) (genericParameter ℚ) R j) 1 *
        dividedPowerB (genericParameter ℚ ^ C.d i)
          (Uq.E (RatFunc ℚ) (genericParameter ℚ) R i) (C.serreExp i j - s)) = _
    rw [dividedPower_one]
  have h2 := congrArg (ofLusztigForm R B ζ) h
  rw [map_sum, map_zero] at h2
  simp only [map_mul, map_pow, map_neg, map_one] at h2
  exact h2

/-- The quantum Serre relation between `F_i` and `F_j`, `i ≠ j`, with divided powers:
`∑_s (-1)^s F_i^(s) F_j F_i^(1 - a_ij - s) = 0` in the restricted quantum group at any `ζ`, the
sum over `s = 0, …, 1 - a_ij`. -/
theorem sum_F_mul_F_mul_F {i j : I} (hij : i ≠ j) :
    ∑ s ∈ Finset.range (C.serreExp i j + 1), (-1 : RestrictedUq R B ζ) ^ s *
      (F R B ζ i s * F R B ζ j 1 * F R B ζ i (C.serreExp i j - s)) = 0 := by
  have hgen : qFactorial (genericParameter ℚ ^ C.d i) (C.serreExp i j) ≠ 0 :=
    qFactorial_ne_zero _ (pow_zpow_eq_one (genericParameter ℚ) ratFuncX_zpow_eq_one
      (C.d_pos i).ne') _
  have h : ∑ s ∈ Finset.range (C.serreExp i j + 1), (-1 : Uq.lusztigForm ℤ ℚ R) ^ s *
      ((⟨dividedPowerB (genericParameter ℚ ^ C.d i)
          (Uq.F (RatFunc ℚ) (genericParameter ℚ) R i) s,
            Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, s, rfl⟩))⟩ : Uq.lusztigForm ℤ ℚ R) *
        ⟨dividedPowerB (genericParameter ℚ ^ C.d j)
          (Uq.F (RatFunc ℚ) (genericParameter ℚ) R j) 1,
            Algebra.subset_adjoin (Or.inl (Or.inr ⟨j, 1, rfl⟩))⟩ *
        ⟨dividedPowerB (genericParameter ℚ ^ C.d i)
          (Uq.F (RatFunc ℚ) (genericParameter ℚ) R i) (C.serreExp i j - s),
            Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, C.serreExp i j - s, rfl⟩))⟩) = 0 := by
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum]
    have h1 := sum_dividedPower_mul_mul_dividedPower (genericParameter ℚ ^ C.d i)
      (C.serreExp i j) hgen (Uq.F (RatFunc ℚ) (genericParameter ℚ) R i)
      (Uq.F (RatFunc ℚ) (genericParameter ℚ) R j) (Uq.qSerre_F hij)
    refine Eq.trans (Finset.sum_congr rfl fun s _ => ?_) h1
    change (-1 : Uq (RatFunc ℚ) (genericParameter ℚ) R) ^ s *
      (dividedPowerB (genericParameter ℚ ^ C.d i)
          (Uq.F (RatFunc ℚ) (genericParameter ℚ) R i) s *
        dividedPowerB (genericParameter ℚ ^ C.d j)
          (Uq.F (RatFunc ℚ) (genericParameter ℚ) R j) 1 *
        dividedPowerB (genericParameter ℚ ^ C.d i)
          (Uq.F (RatFunc ℚ) (genericParameter ℚ) R i) (C.serreExp i j - s)) = _
    rw [dividedPower_one]
  have h2 := congrArg (ofLusztigForm R B ζ) h
  rw [map_sum, map_zero] at h2
  simp only [map_mul, map_pow, map_neg, map_one] at h2
  exact h2

end RestrictedUq

end QuantumGroup
