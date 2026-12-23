import Canon.Bridge.Proofs.QuantumGroup.LevelAlcove
import Canon.CGP.Scalars
import Canon.Lemmas.SharedLemmasB.Proofs.CartanDatum
import Canon.Lemmas.QuantumGroup.LevelParameter
import Canon.Lemmas.RootSystem.FormDenominator
import Canon.Lemmas.RootSystem.QuantumRatio
import Canon.Other.Proofs.QuantumGroup.TiltingCategory.Level

/-!
# The root of the parameter of a quantum group at a level

At the level `k` the parameter of a quantum group is `q = exp (π i / ℓ)` with `ℓ = m (k + h^∨)`.
`Canon.CartanDatum.levelRoot` is the root of `q` of order `L`, the denominator of the form on
weights, and the official parameter of the R-matrix is the root of `q` of order `D`, the determinant
of the Cartan matrix.  Here `L` divides `D`, the first root is the power `D / L` of the second, and
the two are equal exactly when `L = D`, which fails in type `B₂`.  In terms of the official powers
`q ^ x = exp (π i x / ℓ)` the first root is `q ^ (1 / L)`.

## Main results

* `weightDenominator_eq`: the denominator `L` is the official one.
* `levelRoot_eq_qPow`: the root of order `L` is the official power `q ^ (1 / L)`.
* `levelRoot_eq_zpow`: the one root as a power of the other.
* `levelRoot_eq_iff`, `levelRoot_typeB2_ne`: when the two are equal, and an example where not.
-/

namespace Published3.Links.LevelRoot

open QuantumGroup CartanDatum

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I}

/-- **The denominator of the form on weights** of a simple datum is the official one. -/
theorem weightDenominator_eq (hC : C.toOther.IsSimple) :
    C.toOther.weightDenominator = C.formDenominator := by
  simp only [Canon.CartanDatum.weightDenominator, formDenominator,
    SharedLemmasB.weightForm_toOther C hC]

/-- **The root as a power of the parameter.**  For a simple datum the root of order `L` of the
parameter `q = exp (π i / ℓ)` is the official power `q ^ (1 / L)`, for every `ℓ`. -/
theorem levelRoot_eq_qPow (hC : C.toOther.IsSimple) (ℓ : ℕ) :
    (C.toOther.levelRoot ℓ : ℂ) = CGP.qPow ℓ (1 / C.formDenominator) := by
  rw [Canon.CartanDatum.levelRoot, Units.val_mk0, weightDenominator_eq hC, CGP.qPow]
  congr 1
  rw [mul_one_div, div_div, mul_comm (ℓ : ℂ)]

/-- The determinant `D` of the Cartan matrix of a simple datum is a multiple of the denominator `L`
of the form, and both are positive. -/
theorem exists_index_eq_mul (hC : C.IsSimple) :
    ∃ e : ℤ, C.index = C.formDenominator * e ∧ 0 < e ∧ 0 < (C.formDenominator : ℤ) := by
  obtain ⟨e, he⟩ :=
    C.formDenominator_dvd_index_of_weightForm_eq (C.weightForm_eq_div hC.2.2)
  have hi := C.index_pos hC.1
  have hL : (0 : ℤ) < C.formDenominator :=
    lt_of_le_of_ne (Int.natCast_nonneg _) fun h => by simp [he, ← h] at hi
  exact ⟨e, he, pos_of_mul_pos_right (he ▸ hi) hL.le, hL⟩

/-- **The root of the parameter.**  For a simple datum whose short roots have square length two,
the root of order `L` at the level `k` is the power `D / L` of the official root of order `D`. -/
theorem levelRoot_eq_zpow (hC : C.IsSimple) (k : ℕ) :
    C.toOther.levelRoot (C.toOther.lacingNumber * (k + C.toOther.dualCoxeterNumber)) =
      C.levelRMatrixRoot k ^ (C.index / C.formDenominator) := by
  obtain ⟨e, he, he0, hL⟩ := exists_index_eq_mul hC
  have hL' : (C.formDenominator : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  have he' : (e : ℂ) ≠ 0 := by exact_mod_cast he0.ne'
  refine Units.ext ?_
  rw [Units.val_zpow_eq_zpow_val, levelRMatrixRoot_val, ← Complex.exp_int_mul,
    Canon.CartanDatum.levelRoot, Units.val_mk0, weightDenominator_eq (C.isSimple_toOther hC),
    lacingNumber_toOther C hC, dualCoxeterNumber_toOther hC, he, Int.mul_ediv_cancel_left _ hL.ne']
  congr 1
  push_cast
  field_simp

/-- **Equality of the two roots.**  They are equal exactly when the denominator of the form is the
determinant of the Cartan matrix. -/
theorem levelRoot_eq_iff (hC : C.IsSimple) (k : ℕ) :
    C.toOther.levelRoot (C.toOther.lacingNumber * (k + C.toOther.dualCoxeterNumber)) =
        C.levelRMatrixRoot k ↔ (C.formDenominator : ℤ) = C.index := by
  rw [levelRoot_eq_zpow hC]
  obtain ⟨e, he, he0, hL⟩ := exists_index_eq_mul hC
  rw [he, Int.mul_ediv_cancel_left _ hL.ne', eq_comm (b := (C.formDenominator : ℤ) * e),
    mul_eq_left₀ hL.ne']
  refine ⟨fun h => ?_, fun h => by rw [h, zpow_one]⟩
  have h1 : C.levelRMatrixRoot k ^ (e - 1) = 1 := by rw [zpow_sub_one, h, mul_inv_cancel]
  have h2 := Int.eq_zero_of_abs_lt_dvd (orderOf_dvd_iff_zpow_eq_one.2 h1) (by
    have h3 := hC.one_le_levelOrder k
    have h4 : 1 ≤ C.lacingNumber * (k + C.dualCoxeterNumber) := by exact_mod_cast h3
    rw [hC.orderOf_levelRMatrixRoot, abs_of_nonneg (by omega)]
    push_cast
    rw [Int.toNat_of_nonneg (C.index_pos hC.1).le, he]
    have h5 : (1 : ℤ) ≤ C.lacingNumber * (k + C.dualCoxeterNumber) := by exact_mod_cast h4
    nlinarith [mul_pos hL he0])
  omega

/-- **An example where the two roots differ.**  In type `B₂` the form is integral on weights while
the determinant of the Cartan matrix is `2`, so the two roots differ at every level. -/
theorem levelRoot_typeB2_ne (k : ℕ) :
    typeB2.toOther.levelRoot
        (typeB2.toOther.lacingNumber * (k + typeB2.toOther.dualCoxeterNumber)) ≠
      typeB2.levelRMatrixRoot k := by
  have h : typeB2.formDenominator ≤ 1 := Nat.sInf_le ⟨one_pos, fun x y => by
    refine ⟨x 0 * (y 0 + y 1) + x 1 * (y 0 + 2 * y 1), ?_⟩
    have hc : typeB2.cartan = !![2, -2; -1, 2] := by decide
    have hd : typeB2.d = ![1, 2] := rfl
    rw [typeB2.weightForm_eq_div ⟨0, rfl⟩, typeB2_index, scaledWeightForm_eq_sum]
    simp [hc, hd, Matrix.adjugate_fin_two, Fin.sum_univ_two]
    ring⟩
  rw [Ne, levelRoot_eq_iff isSimple_typeB2, typeB2_index]
  omega

end Published3.Links.LevelRoot
