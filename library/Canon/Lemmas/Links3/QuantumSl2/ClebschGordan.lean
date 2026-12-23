import Canon.Lemmas.QuantumGroup.QNumber
import Canon.Published3.QuantumSl2.ClebschGordan

/-!
# The highest weight vectors of `V_n ⊗ V_1`

The vectors `Published3.clebschGordanVector` for the tensor product with the two-dimensional module.
-/

namespace Published3

open QuantumGroup

variable {k : Type*} [Field k] (q : kˣ) {n : ℕ}

/-- The highest weight vector `v₀ ⊗ w₀` of weight `n + 1` in `V_n ⊗ V_1`. -/
theorem clebschGordanVector_one_zero : clebschGordanVector q n 1 0 = Pi.single (0, 0) 1 := by
  ext ⟨i, j⟩
  by_cases h : (i, j) = (0, 0)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    simp [clebschGordanVector]
  · rw [Pi.single_eq_of_ne h, clebschGordanVector, if_neg]
    rw [Prod.mk.injEq, Fin.ext_iff, Fin.ext_iff] at h
    simpa [not_and] using h

/-- The highest weight vector `[n] v₀ ⊗ w₁ - q⁻¹ v₁ ⊗ w₀` of weight `n - 1` in `V_n ⊗ V_1`. -/
theorem clebschGordanVector_one_one (hn : n ≠ 0) : clebschGordanVector q n 1 1 =
    Pi.single (0, 1) (qInt q n) - Pi.single (1, 0) ((q⁻¹ : kˣ) : k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  ext ⟨i, j⟩
  rw [Pi.sub_apply, Pi.single_apply, Pi.single_apply]
  have h1 : i = 1 ↔ (i : ℕ) = 1 := by rw [Fin.ext_iff, Fin.val_one]
  fin_cases j
  · by_cases hi : (i : ℕ) = 1 <;> simp [clebschGordanVector, h1, hi]
  · by_cases hi : i = 0 <;> simp [clebschGordanVector, hi]

end Published3
