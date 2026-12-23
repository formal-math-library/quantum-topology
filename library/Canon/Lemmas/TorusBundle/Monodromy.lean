import Canon.Lemmas.TorusBundle.LevelTwist
import Canon.Lemmas.TorusBundle.Necklace

/-!
# The shears of a necklace

The product of the shears of a period, the exponents alternating in sign, is the monodromy of the
necklace with these framings conjugated by `S`.

## Main results

* `Canon.TorusNecklace.monodromy_eq_conj_necklaceWord`.
-/

noncomputable section

open scoped MatrixGroups

namespace Canon.TorusNecklace

/-- The product of the shears is a conjugate of the monodromy of the necklace. -/
theorem monodromy_eq_conj_necklaceWord (m : ℕ) {e b : ℤ → ℤ}
    (he : ∀ k, e k = if Even k then -b k else b k) :
    monodromy m e = ModularGroup.S * necklaceWord (fun i : Fin (2 * m) => b ((i : ℕ) : ℤ)) *
      ModularGroup.S⁻¹ := by
  induction m with
  | zero => simp [monodromy, partialWord, necklaceWord]
  | succ m ih =>
    have h0 : shearMatrix ((2 * m : ℕ) : ℤ) (e ((2 * m : ℕ) : ℤ)) =
        ModularGroup.S * ModularGroup.T ^ b ((2 * m : ℕ) : ℤ) * ModularGroup.S⁻¹ := by
      have hev : Even ((2 * m : ℕ) : ℤ) := ⟨m, by push_cast; ring⟩
      rw [he, if_pos hev]
      simp only [shearMatrix, hev]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [ModularGroup.coe_S, ModularGroup.coe_T_zpow, Matrix.SpecialLinearGroup.coe_mul,
          Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, Matrix.mul_apply,
          Fin.sum_univ_two]
    have h1 : shearMatrix ((2 * m + 1 : ℕ) : ℤ) (e ((2 * m + 1 : ℕ) : ℤ)) =
        ModularGroup.S * (ModularGroup.S * ModularGroup.T ^ b ((2 * m + 1 : ℕ) : ℤ) *
          ModularGroup.S⁻¹) * ModularGroup.S⁻¹ := by
      have hodd : ¬ Even ((2 * m + 1 : ℕ) : ℤ) := by push_cast; simp
      rw [he, if_neg hodd]
      simp only [shearMatrix, hodd]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [ModularGroup.coe_S, ModularGroup.coe_T_zpow, Matrix.SpecialLinearGroup.coe_mul,
          Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, Matrix.mul_apply,
          Fin.sum_univ_two]
    unfold monodromy at ih ⊢
    show partialWord e (2 * m + 1 + 1) = _
    rw [partialWord_succ, partialWord_succ, ih, h0, h1]
    simp only [necklaceWord, List.ofFn_succ', List.concat_eq_append, List.prod_append,
      List.prod_cons, List.prod_nil, Fin.val_castSucc, Fin.val_last, mul_one]
    group

end Canon.TorusNecklace

end
