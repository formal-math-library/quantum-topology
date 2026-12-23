/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.Markov.ProjectionHomology
import Canon.Lemmas.OblomkovRozansky.Markov.RowColumns
import Canon.Lemmas.OblomkovRozansky.Markov.RowInstance

/-!
# Forgetting the first row

A factorisation of rank `n + 1` pulled back to the row space has, on the cover by the charts of rank
`n + 2`, the homology of rank `n + 1` in the degree `0` at the first entry of the torus, the same
shifted by the class of the fibres in the degree `-(n + 2)`, and none strictly between.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `OblomkovRozansky.Markov.nonempty_projection_constant`,
  `OblomkovRozansky.Markov.nonempty_projection_class`,
  `OblomkovRozansky.Markov.subsingleton_projection`.
-/

noncomputable section

open MatrixFactorization MatrixFactorization.BorelSpace LocalizedCech
  LocalizedCech.WeightedModule MvPolynomial

namespace OblomkovRozansky.Markov

variable {n : ℕ} (P : MixedFactorization (restrictedSpace (n + 1)) fun _ => 0)

/-- **Degree `0`.** -/
theorem nonempty_projection_constant (c : ScaledTorus (n + 1) 1 × ℤˣ →* ℂˣ) :
    Nonempty (((rowPullback P).cechModule (rowCover n)).Homology Finset.univ (weightMap n c) ≃ₗ[ℂ]
      (baseModule P).Homology Finset.univ c) :=
  nonempty_homology_constant c <| (isRowClass_constant P).hasExactColumns_constant
    (isRowModel_rowLevels P) (isClassData_constant P) constantNumerator_singleton
    (baseModule_differential_sq P) (jointModule_differential_sq P) fun t => by
    rw [MonoidHom.mul_apply, MonoidHom.mul_apply, weightMap_entryTorus, MonoidHom.one_apply,
      MonoidHom.inv_apply, MonoidHom.pow_apply, (isRowModel_rowLevels P).differential_entry]
    simp

/-- **Degree `-(n + 2)`.** -/
theorem nonempty_projection_class (c : ScaledTorus (n + 1) 1 × ℤˣ →* ℂˣ) :
    Nonempty (((rowPullback P).cechModule (rowCover n)).Homology Finset.univ
        (weightMap n c * classShift n) ≃ₗ[ℂ]
      (baseModule P).Homology Finset.univ c) :=
  nonempty_homology_class c <| (isRowClass_fibreClass P).hasExactColumns_classFn
    (isRowModel_rowLevels P) (isClassData_classFn P) (fun _ hK => fibreNumerator_of_card hK)
    (baseModule_differential_sq P) (jointModule_differential_sq P) fun t => by
    rw [← classShift_entryTorus (n := n) t, classShift]
    simp only [MonoidHom.mul_apply, weightMap_entryTorus, MonoidHom.inv_apply,
      MonoidHom.pow_apply, (isRowModel_rowLevels P).differential_entry]
    simp

/-- **Strictly between there is none.** -/
theorem subsingleton_projection (c : ScaledTorus (n + 2) 1 × ℤˣ →* ℂˣ) {j : ℕ} (hj : 1 ≤ j)
    (hj' : j ≤ n + 1) (hc : ∀ t : ℂˣ, c (entryTorus n t, 1) = t ^ j) :
    Subsingleton (((rowPullback P).cechModule (rowCover n)).Homology Finset.univ c) :=
  subsingleton_homology_of_exactColumns c fun A hA i q z hz _ h0 =>
    (isRowModel_rowLevels P).exists_leadingOn_eq_of_middle hA.1 hz (m := -(j : ℤ))
      (by omega) (by omega)
      (fun t => by
        rw [MonoidHom.mul_apply, MonoidHom.mul_apply, MonoidHom.inv_apply,
          MonoidHom.zpow_apply, (isRowModel_rowLevels P).differential_entry, hc]
        simp) h0

end OblomkovRozansky.Markov
