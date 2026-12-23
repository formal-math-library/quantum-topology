import Canon.Lemmas.TorusBundle.Rademacher
import Canon.Lemmas.TorusBundle.Series

/-!
# `Ψ` on hyperbolic matrices and on the series

Rademacher's `Ψ` is defined, integral and invariant under conjugation on the hyperbolic matrices
of `SL(2, ℤ)`, and it vanishes on the positive powers of the two symmetric matrices of the series.
-/

open Matrix
open Matrix.SpecialLinearGroup (rademacherPsi)
open scoped MatrixGroups

namespace TorusBundle

/-- **`Ψ` is well defined, integral and a class invariant on hyperbolic matrices.** -/
theorem rademacherPsi_spec {A : SL(2, ℤ)}
    (hA : 2 < |Matrix.trace (A : Matrix (Fin 2) (Fin 2) ℤ)|) :
    A 1 0 ≠ 0 ∧ A 0 0 + A 1 1 ≠ 0 ∧ (∃ m : ℤ, rademacherPsi A = m) ∧
      ∀ P : SL(2, ℤ), rademacherPsi (P * A * P⁻¹) = rademacherPsi A := by
  refine ⟨(offDiag_ne_zero hA).2, fun h => ?_, exists_int_eq_rademacherPsi A,
    fun P => rademacherPsi_conj P A⟩
  rw [trace_fin_two, h] at hA
  norm_num at hA

/-- `Ψ` vanishes on the positive powers of the two matrices of the series. -/
theorem rademacherPsi_series_pow (k : ℕ) :
    rademacherPsi (seriesA ^ (k + 1)) = 0 ∧ rademacherPsi (seriesB ^ (k + 1)) = 0 := by
  obtain ⟨hSA, hSB⟩ := S_mul_series_pow_mul_inv (k + 1)
  exact ⟨rademacherPsi_eq_zero_of_isConj_inv (isConj_iff.2 ⟨_, hSA⟩),
    rademacherPsi_eq_zero_of_isConj_inv (isConj_iff.2 ⟨_, hSB⟩)⟩

end TorusBundle
