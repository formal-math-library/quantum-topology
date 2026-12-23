/-
The quasi-R-matrix over a field in rank one.
-/
import Canon.Lemmas.QuantumGroup.QuasiRFamily.Basic
import Canon.Lemmas.QuantumGroup.RankOneQuasiFamily

/-!
# The quasi-R-matrix of quantum `sl₂`

For a Cartan datum on an index set with one element, with generators `E`, `F`, `K = K_α` and
`v = q ^ d`, the family `Θ_(n α) = c n • F ^ n ⊗ E ^ n` is a quasi-R-matrix as soon as
`c 0 = 1` and `c (m + 1) [m + 1] / (v - v⁻¹) = -v ^ (-m) c m` for all `m`
(`Uq.isQuasiRMatrix_rankOneFamily`); the coefficients
`c_n = (-1) ^ n v ^ (-n (n - 1) / 2) (v - v⁻¹) ⋯ (v ^ n - v ^ (-n)) / [n]! ^ 2` qualify when the
quantum factorials do not vanish (`Uq.isQuasiRMatrix_rankOneFamily_quasiRTermCoeff`).
-/

open scoped TensorProduct

namespace QuantumGroup

namespace Uq

variable {I : Type*} [Unique I] {k : Type*} [Field k] {q : kˣ} {C : CartanDatum I}

/-- In rank one the family `Θ_(n α) = c n • F ^ n ⊗ E ^ n` is a quasi-R-matrix when `c 0 = 1`
and `c (m + 1) [m + 1] / (v - v⁻¹) = -v ^ (-m) c m`, `v = q ^ d`. -/
theorem isQuasiRMatrix_rankOneFamily {c : ℕ → k} (hc0 : c 0 = 1)
    (hc : ∀ m, c (m + 1) * ((((q ^ C.d default : kˣ) : k) -
        (((q ^ C.d default)⁻¹ : kˣ) : k))⁻¹ * qInt (q ^ C.d default) ((m : ℤ) + 1)) =
      -((((q ^ C.d default)⁻¹ : kˣ) : k) ^ m * c m)) :
    IsQuasiRMatrix k q C (rankOneFamily q C c) :=
  ⟨rankOneFamily_zero hc0, rankOneFamily_mem_span c, rankOneFamily_comul_E_mul hc0 hc,
    rankOneFamily_comul_F_mul hc0 hc⟩

/-- **The quasi-R-matrix of quantum `sl₂`**: when the quantum factorials at `v = q ^ d` do not
vanish, the family `Θ_(n α) = c_n • F ^ n ⊗ E ^ n` with
`c_n = (-1) ^ n v ^ (-n (n - 1) / 2) (v - v⁻¹) ⋯ (v ^ n - v ^ (-n)) / [n]! ^ 2` is a
quasi-R-matrix. -/
theorem isQuasiRMatrix_rankOneFamily_quasiRTermCoeff
    (hv : ((q ^ C.d default : kˣ) : k) - (((q ^ C.d default)⁻¹ : kˣ) : k) ≠ 0)
    (hfac : ∀ n, qFactorial (q ^ C.d default) n ≠ 0) :
    IsQuasiRMatrix k q C (rankOneFamily q C fun n =>
      quasiRTermCoeff (q ^ C.d default) n * ((qFactorial (q ^ C.d default) n)⁻¹) ^ 2) :=
  isQuasiRMatrix_rankOneFamily (by simp) (quasiRTermCoeff_mul_inv_sq_succ hv hfac)

end Uq

end QuantumGroup
