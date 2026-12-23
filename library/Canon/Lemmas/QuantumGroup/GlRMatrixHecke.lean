/-
The Hecke relation of the braiding of quantum gl_N.
-/
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.RMatrix

/-!
# The Hecke relation of `P R`

For every `N` the braiding `P R`, the R-matrix of `gl_N` followed by the flip of the two factors,
has the two eigenvalues `q` and `-q⁻¹`.

* `QuantumGroup.glRMatrix_hecke`: `(P R - q) (P R + q⁻¹) = 0`.
-/

open Matrix

namespace QuantumGroup

variable {k : Type*} [CommRing k] (q : kˣ) {N : ℕ}

/-- The braiding on a vector: the row of the exchanged pair of indices. -/
theorem glRMatrix_submatrix_swap_mulVec (f : Fin N × Fin N → k) (i j : Fin N) :
    ((glRMatrix q N).submatrix Prod.swap id *ᵥ f) (i, j) =
      glRDiag q j i * f (j, i) + glROff q j i * f (i, j) := by
  simpa [mulVec, dotProduct, smul_eq_mul] using sum_glRMatrix_mul q (j, i) f

/-- **The Hecke relation** `(P R - q) (P R + q⁻¹) = 0` of the braiding, for every `N`. -/
theorem glRMatrix_hecke :
    ((glRMatrix q N).submatrix Prod.swap id - (q : k) • 1) *
      ((glRMatrix q N).submatrix Prod.swap id + (↑q⁻¹ : k) • 1) = 0 := by
  refine Matrix.ext_of_mulVec_single fun s => funext ?_
  rintro ⟨i, j⟩
  generalize (Pi.single s 1 : Fin N × Fin N → k) = f
  simp only [← mulVec_mulVec, sub_mulVec, add_mulVec, smul_mulVec, one_mulVec, zero_mulVec,
    Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
    glRMatrix_submatrix_swap_mulVec]
  have h1 : (q : k) * ↑q⁻¹ = 1 := q.mul_inv
  rcases lt_trichotomy i j with h | h | h
  · simp [glRDiag, glROff, h, h.ne, h.ne', not_lt.2 h.le]
    grind
  · subst h
    simp [glRDiag, glROff]
  · simp [glRDiag, glROff, h, h.ne, h.ne', not_lt.2 h.le]
    grind

end QuantumGroup
