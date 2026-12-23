import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Schur's test for symmetric matrices with nonnegative entries

A symmetric matrix `A` with entries `≥ 0` that has a strictly positive vector `v` with
`A v ≤ lam • v` entrywise is bounded by `lam` on `ℓ²`.  This is the easy half of the
Perron–Frobenius theorem; it is the tool for computing norms of graphs from an explicit positive
eigenvector of the adjacency matrix.

The statement is written with finite sets inside an arbitrary index type, so that it also
serves locally finite infinite graphs and finitely supported vectors.  A second lemma finds the
eigenvalue of a real eigenvector of a Hermitian matrix in Mathlib's enumeration.
-/

open Finset Matrix

namespace PerronSchur

section Finsets

variable {V : Type*}

/-- **Schur's test**, finite-set form.  Let `A` be a symmetric kernel with entries `≥ 0` on an
arbitrary index type, `v` a strictly positive function and `lam` a real number such that every
finite partial row sum `∑ j ∈ u, A i j * v j` is at most `lam * v i`.  Then for all finite sets
`s`, `t` and every `x`, the sum over `i ∈ t` of `(∑ j ∈ s, A i j * x j) ^ 2` is at most
`lam ^ 2 * ∑ j ∈ s, x j ^ 2`. -/
theorem sum_sq_sum_mul_le (A : V → V → ℝ) (hA : ∀ i j, 0 ≤ A i j) (hs : ∀ i j, A i j = A j i)
    (v : V → ℝ) (hv : ∀ i, 0 < v i) (lam : ℝ)
    (hrow : ∀ (i : V) (u : Finset V), ∑ j ∈ u, A i j * v j ≤ lam * v i)
    (s t : Finset V) (x : V → ℝ) :
    ∑ i ∈ t, (∑ j ∈ s, A i j * x j) ^ 2 ≤ lam ^ 2 * ∑ j ∈ s, x j ^ 2 := by
  rcases t.eq_empty_or_nonempty with rfl | ⟨i₀, -⟩
  · simpa using mul_nonneg (sq_nonneg lam) (Finset.sum_nonneg fun j _ => sq_nonneg (x j))
  have hlam : 0 ≤ lam := by
    have h0 := hrow i₀ ∅
    simp only [Finset.sum_empty] at h0
    exact nonneg_of_mul_nonneg_left h0 (hv i₀)
  have hw : ∀ i, 0 ≤ ∑ j ∈ s, A i j * (x j ^ 2 / v j) := fun i =>
    Finset.sum_nonneg fun j _ => mul_nonneg (hA i j) (div_nonneg (sq_nonneg _) (hv j).le)
  have key : ∀ i, (∑ j ∈ s, A i j * x j) ^ 2 ≤ (lam * v i) * ∑ j ∈ s, A i j * (x j ^ 2 / v j) := by
    intro i
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (hrow i s) (hw i))
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _
      (fun j _ => mul_nonneg (hA i j) (hv j).le)
      (fun j _ => mul_nonneg (hA i j) (div_nonneg (sq_nonneg _) (hv j).le)) (fun j _ => ?_)
    have : v j ≠ 0 := (hv j).ne'
    apply le_of_eq
    field_simp
  calc ∑ i ∈ t, (∑ j ∈ s, A i j * x j) ^ 2
      ≤ ∑ i ∈ t, (lam * v i) * ∑ j ∈ s, A i j * (x j ^ 2 / v j) :=
        Finset.sum_le_sum fun i _ => key i
    _ = ∑ j ∈ s, lam * (x j ^ 2 / v j) * ∑ i ∈ t, A j i * v i := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
        rw [hs i j]
        ring
    _ ≤ ∑ j ∈ s, lam * (x j ^ 2 / v j) * (lam * v j) :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hrow j t)
          (mul_nonneg hlam (div_nonneg (sq_nonneg _) (hv j).le))
    _ = lam ^ 2 * ∑ j ∈ s, x j ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have : v j ≠ 0 := (hv j).ne'
        field_simp

end Finsets

section Fintype

variable {V : Type*} [Fintype V]

variable [DecidableEq V]

/-- The eigenvalue of any nonzero real eigenvector of a Hermitian matrix occurs in Mathlib's
enumeration `Matrix.IsHermitian.eigenvalues`. -/
theorem exists_eigenvalues_eq (A : Matrix V V ℝ) (hH : A.IsHermitian) (v : V → ℝ)
    (hv : v ≠ 0) (lam : ℝ) (h : A *ᵥ v = lam • v) : ∃ i, hH.eigenvalues i = lam := by
  have hmem : lam ∈ spectrum ℝ A := by
    rw [← Matrix.spectrum_toLin' (R := ℝ)]
    apply Module.End.HasEigenvalue.mem_spectrum
    apply Module.End.hasEigenvalue_of_hasEigenvector (x := v)
    exact ⟨Module.End.mem_eigenspace_iff.mpr (by simpa using h), hv⟩
  rw [hH.spectrum_real_eq_range_eigenvalues] at hmem
  exact hmem

end Fintype

end PerronSchur
