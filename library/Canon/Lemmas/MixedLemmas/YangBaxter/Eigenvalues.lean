/-
The eigenvalues of the braiding of the vector representation of the symplectic quantum group.
-/
import Canon.Lemmas.YangBaxter.VectorRep
import Mathlib.LinearAlgebra.Eigenspace.Matrix

/-!
# The eigenvalues of the braiding of the symplectic vector representation

The closed formula for the braiding of the tensor square of the vector representation of
`sp_{2N}` has the eigenvalues `q`, `-q⁻¹` and `-q ^ (-2 N - 1)`; for `N = 1` the second one does not
occur.

## Main results

* `MixedLemmas.VectorRep.mem_spectrum_vectorBraiding_iff`: the eigenvalues of the closed formula.
* `MixedLemmas.VectorRep.spectrum_eq_of_mul_kronecker_eq`: they are those of every matrix that a
  change of basis carries to it.
-/

open Matrix YangBaxter

open scoped Kronecker

namespace MixedLemmas.VectorRep

variable {F : Type*} [Field F]

section Spectrum

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι F} {x : F}

/-- The spectrum of a matrix over a field consists of its eigenvalues. -/
theorem mem_spectrum_iff_exists_mulVec : x ∈ spectrum F A ↔ ∃ v, v ≠ 0 ∧ A *ᵥ v = x • v := by
  rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum]
  refine ⟨fun h => ?_, fun ⟨v, hv, h⟩ => ?_⟩
  · obtain ⟨v, hv⟩ := h.exists_hasEigenvector
    exact ⟨v, hv.2, hv.apply_eq_smul⟩
  · exact Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2 h, hv⟩

/-- The action on an eigenvector of the matrix shifted by a scalar. -/
theorem sub_smul_mulVec {v : ι → F} (h : A *ᵥ v = x • v) (c : F) :
    (A - c • 1) *ᵥ v = (x - c) • v := by
  rw [sub_mulVec, h, smul_mulVec, one_mulVec, sub_smul]

end Spectrum

/-- The quadratic relation of the braiding for `sp_2`. -/
theorem vectorBraiding_two_quadratic {q : F} (hq : q ≠ 0) :
    (vectorBraiding (-1) 2 q - q • 1) * (vectorBraiding (-1) 2 q - (-(q ^ 3)⁻¹) • 1) = 0 := by
  have h : ∀ a b c d : Fin 2, vectorBraiding (-1) 2 q (c, d) (a, b) =
      ![![![![q, 0], ![0, 0]], ![![0, q - q⁻¹ ^ 3], ![q⁻¹, 0]]],
        ![![![0, q⁻¹], ![0, 0]], ![![0, 0], ![0, q]]]] a b c d := by
    intro a b c d
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      simp [vectorBraiding, vectorWeight, vectorRho, Fin.rev]
    field_simp
    ring
  ext ⟨c, d⟩ ⟨a, b⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.one_apply, h, smul_eq_mul, Matrix.zero_apply]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp <;> field_simp <;> ring

/-- The braiding multiplies the square of a basis vector that is not opposite to itself by `q`. -/
theorem vectorBraiding_mulVec_self (ε : ℤˣ) {n : ℕ} (q : F) {a : Fin n} (h : a ≠ a.rev) :
    vectorBraiding ε n q *ᵥ Pi.single (a, a) 1 = q • Pi.single (a, a) 1 := by
  ext p
  rw [mulVec_single_one, col_apply, Pi.smul_apply, Pi.single_apply]
  simp [vectorBraiding, h, Prod.ext_iff]

/-- The braiding of two different basis vectors that are not opposite to each other. -/
theorem vectorBraiding_mulVec_of_lt (ε : ℤˣ) {n : ℕ} (q : F) {a b : Fin n} (h : a < b)
    (h' : b ≠ a.rev) :
    vectorBraiding ε n q *ᵥ Pi.single (a, b) 1 =
        Pi.single (b, a) 1 + (q - q⁻¹) • Pi.single (a, b) 1 ∧
      vectorBraiding ε n q *ᵥ Pi.single (b, a) 1 = Pi.single (a, b) 1 := by
  have h'' : a ≠ b.rev := fun h'' => h' (by rw [h'', Fin.rev_rev])
  constructor
  · ext p
    rw [mulVec_single_one, col_apply, Pi.add_apply, Pi.smul_apply, Pi.single_apply,
      Pi.single_apply]
    simp [vectorBraiding, h, h.ne, h', Prod.ext_iff]
  · ext p
    rw [mulVec_single_one, col_apply, Pi.single_apply]
    simp [vectorBraiding, h.ne', h.not_gt, h'', Prod.ext_iff]

variable {N : ℕ} (hN : 1 ≤ N) {q : F} (hq : q ≠ 0) (hq2 : q ^ 2 - 1 ≠ 0)
include hN hq hq2

/-- **The eigenvalues of the braiding** of the vector representation of `sp_{2N}`. -/
theorem mem_spectrum_vectorBraiding_iff {x : F} :
    x ∈ spectrum F (vectorBraiding (-1) (2 * N) q) ↔
      x = q ∨ (N ≠ 1 ∧ x = -q⁻¹) ∨ x = -(q ^ (2 * N + 1))⁻¹ := by
  have htw : vectorTwist (-1) (2 * N) q = -q ^ (2 * N + 1) := by
    rw [vectorTwist, ← zpow_natCast]
    push_cast
    simp
  rw [mem_spectrum_iff_exists_mulVec]
  refine ⟨fun ⟨v, hv, h⟩ => ?_, fun h => ?_⟩
  · have h1 := sub_smul_mulVec h
    rcases eq_or_ne N 1 with rfl | hN1
    · have h2 := congrArg (· *ᵥ v) (vectorBraiding_two_quadratic hq)
      simp only [← mulVec_mulVec, zero_mulVec] at h2
      rw [h1, mulVec_smul, h1, smul_smul, smul_eq_zero, or_iff_left hv, mul_eq_zero, sub_eq_zero,
        sub_eq_zero] at h2
      exact h2.symm.imp id Or.inr
    · have h2 := congrArg (· *ᵥ v) (vectorBraiding_cubic (-1) (2 * N) q hq hq2 (Or.inr ⟨N, rfl⟩))
      rw [← sub_neg_eq_add, ← neg_smul] at h2
      simp only [← mulVec_mulVec, zero_mulVec] at h2
      rw [h1, mulVec_smul, h1, smul_smul, mulVec_smul, h1, smul_smul, smul_eq_zero, or_iff_left hv,
        mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero, sub_eq_zero, htw, inv_neg] at h2
      tauto
  · have hlt : 1 < 2 * N := by omega
    rcases h with rfl | ⟨hN1, rfl⟩ | rfl
    · exact ⟨Pi.single (⟨0, by omega⟩, ⟨0, by omega⟩) 1, by simp, vectorBraiding_mulVec_self _ _
        fun h => by have := congrArg Fin.val h; simp at this; omega⟩
    · obtain ⟨h1, h2⟩ := vectorBraiding_mulVec_of_lt (-1) q (a := (⟨0, by omega⟩ : Fin (2 * N)))
        (b := ⟨1, hlt⟩) (by simp) fun h => by have := congrArg Fin.val h; simp at this; omega
      refine ⟨Pi.single (⟨1, hlt⟩, ⟨0, by omega⟩) 1 - q⁻¹ • Pi.single (⟨0, by omega⟩, ⟨1, hlt⟩) 1,
        fun h => ?_, ?_⟩
      · have := congrFun h (⟨1, hlt⟩, ⟨0, by omega⟩)
        simp at this
      · rw [mulVec_sub, mulVec_smul, h1, h2]
        match_scalars
        · field_simp
          ring
        · ring
    · have h1 := vectorBraiding_mul_vectorCupCap (-1) (2 * N) q hq hq2 (Or.inr ⟨N, rfl⟩)
      refine ⟨(vectorCupCap (-1) (2 * N) q).col (⟨0, by omega⟩, Fin.rev ⟨0, by omega⟩),
        fun h => ?_, ?_⟩
      · have h2 := congrFun h (Fin.rev ⟨0, by omega⟩, ⟨0, by omega⟩)
        simp [vectorCupCap, vectorWeight, hlt.le] at h2
      · rw [htw, inv_neg] at h1
        ext p
        exact congrFun (congrFun h1 p) (⟨0, by omega⟩, Fin.rev ⟨0, by omega⟩)

omit hN hq hq2 in
/-- Two matrices on a tensor square that a change of basis carries to each other have the same
eigenvalues. -/
theorem spectrum_eq_of_mul_kronecker_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {g : Matrix ι ι F} (hg : IsUnit g) {A B : Matrix (ι × ι) (ι × ι) F}
    (h : A * g ⊗ₖ g = g ⊗ₖ g * B) : spectrum F A = spectrum F B := by
  obtain ⟨u, rfl⟩ := hg
  let G : (Matrix (ι × ι) (ι × ι) F)ˣ :=
    ⟨(u : Matrix ι ι F) ⊗ₖ (u : Matrix ι ι F),
      ((u⁻¹ : (Matrix ι ι F)ˣ) : Matrix ι ι F) ⊗ₖ ((u⁻¹ : (Matrix ι ι F)ˣ) : Matrix ι ι F),
      by rw [← mul_kronecker_mul, u.mul_inv, one_kronecker_one],
      by rw [← mul_kronecker_mul, u.inv_mul, one_kronecker_one]⟩
  rw [← spectrum.units_conjugate (a := B) (u := G)]
  congr 1
  exact (Units.eq_mul_inv_iff_mul_eq G).2 h

end MixedLemmas.VectorRep
