import Canon.Quantum.DensityMatrix
import Mathlib.Analysis.Matrix.PosDef

/-!
# Density matrices are mixtures of pure states

A matrix is a density matrix exactly when it is the mixture of the states of an orthonormal basis,
with weights that form a probability distribution.  Its energy is the mean of the expectation values
of the Hamiltonian in these states.

## Main results

* `Quantum.isDensityMatrix_iff_exists_orthonormalBasis`
* `Quantum.energy_eq_sum_inner`
-/

open scoped ComplexConjugate ComplexOrder InnerProductSpace

namespace Quantum

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {ρ : Matrix κ κ ℂ}

omit [Fintype κ] [DecidableEq κ] in
private theorem eq_sum_vecMulVec {ι : Type*} [Fintype ι] {p : ι → ℝ} {ψ : ι → EuclideanSpace ℂ κ}
    (hρ : ∀ a b, ρ a b = ∑ i, p i * (ψ i a * conj (ψ i b))) :
    ρ = ∑ i, (p i : ℂ) • Matrix.vecMulVec (ψ i).ofLp (star (ψ i).ofLp) := by
  ext a b
  simp [hρ, Matrix.sum_apply, Matrix.vecMulVec_apply]

/-- A density matrix is a mixture of the states of an orthonormal basis. -/
theorem isDensityMatrix_iff_exists_orthonormalBasis :
    IsDensityMatrix ρ ↔ ∃ (p : κ → ℝ) (ψ : OrthonormalBasis κ ℂ (EuclideanSpace ℂ κ)),
      (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧ ∀ a b, ρ a b = ∑ i, p i * (ψ i a * conj (ψ i b)) := by
  constructor
  · intro h
    have hH := h.posSemidef.isHermitian
    refine ⟨hH.eigenvalues, hH.eigenvectorBasis, h.posSemidef.eigenvalues_nonneg,
      Complex.ofReal_injective ?_, fun a b => ?_⟩
    · simpa [h.trace_eq_one] using hH.trace_eq_sum_eigenvalues.symm
    · conv_lhs => rw [hH.spectral_theorem]
      simp only [Unitary.conjStarAlgAut_apply, Matrix.mul_apply, Matrix.diagonal_apply,
        Matrix.star_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      exact Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).trans (mul_left_comm _ _ _)
  · rintro ⟨p, ψ, hp, hp1, hρ⟩
    have he := eq_sum_vecMulVec hρ
    refine ⟨he ▸ Matrix.posSemidef_sum _ fun i _ =>
      (Matrix.posSemidef_vecMulVec_self_star _).smul (Complex.zero_le_real.2 (hp i)), ?_⟩
    rw [he, Matrix.trace_sum, ← Complex.ofReal_one, ← hp1, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.trace_smul, Matrix.trace_vecMulVec, ← EuclideanSpace.inner_eq_star_dotProduct,
      inner_self_eq_norm_sq_to_K, ψ.norm_eq_one]
    simp

/-- The energy of a mixture is the mean of the expectation values of the Hamiltonian. -/
theorem energy_eq_sum_inner {ι : Type*} [Fintype ι] {p : ι → ℝ} {ψ : ι → EuclideanSpace ℂ κ}
    (hρ : ∀ a b, ρ a b = ∑ i, p i * (ψ i a * conj (ψ i b)))
    (H : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) :
    energy H ρ = ∑ i, p i * (⟪ψ i, H (ψ i)⟫_ℂ).re := by
  have hH := (Matrix.toEuclideanCLM (n := κ) (𝕜 := ℂ)).apply_symm_apply H
  rw [energy, eq_sum_vecMulVec hρ, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_rhs => rw [← hH]
  rw [Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec,
    EuclideanSpace.inner_eq_star_dotProduct, smul_eq_mul, Complex.re_ofReal_mul]
  rfl

end Quantum
