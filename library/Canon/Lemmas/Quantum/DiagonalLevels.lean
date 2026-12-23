import Canon.Lemmas.Quantum.GroundSpace
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Eigenspace.Matrix

/-!
# Energy levels of a diagonal Hamiltonian

For real numbers `d i`, the diagonal Hamiltonian on the Euclidean space `ℂ^n` multiplies the
`i`-th coordinate by `d i`.  Its eigenspace for a real number `μ` consists of the vectors
supported on the indices `i` with `d i = μ`, and a span of such eigenspaces, over the `μ` with a
property `P`, consists of the vectors supported on the indices with `P (d i)`.
-/

namespace Quantum

open Module.End

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The diagonal Hamiltonian on `ℂ^n` with the real energies `d i`. -/
noncomputable abbrev diagonalHamiltonian (d : n → ℝ) :
    EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal fun i => (d i : ℂ))

/-- The diagonal Hamiltonian multiplies the `i`-th coordinate by `d i`. -/
theorem diagonalHamiltonian_apply (d : n → ℝ) (ψ : EuclideanSpace ℂ n) (i : n) :
    (diagonalHamiltonian d ψ).ofLp i = (d i : ℂ) * ψ.ofLp i := by
  simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_diagonal]

/-- The eigenspace of a diagonal Hamiltonian for a real number `μ` consists of the vectors
whose coordinates vanish at the indices `i` with `d i ≠ μ`. -/
theorem mem_eigenspace_diagonalHamiltonian_iff (d : n → ℝ) (μ : ℝ) (ψ : EuclideanSpace ℂ n) :
    ψ ∈ eigenspace (diagonalHamiltonian d : EuclideanSpace ℂ n →ₗ[ℂ] EuclideanSpace ℂ n) (μ : ℂ) ↔
      ∀ i, d i ≠ μ → ψ.ofLp i = 0 := by
  rw [mem_eigenspace_iff]
  constructor
  · intro h i hi
    have h1 := congrArg (fun v : EuclideanSpace ℂ n => v.ofLp i) h
    simp only [ContinuousLinearMap.coe_coe, diagonalHamiltonian_apply, PiLp.smul_apply,
      smul_eq_mul] at h1
    have h2 : ((d i : ℂ) - (μ : ℂ)) * ψ.ofLp i = 0 := by rw [sub_mul, h1, sub_self]
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact absurd (Complex.ofReal_injective (sub_eq_zero.mp h3)) hi
    · exact h3
  · intro h
    ext i
    simp only [ContinuousLinearMap.coe_coe, diagonalHamiltonian_apply, PiLp.smul_apply,
      smul_eq_mul]
    by_cases hi : d i = μ
    · rw [hi]
    · rw [h i hi, mul_zero, mul_zero]

/-- The real eigenvalues of a diagonal Hamiltonian are its diagonal entries. -/
theorem hasEigenvalue_diagonalHamiltonian_iff (d : n → ℝ) (μ : ℝ) :
    HasEigenvalue (diagonalHamiltonian d : EuclideanSpace ℂ n →ₗ[ℂ] EuclideanSpace ℂ n) (μ : ℂ) ↔
      μ ∈ Set.range d := by
  rw [Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, Matrix.toEuclideanLin_eq_toLin_orthonormal,
    hasEigenvalue_toLin_diagonal_iff]
  simp only [Complex.ofReal_inj, Set.mem_range]

/-- The ground energy of a diagonal Hamiltonian is the least of its diagonal entries. -/
theorem groundEnergy_diagonalHamiltonian (d : n → ℝ) (m : ℝ) (hm : IsLeast (Set.range d) m) :
    groundEnergy (diagonalHamiltonian d) = m := by
  have key : {μ : ℝ | HasEigenvalue
      (diagonalHamiltonian d : EuclideanSpace ℂ n →ₗ[ℂ] EuclideanSpace ℂ n) (μ : ℂ)} =
      Set.range d := by
    ext μ
    exact hasEigenvalue_diagonalHamiltonian_iff d μ
  rw [groundEnergy, key]
  exact hm.csInf_eq

/-- A diagonal Hamiltonian with real energies is Hermitian. -/
theorem isSelfAdjoint_diagonalHamiltonian (d : n → ℝ) : IsSelfAdjoint (diagonalHamiltonian d) := by
  rw [IsSelfAdjoint, diagonalHamiltonian, ← map_star, Matrix.star_eq_conjTranspose,
    Matrix.diagonal_conjTranspose]
  congr 2
  funext i
  exact Complex.conj_ofReal (d i)

/-- The ground states of a diagonal Hamiltonian are the vectors whose coordinates vanish at the
indices `i` where `d i` is not the least diagonal entry. -/
theorem mem_groundSpace_diagonalHamiltonian_iff (d : n → ℝ) (m : ℝ)
    (hm : IsLeast (Set.range d) m) (ψ : EuclideanSpace ℂ n) :
    ψ ∈ groundSpace (diagonalHamiltonian d) ↔ ∀ i, d i ≠ m → ψ.ofLp i = 0 := by
  rw [groundSpace_eq_eigenspace (isSelfAdjoint_diagonalHamiltonian d),
    groundEnergy_diagonalHamiltonian d m hm]
  exact mem_eigenspace_diagonalHamiltonian_iff d m ψ

/-- The span of the eigenspaces of a diagonal Hamiltonian for the real numbers with a property
`P` consists of the vectors whose coordinates vanish at the indices `i` for which `d i` does
not have the property. -/
theorem mem_iSup_eigenspace_diagonalHamiltonian_iff (d : n → ℝ) (P : ℝ → Prop)
    (ψ : EuclideanSpace ℂ n) :
    ψ ∈ (⨆ (μ : ℝ) (_ : P μ), eigenspace
        (diagonalHamiltonian d : EuclideanSpace ℂ n →ₗ[ℂ] EuclideanSpace ℂ n) (μ : ℂ)) ↔
      ∀ i, ¬ P (d i) → ψ.ofLp i = 0 := by
  constructor
  · intro h i hi
    let S : Submodule ℂ (EuclideanSpace ℂ n) :=
      LinearMap.ker ((EuclideanSpace.proj i : EuclideanSpace ℂ n →L[ℂ] ℂ) :
        EuclideanSpace ℂ n →ₗ[ℂ] ℂ)
    have hS : (⨆ (μ : ℝ) (_ : P μ), eigenspace
        (diagonalHamiltonian d : EuclideanSpace ℂ n →ₗ[ℂ] EuclideanSpace ℂ n) (μ : ℂ)) ≤ S := by
      refine iSup₂_le fun μ hμ φ hφ => ?_
      have hne : d i ≠ μ := fun h' => hi (h' ▸ hμ)
      exact (mem_eigenspace_diagonalHamiltonian_iff d μ φ).1 hφ i hne
    exact hS h
  · intro h
    have hsum := (EuclideanSpace.basisFun n ℂ).toBasis.sum_repr ψ
    rw [← hsum]
    refine Submodule.sum_mem _ fun i _ => ?_
    by_cases hi : P (d i)
    · refine Submodule.smul_mem _ _ ((le_iSup₂_of_le (f := fun (μ : ℝ) (_ : P μ) => eigenspace
        (diagonalHamiltonian d : EuclideanSpace ℂ n →ₗ[ℂ] EuclideanSpace ℂ n) (μ : ℂ))
        (d i) hi le_rfl) ?_)
      rw [mem_eigenspace_diagonalHamiltonian_iff]
      intro j hj
      have hji : j ≠ i := fun h' => hj (h' ▸ rfl)
      simp [hji]
    · have h0 : (EuclideanSpace.basisFun n ℂ).toBasis.repr ψ i = 0 := by
        simpa using h i hi
      rw [h0, zero_smul]
      exact Submodule.zero_mem _

end Quantum
