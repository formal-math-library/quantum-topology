import Canon.NumberTheory.Automorphic.Quaternion.Adelic
import Mathlib.LinearAlgebra.Matrix.StdBasis
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.RingTheory.MatrixAlgebra

open Filter TensorProduct Matrix

noncomputable section

namespace NT.Witnesses.NumberTheory.Automorphic.Quaternion.Adelic

variable (F : Type*) [Field F]

/-- The standard basis `E₁₁, E₁₂, E₂₁, E₂₂` of `M(2, F)`, indexed by `Fin 4`. -/
def matrixBasis : Module.Basis (Fin 4) F (Matrix (Fin 2) (Fin 2) F) :=
  (Matrix.stdBasis F (Fin 2) (Fin 2)).reindex finProdFinEquiv

/-- The coordinates of `m` in the standard basis are its entries. -/
theorem stdBasis_repr_apply (m : Matrix (Fin 2) (Fin 2) F) (i j : Fin 2) :
    (Matrix.stdBasis F (Fin 2) (Fin 2)).repr m (i, j) = m i j := by
  simp [Matrix.stdBasis]

/-- The standard splitting `θ : L ⊗[F] M(2, F) ≃ₐ[L] M(2, L)`, `a ⊗ m ↦ a · m`. -/
def matrixSplit (L : Type*) [Field L] [Algebra F L] :
    L ⊗[F] Matrix (Fin 2) (Fin 2) F ≃ₐ[L] Matrix (Fin 2) (Fin 2) L :=
  { (matrixEquivTensor (Fin 2) F L).symm with
    commutes' := fun a => by
      change (matrixEquivTensor (Fin 2) F L).symm (a ⊗ₜ 1) = _
      rw [matrixEquivTensor_apply_symm]
      simp [Algebra.algebraMap_eq_smul_one] }

/-- The entries of `θ(x)` are the coordinates of `x` in the `L`-basis `1 ⊗ B`. -/
theorem matrixSplit_apply (L : Type*) [Field L] [Algebra F L]
    (x : L ⊗[F] Matrix (Fin 2) (Fin 2) F) (i j : Fin 2) :
    matrixSplit F L x i j =
      (Algebra.TensorProduct.basis L (matrixBasis F)).repr x (finProdFinEquiv (i, j)) := by
  induction x with
  | zero => simp
  | tmul a m =>
    change (matrixEquivTensor (Fin 2) F L).symm (a ⊗ₜ m) i j = _
    rw [matrixEquivTensor_apply_symm, Algebra.TensorProduct.basis_repr_tmul]
    simp [matrixBasis, stdBasis_repr_apply]
  | add x y hx hy => simp [map_add, hx, hy]

/-- A condition on the four indices `Fin 4 ≃ Fin 2 × Fin 2`, read entrywise. -/
theorem forall_fin_four_iff (P : Fin 4 → Prop) :
    (∀ k, P k) ↔ ∀ i j : Fin 2, P (finProdFinEquiv (i, j)) := by
  refine ⟨fun h i j => h _, fun h k => ?_⟩
  simpa using h (finProdFinEquiv (m := 2) (n := 2) |>.symm k).1
    (finProdFinEquiv (m := 2) (n := 2) |>.symm k).2

/-- The split quaternion algebra `M(2, F)` with `B = {E₁₁, E₁₂, E₂₁, E₂₂}` and the standard
`θ_v : F_v ⊗ M(2, F) ≃ M(2, F_v)` at every place: every place splits and `θ_v(L_v) = M(2, O_v)`
at every `v`. -/
def matrixSplittingFamily {V : Type*} (K : V → Type*) [∀ v, Field (K v)] [∀ v, Algebra F (K v)]
    (O : ∀ v, Subring (K v)) :
    QuaternionAlgebra.SplittingFamily F (Matrix (Fin 2) (Fin 2) F) K O where
  basis := matrixBasis F
  iso v _ := matrixSplit F (K v)
  integral := Eventually.of_forall fun v => ⟨⟨matrixSplit F (K v)⟩, fun x => by
    simp only [QuaternionAlgebra.localLattice, Set.mem_ofPred_eq, matrixSplit_apply]
    exact forall_fin_four_iff _⟩

/-- `p` is prime, for `p : Nat.Primes`. -/
instance primesFact (p : Nat.Primes) : Fact (p : ℕ).Prime := ⟨p.2⟩

/-- The genuine instance: the split quaternion algebra `M' = M(2, ℚ)` over the global field
`ℚ`, with the basis `B = {E₁₁, E₁₂, E₂₁, E₂₂}`, at the finite places `p` (`F_p = ℚ_p`,
`O_p = ℤ_p`):
`θ_p : ℚ_p ⊗ M(2, ℚ) ≃ M(2, ℚ_p)` is `a ⊗ m ↦ a · m`, and `θ_p(L_p) = M(2, ℤ_p)` for every `p`.
Jacquet–Langlands, *Automorphic Forms on GL(2)*, §9, p. 155. -/
def ratPadicSplittingFamily :
    QuaternionAlgebra.SplittingFamily ℚ (Matrix (Fin 2) (Fin 2) ℚ)
      (fun p : Nat.Primes => ℚ_[p]) (fun p => PadicInt.subring p) :=
  matrixSplittingFamily ℚ _ _

/-- In `ratPadicSplittingFamily` the lattice `L_p` is exactly `θ_p⁻¹(M(2, ℤ_p))`. -/
theorem ratPadicSplittingFamily_mem_localLattice_iff (p : Nat.Primes)
    (x : ℚ_[p] ⊗[ℚ] Matrix (Fin 2) (Fin 2) ℚ) :
    x ∈ QuaternionAlgebra.localLattice ratPadicSplittingFamily.basis (PadicInt.subring p) ↔
      ∀ i j, ‖matrixSplit ℚ ℚ_[p] x i j‖ ≤ 1 := by
  simp only [QuaternionAlgebra.localLattice, Set.mem_ofPred_eq, matrixSplit_apply,
    PadicInt.mem_subring_iff]
  exact forall_fin_four_iff _

end NT.Witnesses.NumberTheory.Automorphic.Quaternion.Adelic
