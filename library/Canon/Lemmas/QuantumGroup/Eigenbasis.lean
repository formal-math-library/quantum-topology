/-
Bases of eigenvectors: existence, tensor products, duals, and operators determined on them.
-/
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Basis.Basic

/-!
# Bases of eigenvectors

An endomorphism `T` of a vector space `V` is diagonalisable when `V` is the sum of the
eigenspaces of `T`, equivalently when `V` has a basis of eigenvectors of `T`.  This file gives
the passage between the two forms and the behaviour of bases of eigenvectors under tensor
products and duals.  It uses Mathlib alone.

## Main results

* `Module.End.exists_basis_of_iSup_eigenspace`: a basis of eigenvectors, when the eigenspaces
  span.
* `Module.End.iSup_eigenspace_eq_top_of_basis`: the converse.
* `Module.End.exists_eq_of_hasEigenvalue_of_basis`: the eigenvalues of `T` are the eigenvalues
  of the vectors of a basis of eigenvectors.
* `Module.End.apply_eq_smul_of_basis`: an operator `K` that acts on a basis of eigenvectors of
  `T` by a function `χ` of the eigenvalue acts on every eigenvector of `T` by `χ` of its
  eigenvalue.
* `Module.End.map_add_map_tensorProduct_basis`, `Module.End.dualBasis_comp`: eigenvectors of
  `T ⊗ 1 + 1 ⊗ T'` and of the transpose of `T`.
-/

open Module TensorProduct

namespace Module.End

universe u

variable {k : Type*} [Field k] {V : Type u} [AddCommGroup V] [Module k V]
  {W : Type*} [AddCommGroup W] [Module k W]

/-- If the eigenspaces of `T` span a finite-dimensional space, the space has a finite basis of
eigenvectors of `T`. -/
theorem exists_basis_of_iSup_eigenspace [FiniteDimensional k V] (T : Module.End k V)
    (h : ⨆ μ : k, eigenspace T μ = ⊤) :
    ∃ (ι : Type u) (_ : Fintype ι) (b : Basis ι k V) (wt : ι → k),
      ∀ i, T (b i) = wt i • b i := by
  classical
  let S : Set V := {v | ∃ μ : k, T v = μ • v}
  have hS : Submodule.span k S = ⊤ := by
    rw [eq_top_iff, ← h]
    refine iSup_le fun μ => ?_
    intro v hv
    exact Submodule.subset_span ⟨μ, mem_eigenspace_iff.1 hv⟩
  obtain ⟨B, hBS, hspan, hli⟩ := exists_linearIndependent k S
  have hB : ⊤ ≤ Submodule.span k (Set.range ((↑) : B → V)) := by
    rw [Subtype.range_coe, hspan, hS]
  let b : Basis B k V := Basis.mk hli hB
  have hb : ∀ i : B, b i = (i : V) := fun i => by simp [b]
  refine ⟨B, FiniteDimensional.fintypeBasisIndex b, b, fun i => (hBS i.2).choose, fun i => ?_⟩
  rw [hb]
  exact (hBS i.2).choose_spec

/-- If a space has a basis of eigenvectors of `T`, the eigenspaces of `T` span it. -/
theorem iSup_eigenspace_eq_top_of_basis {ι : Type*} (T : Module.End k V) (b : Basis ι k V)
    (wt : ι → k) (hT : ∀ i, T (b i) = wt i • b i) : ⨆ μ : k, eigenspace T μ = ⊤ := by
  rw [eq_top_iff, ← b.span_eq, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  exact Submodule.mem_iSup_of_mem (wt i) (mem_eigenspace_iff.2 (hT i))

/-- The coordinates of `T v` in a basis of eigenvectors of `T`. -/
theorem repr_apply_of_basis {ι : Type*} (T : Module.End k V) (b : Basis ι k V) (wt : ι → k)
    (hT : ∀ i, T (b i) = wt i • b i) (v : V) (i : ι) :
    b.repr (T v) i = wt i * b.repr v i := by
  have key : (Finsupp.lapply i ∘ₗ b.repr.toLinearMap) ∘ₗ T =
      wt i • (Finsupp.lapply i ∘ₗ b.repr.toLinearMap) := by
    refine b.ext fun j => ?_
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe, hT, map_smul,
      Basis.repr_self, LinearMap.smul_apply, Finsupp.lapply_apply, smul_eq_mul]
    by_cases hij : j = i
    · subst hij
      simp
    · have h0 : (Finsupp.single j (1 : k)) i = 0 := Finsupp.single_eq_of_ne' hij
      simp [h0]
  simpa using LinearMap.congr_fun key v

/-- An eigenvalue of an operator with a basis of eigenvectors is the eigenvalue of one of the
vectors of the basis. -/
theorem exists_eq_of_hasEigenvalue_of_basis {ι : Type*} (T : Module.End k V) (b : Basis ι k V)
    (wt : ι → k) (hT : ∀ i, T (b i) = wt i • b i) {μ : k} (hμ : T.HasEigenvalue μ) :
    ∃ i, wt i = μ := by
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have hex : ∃ i, b.repr v i ≠ 0 := by
    by_contra h
    exact hv.2 (b.repr.map_eq_zero_iff.1 (Finsupp.ext fun i => not_not.1 fun hi => h ⟨i, hi⟩))
  obtain ⟨i, hi⟩ := hex
  have h1 := repr_apply_of_basis T b wt hT v i
  rw [hv.apply_eq_smul, map_smul, Finsupp.smul_apply, smul_eq_mul] at h1
  exact ⟨i, (mul_right_cancel₀ hi h1).symm⟩

/-- Let `b` be a basis of eigenvectors of `T`, with `T (b i) = wt i • b i`, on which another
operator `K` acts by `K (b i) = χ (wt i) • b i`.  Then `K v = χ μ • v` for every eigenvector `v`
of `T` with eigenvalue `μ`. -/
theorem apply_eq_smul_of_basis {ι : Type*} (T K : Module.End k V) (b : Basis ι k V)
    (wt : ι → k) (χ : k → k) (hT : ∀ i, T (b i) = wt i • b i)
    (hK : ∀ i, K (b i) = χ (wt i) • b i) (μ : k) (v : V) (hv : T v = μ • v) :
    K v = χ μ • v := by
  refine b.ext_elem fun i => ?_
  have h1 := repr_apply_of_basis T b wt hT v i
  have h2 := repr_apply_of_basis K b (fun i => χ (wt i)) hK v i
  rw [hv, map_smul, Finsupp.smul_apply, smul_eq_mul] at h1
  rw [h2, map_smul, Finsupp.smul_apply, smul_eq_mul]
  by_cases hc : b.repr v i = 0
  · rw [hc, mul_zero, mul_zero]
  · have : μ = wt i := mul_right_cancel₀ hc h1
    rw [this]

/-- The tensor products of eigenvectors of `T` and `T'` are eigenvectors of `T ⊗ 1 + 1 ⊗ T'`,
with the sum of the eigenvalues. -/
theorem map_add_map_tmul (T : Module.End k V) (T' : Module.End k W) {v : V} {w : W} {μ ν : k}
    (hv : T v = μ • v) (hw : T' w = ν • w) :
    (TensorProduct.map T LinearMap.id + TensorProduct.map LinearMap.id T' :
        V ⊗[k] W →ₗ[k] V ⊗[k] W) (v ⊗ₜ[k] w) = (μ + ν) • (v ⊗ₜ[k] w) := by
  simp only [LinearMap.add_apply, TensorProduct.map_tmul, LinearMap.id_coe, id_eq, hv, hw,
    TensorProduct.smul_tmul', TensorProduct.tmul_smul, add_smul]

/-- The tensor product of two bases of eigenvectors is a basis of eigenvectors of
`T ⊗ 1 + 1 ⊗ T'`. -/
theorem map_add_map_tensorProduct_basis {ι κ : Type*} (T : Module.End k V)
    (T' : Module.End k W) (b : Basis ι k V) (c : Basis κ k W) (wt : ι → k) (wt' : κ → k)
    (hT : ∀ i, T (b i) = wt i • b i) (hT' : ∀ j, T' (c j) = wt' j • c j) (p : ι × κ) :
    (TensorProduct.map T LinearMap.id + TensorProduct.map LinearMap.id T' :
        V ⊗[k] W →ₗ[k] V ⊗[k] W) (b.tensorProduct c p) =
      (wt p.1 + wt' p.2) • b.tensorProduct c p := by
  rw [Basis.tensorProduct_apply']
  exact map_add_map_tmul T T' (hT p.1) (hT' p.2)

/-- On the tensor product of two bases on which `K` and `K'` act by scalars, `K ⊗ K'` acts by
the products of the scalars. -/
theorem map_tensorProduct_basis {ι κ : Type*} (K : Module.End k V) (K' : Module.End k W)
    (b : Basis ι k V) (c : Basis κ k W) (s : ι → k) (s' : κ → k)
    (hK : ∀ i, K (b i) = s i • b i) (hK' : ∀ j, K' (c j) = s' j • c j) (p : ι × κ) :
    TensorProduct.map K K' (b.tensorProduct c p) = (s p.1 * s' p.2) • b.tensorProduct c p := by
  simp only [Basis.tensorProduct_apply', TensorProduct.map_tmul, hK, hK',
    TensorProduct.smul_tmul_smul]

/-- The dual basis of a basis of eigenvectors of `T` consists of eigenvectors of the transpose
of `T`, with the same eigenvalues. -/
theorem dualBasis_comp {ι : Type*} [Finite ι] [DecidableEq ι] (T : Module.End k V)
    (b : Basis ι k V) (wt : ι → k) (hT : ∀ i, T (b i) = wt i • b i) (i : ι) :
    b.dualBasis i ∘ₗ T = wt i • b.dualBasis i := by
  refine b.ext fun j => ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, hT, map_smul, Basis.dualBasis_apply_self,
    LinearMap.smul_apply, smul_eq_mul]
  split_ifs with h
  · rw [h]
  · rw [mul_zero, mul_zero]

end Module.End
