/-
Linear maps out of internal direct sums, diagonal operators, and tensor products.
-/
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.TensorProduct.Associator

/-!
# Internal direct sums: maps given on the summands and diagonal operators

Let `M` be a module over a commutative ring `R` that is the internal direct sum of a family
`A i` of submodules.

* `DirectSum.IsInternal.lsum`: the linear map out of `M` with given restrictions to the `A i`.
* `DirectSum.IsInternal.linearMap_ext`: two linear maps that agree on every `A i` are equal;
  `DirectSum.IsInternal.tensor_ext` and `DirectSum.IsInternal.tensor_ext₃` are the versions for
  maps out of a tensor product of two or three such modules, which are determined by their
  values on the tensors of homogeneous elements.
* `DirectSum.IsInternal.tensorDiag`: for a second module `M'`, the internal direct sum of
  submodules `B j`, and scalars `c i j`, the endomorphism of `M ⊗ M'` that multiplies `x ⊗ y` by
  `c i j` for `x` in `A i` and `y` in `B j`.  For a quantum group this is the diagonal factor of
  the R-matrix.
-/

open scoped TensorProduct

namespace DirectSum

namespace IsInternal

variable {R : Type*} [CommRing R] {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
  {M M' N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
  [AddCommGroup N] [Module R N] {A : ι → Submodule R M} {B : κ → Submodule R M'}

set_option backward.isDefEq.respectTransparency false in
/-- The linear map out of an internal direct sum of submodules with given restrictions to the
summands. -/
noncomputable def lsum (h : IsInternal A) (φ : ∀ i, A i →ₗ[R] N) : M →ₗ[R] N :=
  toModule R ι N φ ∘ₗ (LinearEquiv.ofBijective (coeLinearMap A) h).symm.toLinearMap

set_option backward.isDefEq.respectTransparency false in
/-- The map `lsum` restricts to the given maps on the summands. -/
theorem lsum_apply_of_mem (h : IsInternal A) (φ : ∀ i, A i →ₗ[R] N) {i : ι} {x : M}
    (hx : x ∈ A i) : h.lsum φ x = φ i ⟨x, hx⟩ := by
  have h1 : (LinearEquiv.ofBijective (coeLinearMap A) h).symm x =
      lof R ι (fun i => A i) i ⟨x, hx⟩ := by
    rw [LinearEquiv.symm_apply_eq, LinearEquiv.ofBijective_apply]
    exact (coeLinearMap_of A i ⟨x, hx⟩).symm
  rw [lsum, LinearMap.comp_apply, LinearEquiv.coe_coe, h1, toModule_lof]

/-- Two linear maps out of an internal direct sum of submodules that agree on every summand
are equal. -/
theorem linearMap_ext (h : IsInternal A) {f g : M →ₗ[R] N}
    (hfg : ∀ i, ∀ x ∈ A i, f x = g x) : f = g := by
  refine LinearMap.ext fun x => ?_
  have hx : x ∈ ⨆ i, A i := by
    rw [h.submodule_iSup_eq_top]
    exact Submodule.mem_top
  induction hx using Submodule.iSup_induction' with
  | mem i x hx => exact hfg i x hx
  | zero => rw [map_zero, map_zero]
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]

/-- Two linear maps out of the tensor product of two internal direct sums that agree on the
tensors of homogeneous elements are equal. -/
theorem tensor_ext (h : IsInternal A) (h' : IsInternal B) {f g : M ⊗[R] M' →ₗ[R] N}
    (hfg : ∀ i j, ∀ x ∈ A i, ∀ y ∈ B j, f (x ⊗ₜ[R] y) = g (x ⊗ₜ[R] y)) : f = g := by
  refine TensorProduct.ext (h.linearMap_ext fun i x hx => h'.linearMap_ext fun j y hy => ?_)
  exact hfg i j x hx y hy

/-- Two linear maps out of the tensor product of three internal direct sums that agree on the
tensors of homogeneous elements are equal. -/
theorem tensor_ext₃ {ν : Type*} [DecidableEq ν] {M'' : Type*} [AddCommGroup M'']
    [Module R M''] {D : ν → Submodule R M''} (h : IsInternal A) (h' : IsInternal B)
    (h'' : IsInternal D) {f g : (M ⊗[R] M') ⊗[R] M'' →ₗ[R] N}
    (hfg : ∀ i j l, ∀ x ∈ A i, ∀ y ∈ B j, ∀ z ∈ D l,
      f ((x ⊗ₜ[R] y) ⊗ₜ[R] z) = g ((x ⊗ₜ[R] y) ⊗ₜ[R] z)) : f = g := by
  refine TensorProduct.ext (h.tensor_ext h' fun i j x hx y hy =>
    h''.linearMap_ext fun l z hz => ?_)
  exact hfg i j l x hx y hy z hz

/-- The endomorphism of an internal direct sum that multiplies the summand `A i` by `c i`. -/
noncomputable def diag (h : IsInternal A) (c : ι → R) : Module.End R M :=
  h.lsum fun i => c i • (A i).subtype

/-- The operator `diag c` multiplies the elements of `A i` by `c i`. -/
theorem diag_apply_of_mem (h : IsInternal A) (c : ι → R) {i : ι} {x : M} (hx : x ∈ A i) :
    h.diag c x = c i • x := by
  rw [diag, h.lsum_apply_of_mem _ hx]
  rfl

/-- The endomorphism of the tensor product of two internal direct sums that multiplies
`x ⊗ y` by `c i j` for `x` in `A i` and `y` in `B j`. -/
noncomputable def tensorDiag (h : IsInternal A) (h' : IsInternal B) (c : ι → κ → R) :
    Module.End R (M ⊗[R] M') :=
  TensorProduct.lift (h.lsum fun i =>
    (LinearMap.lcomp R (M ⊗[R] M') (h'.diag (c i))) ∘ₗ TensorProduct.mk R M M' ∘ₗ
      (A i).subtype)

/-- The operator `tensorDiag c` multiplies `x ⊗ y` by `c i j` for `x` in `A i` and `y` in
`B j`. -/
theorem tensorDiag_tmul (h : IsInternal A) (h' : IsInternal B) (c : ι → κ → R) {i : ι} {j : κ}
    {x : M} (hx : x ∈ A i) {y : M'} (hy : y ∈ B j) :
    h.tensorDiag h' c (x ⊗ₜ[R] y) = c i j • (x ⊗ₜ[R] y) := by
  rw [tensorDiag, TensorProduct.lift.tmul, h.lsum_apply_of_mem _ hx]
  simp only [LinearMap.comp_apply, LinearMap.lcomp_apply, Submodule.subtype_apply,
    TensorProduct.mk_apply]
  rw [h'.diag_apply_of_mem _ hy, TensorProduct.tmul_smul]

/-- The operators `tensorDiag` multiply pointwise. -/
theorem tensorDiag_mul (h : IsInternal A) (h' : IsInternal B) (c c' : ι → κ → R) :
    h.tensorDiag h' c * h.tensorDiag h' c' = h.tensorDiag h' fun i j => c i j * c' i j :=
  h.tensor_ext h' fun i j x hx y hy => by
    rw [Module.End.mul_apply, tensorDiag_tmul h h' c' hx hy, map_smul,
      tensorDiag_tmul h h' c hx hy, tensorDiag_tmul h h' _ hx hy, smul_smul, mul_comm]

/-- The operator `tensorDiag` of the constant `1` is the identity. -/
theorem tensorDiag_one (h : IsInternal A) (h' : IsInternal B) :
    h.tensorDiag h' (fun _ _ => (1 : R)) = 1 :=
  h.tensor_ext h' fun i j x hx y hy => by
    rw [tensorDiag_tmul h h' _ hx hy, one_smul, Module.End.one_apply]

/-- The operator `tensorDiag` of a family of units is invertible. -/
theorem isUnit_tensorDiag (h : IsInternal A) (h' : IsInternal B) (c : ι → κ → Rˣ) :
    IsUnit (h.tensorDiag h' fun i j => ((c i j : Rˣ) : R)) :=
  ⟨⟨h.tensorDiag h' fun i j => ((c i j : Rˣ) : R),
    h.tensorDiag h' fun i j => (((c i j)⁻¹ : Rˣ) : R),
    by rw [tensorDiag_mul]; simp only [Units.mul_inv]; exact tensorDiag_one h h',
    by rw [tensorDiag_mul]; simp only [Units.inv_mul]; exact tensorDiag_one h h'⟩, rfl⟩

end IsInternal

end DirectSum
