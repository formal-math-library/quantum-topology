import Canon.Lemmas.PerronFrobenius.Values
import Canon.Lemmas.PerronFrobenius.ZPlusRing

/-!
# Eigenvectors of all left multiplications in `ℝ ⊗ A`

For a ring `A` with a `ℤ`-basis `b`, an element `R` of `ℝ ⊗[ℤ] A` and an additive map
`D : A → ℝ`, this file studies the condition `(1 ⊗ x) * R = D x • R` for all `x : A`:

* it may be checked on the basis elements (`forall_one_tmul_mul_eq_iff_basis`);
* in coordinates it says that the coordinate vector of `R` is an eigenvector of the matrix of
  left multiplication by each `x` (`one_tmul_mul_eq_smul_iff_mulVec`).

It also computes the Frobenius–Perron dimension in three small rings: the integers with the
basis `1`, where it is the inclusion of `ℤ` in `ℝ`, the ring `ℤ[ω] / (ω² = ω)`, where both basis
elements have dimension `1`, and the ring `ℤ[ω] / (ω² = 1 + ω)`, where `ω` has the golden ratio.
-/

open Module
open scoped TensorProduct Matrix

namespace ZPlusRingB

variable {ι A : Type*} [Ring A]

/-- Left multiplication by `1 ⊗ x` on `ℝ ⊗ A` is the scalar extension of left multiplication by
`x` on `A`. -/
theorem one_tmul_mul_eq_baseChange (x : A) (R : ℝ ⊗[ℤ] A) :
    (1 : ℝ) ⊗ₜ[ℤ] x * R = (LinearMap.mul ℤ A x).baseChange ℝ R := by
  induction R using TensorProduct.induction_on with
  | zero => simp
  | tmul r a => simp
  | add R S hR hS => rw [mul_add, hR, hS, map_add]

/-- An element of `ℝ ⊗ A` that left multiplication by each basis element `b i` multiplies by
`D (b i)`, for an additive map `D`, is multiplied by `D x` under left multiplication by every
`x`. -/
theorem forall_one_tmul_mul_eq_iff_basis (b : Basis ι ℤ A) (D : A →+ ℝ) (R : ℝ ⊗[ℤ] A) :
    (∀ x, (1 : ℝ) ⊗ₜ[ℤ] x * R = D x • R) ↔ ∀ i, (1 : ℝ) ⊗ₜ[ℤ] b i * R = D (b i) • R := by
  refine ⟨fun h i => h (b i), fun h x => ?_⟩
  let f : A →+ ℝ ⊗[ℤ] A :=
    { toFun := fun x => (1 : ℝ) ⊗ₜ[ℤ] x * R
      map_zero' := by simp
      map_add' := fun x y => by rw [TensorProduct.tmul_add, add_mul] }
  let g : A →+ ℝ ⊗[ℤ] A :=
    { toFun := fun x => D x • R
      map_zero' := by simp
      map_add' := fun x y => by rw [map_add, add_smul] }
  have hfg : f.toIntLinearMap = g.toIntLinearMap := b.ext fun i => h i
  exact LinearMap.congr_fun hfg x

/-- In the coordinates of the basis `1 ⊗ b i`, left multiplication by `1 ⊗ x` is the matrix of
left multiplication by `x` in the basis `b`. -/
theorem repr_one_tmul_mul [Fintype ι] [DecidableEq ι] (b : Basis ι ℤ A) (x : A)
    (R : ℝ ⊗[ℤ] A) :
    ⇑((Algebra.TensorProduct.basis ℝ b).repr ((1 : ℝ) ⊗ₜ[ℤ] x * R)) =
      leftMulReal b x *ᵥ ⇑((Algebra.TensorProduct.basis ℝ b).repr R) := by
  rw [one_tmul_mul_eq_baseChange, ← toMatrix_baseChange_mul, LinearMap.toMatrix_mulVec_repr]

/-- Left multiplication by `1 ⊗ x` multiplies `R` by `c` exactly when the matrix of left
multiplication by `x` multiplies the coordinate vector of `R` by `c`. -/
theorem one_tmul_mul_eq_smul_iff_mulVec [Fintype ι] [DecidableEq ι] (b : Basis ι ℤ A) (x : A)
    (c : ℝ) (R : ℝ ⊗[ℤ] A) :
    (1 : ℝ) ⊗ₜ[ℤ] x * R = c • R ↔
      leftMulReal b x *ᵥ ⇑((Algebra.TensorProduct.basis ℝ b).repr R) =
        c • ⇑((Algebra.TensorProduct.basis ℝ b).repr R) := by
  rw [← repr_one_tmul_mul]
  constructor
  · intro h
    rw [h, map_smul, Finsupp.coe_smul]
  · intro h
    apply (Algebra.TensorProduct.basis ℝ b).repr.injective
    apply DFunLike.coe_injective
    rw [h, map_smul, Finsupp.coe_smul]

/-- The coordinates of `∑ j, r j ⊗ b j` in the basis `1 ⊗ b i` of `ℝ ⊗ A` are the `r i`. -/
theorem repr_sum_tmul [Fintype ι] (b : Basis ι ℤ A) (r : ι → ℝ) (i : ι) :
    (Algebra.TensorProduct.basis ℝ b).repr (∑ j, r j ⊗ₜ[ℤ] b j) i = r i := by
  have h : ∑ j, r j ⊗ₜ[ℤ] b j = ∑ j, r j • Algebra.TensorProduct.basis ℝ b j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.TensorProduct.basis_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [h, Basis.repr_sum_self]

/-- Left multiplication by `-1` has no eigenvalue `≥ 0` on `ℝ ⊗ A`, so the supremum of its
eigenvalues `≥ 0` is the default value `0`. -/
theorem perronEigenvalue_neg_one : perronEigenvalue (-1 : A) = 0 := by
  have hempty : {r : ℝ | 0 ≤ r ∧
      Module.End.HasEigenvalue ((LinearMap.mul ℤ A (-1)).baseChange ℝ) r} = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.2 ?_
    rintro r ⟨hr, h⟩
    obtain ⟨v, hv⟩ := h.exists_hasEigenvector
    have hmul : LinearMap.mul ℤ A (-1) = -LinearMap.id := by
      ext y
      simp
    have h1 := hv.apply_eq_smul
    rw [hmul, LinearMap.baseChange_neg, LinearMap.baseChange_id, LinearMap.neg_apply,
      LinearMap.id_apply] at h1
    have h2 : (r + 1) • v = 0 := by
      rw [add_smul, one_smul, ← h1, neg_add_cancel]
    rcases smul_eq_zero.1 h2 with h3 | h3
    · linarith
    · exact hv.2 h3
  rw [perronEigenvalue, hempty, Real.sSup_empty]

/-- On the ring of integers with its basis `1`, the Frobenius–Perron dimension is the inclusion
of `ℤ` in `ℝ`. -/
theorem FPdim_singleton (x : ℤ) : FPdim (Basis.singleton Unit ℤ) x = x := by
  have h1 : FPdim (Basis.singleton Unit ℤ) 1 = 1 := by
    have h := FPdim_basis_eq_sSup (Basis.singleton Unit ℤ) ()
    rw [Basis.singleton_apply] at h
    rw [h]
    exact sSup_eigenvalues_mul_one (Basis.singleton Unit ℤ)
  have hx : x = x • (1 : ℤ) := by simp
  rw [hx, map_zsmul, h1]
  simp

/-- In the ring `ℤ[ω] / (ω² = ω)` both basis elements, `1` and `ω`, have Frobenius–Perron
dimension `1`. -/
theorem FPdim_quadratic_zero_one (i : Fin 2) :
    FPdim (QuadraticAlgebra.basis (0 : ℤ) 1) (QuadraticAlgebra.basis (0 : ℤ) 1 i) = 1 := by
  rw [FPdim_basis_eq_sSup]
  fin_cases i
  · exact sSup_eigenvalues_mul_quadratic_zero 0 1
  · refine (sSup_eigenvalues_mul_quadratic_one le_rfl zero_le_one).trans ?_
    norm_num

/-- In the ring `ℤ[ω] / (ω² = 1 + ω)` the basis element `1` has Frobenius–Perron dimension `1`
and `ω` has the golden ratio. -/
theorem FPdim_quadratic_one_one :
    FPdim (QuadraticAlgebra.basis (1 : ℤ) 1) (QuadraticAlgebra.basis (1 : ℤ) 1 0) = 1 ∧
      FPdim (QuadraticAlgebra.basis (1 : ℤ) 1) (QuadraticAlgebra.basis (1 : ℤ) 1 1) =
        Real.goldenRatio :=
  ⟨(FPdim_basis_eq_sSup _ 0).trans (sSup_eigenvalues_mul_quadratic_zero 1 1),
    (FPdim_basis_eq_sSup _ 1).trans sSup_eigenvalues_mul_quadratic_one_one⟩

end ZPlusRingB
