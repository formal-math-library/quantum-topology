import Canon.Lemmas.Symplectic.NilpotentSlice.Transversality
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Matrices with simple eigenvalues are regular points of the adjoint quotient

If the characteristic polynomial of `y` has pairwise distinct roots, every trace-zero first order
variation of its non-leading coefficients is realised by a variation of `y`; if `y` is a block
companion matrix, the variation can be taken in the first block column. So the fibres of the
adjoint quotient on the slice over configurations of distinct points are smooth.
-/

open Matrix Finset Polynomial

namespace Symplectic.NilpotentSlice

variable {𝕜 κ : Type*} [NontriviallyNormedField 𝕜] [Fintype κ] [DecidableEq κ]

/-- The derivative of the determinant along a line is the trace against the adjugate. -/
theorem hasDerivAt_det_add_smul (M z : Matrix κ κ 𝕜) :
    HasDerivAt (fun s : 𝕜 => (M + s • z).det) (M.adjugate * z).trace 0 := by
  have hentry : ∀ i j, HasDerivAt (fun s : 𝕜 => (M + s • z) i j) (z i j) 0 := fun i j => by
    simpa using ((hasDerivAt_id (0 : 𝕜)).mul_const (z i j)).const_add (M i j)
  have h : HasDerivAt
      (fun s : 𝕜 => ∑ σ : Equiv.Perm κ, (Equiv.Perm.sign σ : 𝕜) * ∏ i, (M + s • z) (σ i) i)
      (∑ σ : Equiv.Perm κ, (Equiv.Perm.sign σ : 𝕜) *
        ∑ i, (∏ j ∈ univ.erase i, (M + (0 : 𝕜) • z) (σ j) j) • z (σ i) i) 0 :=
    HasDerivAt.fun_sum fun σ _ =>
      (HasDerivAt.fun_finsetProd fun i _ => hentry (σ i) i).const_mul _
  simp only [← Matrix.det_apply'] at h
  refine h.congr_deriv ?_
  have hcol : ∀ i, (M.adjugate * z) i i = (M.updateCol i fun k => z k i).det := fun i => by
    rw [← cramer_apply, cramer_eq_adjugate_mulVec, Matrix.mul_apply, mulVec, dotProduct]
  simp only [Matrix.trace, Matrix.diag_apply, hcol, Matrix.det_apply']
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  rw [← Finset.mul_prod_erase univ (fun j => M.updateCol i (fun k => z k i) (σ j) j) (mem_univ i),
    updateCol_self, smul_eq_mul, mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [updateCol_ne (ne_of_mem_erase hj)]
  simp

/-- The value at `μ` of the characteristic polynomial moves along a line by minus the trace
against the adjugate of `μ - y`. -/
theorem hasDerivAt_eval_charpoly (y z : Matrix κ κ 𝕜) (μ : 𝕜) :
    HasDerivAt (fun s : 𝕜 => (y + s • z).charpoly.eval μ)
      (-((scalar κ μ - y).adjugate * z).trace) 0 := by
  have h := hasDerivAt_det_add_smul (scalar κ μ - y) (-z)
  rw [mul_neg, trace_neg] at h
  simpa only [eval_charpoly, smul_neg, ← sub_eq_add_neg, sub_add_eq_sub_sub] using h

/-- The trace of the adjugate of `μ - y` is the derivative of the characteristic polynomial. -/
theorem trace_adjugate_scalar_sub (y : Matrix κ κ 𝕜) (μ : 𝕜) :
    (scalar κ μ - y).adjugate.trace = y.charpoly.derivative.eval μ := by
  have h1 := hasDerivAt_det_add_smul (scalar κ μ - y) 1
  rw [mul_one] at h1
  have h2 : HasDerivAt (fun s : 𝕜 => y.charpoly.eval (μ + s))
      (y.charpoly.derivative.eval μ) 0 := by
    have h := HasDerivAt.comp (0 : 𝕜) (y.charpoly.hasDerivAt (μ + 0))
      ((hasDerivAt_id (0 : 𝕜)).const_add μ)
    simpa [Function.comp_def] using h
  refine h1.unique (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_))
  simp only [eval_charpoly, map_add]
  congr 1
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, one_apply_eq, scalar_apply,
      diagonal_apply_eq, smul_eq_mul, mul_one]
    ring
  · simp [hij]

/-- At an eigenvalue `μ` a polynomial in `y` acts on the adjugate of `μ - y` by its value at
`μ`. -/
theorem aeval_mul_adjugate (y : Matrix κ κ 𝕜) (μ : 𝕜) (hμ : y.charpoly.eval μ = 0)
    (q : 𝕜[X]) :
    aeval y q * (scalar κ μ - y).adjugate = q.eval μ • (scalar κ μ - y).adjugate := by
  have h0 : y * (scalar κ μ - y).adjugate = μ • (scalar κ μ - y).adjugate := by
    have h := mul_adjugate (scalar κ μ - y)
    rw [← eval_charpoly, hμ, zero_smul, sub_mul, sub_eq_zero] at h
    rw [← h, Matrix.smul_eq_diagonal_mul, scalar_apply]
  induction q using Polynomial.induction_on' with
  | add p r hp hr => rw [map_add, add_mul, hp, hr, eval_add, add_smul]
  | monomial k c =>
    induction k generalizing c with
    | zero => simp [Algebra.algebraMap_eq_smul_one]
    | succ k ih =>
      rw [← monomial_mul_X, map_mul, aeval_X, mul_assoc, h0, mul_smul_comm, ih c, smul_smul,
        eval_mul, eval_X, mul_comm μ]

/-- A commutator does not move the values of the characteristic polynomial at its roots. -/
theorem trace_adjugate_mul_commutator (y u : Matrix κ κ 𝕜) (μ : 𝕜)
    (hμ : y.charpoly.eval μ = 0) :
    ((scalar κ μ - y).adjugate * (u * y - y * u)).trace = 0 := by
  set M := scalar κ μ - y with hM
  have hdet : M.det = 0 := by rw [hM, ← eval_charpoly, hμ]
  have hy : y = scalar κ μ - M := (sub_sub_cancel _ _).symm
  have hc : scalar κ μ * u = u * scalar κ μ := (scalar_commute μ (fun _ => Commute.all _ _) u).eq
  have hr : u * y - y * u = M * u - u * M := by
    rw [hy, mul_sub, sub_mul, hc]
    abel
  rw [hr, mul_sub, trace_sub, ← mul_assoc, adjugate_mul, hdet, zero_smul, zero_mul,
    ← mul_assoc, trace_mul_cycle, mul_adjugate, hdet, zero_smul, zero_mul, trace_zero, sub_zero]

variable {μ : κ → 𝕜} {y : Matrix κ κ 𝕜}

/-- First order variations of the coefficients are determined by those of the values at the
simple roots. -/
theorem hasDerivAt_coeff_charpoly [Nonempty κ] (hμ : Function.Injective μ) (π : 𝕜[X])
    (hπ : π.degree < Fintype.card κ) (z : Matrix κ κ 𝕜)
    (hz : ∀ k, -((scalar κ (μ k) - y).adjugate * z).trace = π.eval (μ k)) (i : ℕ) :
    HasDerivAt (fun s : 𝕜 => (y + s • z).charpoly.coeff i) (π.coeff i) 0 := by
  have hinj : Set.InjOn μ ↑(univ : Finset κ) := hμ.injOn
  have hrep : ∀ P : 𝕜[X], P.degree < Fintype.card κ →
      P.coeff i = ∑ k, P.eval (μ k) * (Lagrange.basis univ μ k).coeff i := by
    intro P hP
    have h := congrArg (fun Q : 𝕜[X] => Q.coeff i)
      (Lagrange.eq_interpolate (f := P) hinj (by simpa using hP))
    simpa [Lagrange.interpolate_apply, finsetSum_coeff, coeff_C_mul] using h
  have hlow : ∀ s : 𝕜,
      ((y + s • z).charpoly - X ^ Fintype.card κ).degree < (Fintype.card κ : WithBot ℕ) := by
    intro s
    refine (degree_sub_lt_left (by rw [charpoly_degree_eq_dim (y + s • z), degree_X_pow])
      (charpoly_monic _).ne_zero ?_).trans_eq (charpoly_degree_eq_dim _)
    rw [(charpoly_monic _).leadingCoeff, leadingCoeff_X_pow]
  have heq : ∀ s : 𝕜, (y + s • z).charpoly.coeff i =
      (∑ k, ((y + s • z).charpoly.eval (μ k) - μ k ^ Fintype.card κ) *
        (Lagrange.basis univ μ k).coeff i) + (X ^ Fintype.card κ : 𝕜[X]).coeff i := by
    intro s
    have h := hrep _ (hlow s)
    rw [coeff_sub, sub_eq_iff_eq_add] at h
    simpa using h
  simp only [heq, hrep π hπ]
  refine (HasDerivAt.fun_sum fun k _ => ?_).add_const _
  refine ((?_ : HasDerivAt (fun s : 𝕜 => (y + s • z).charpoly.eval (μ k))
    (π.eval (μ k)) 0).sub_const _).mul_const _
  rw [← hz k]
  exact hasDerivAt_eval_charpoly y z (μ k)

/-- **Regularity.** At a matrix with simple eigenvalues every variation of the non-leading
coefficients of the characteristic polynomial with vanishing `X ^ (card - 1)` coefficient comes
from a trace-zero variation of the matrix. -/
theorem exists_traceless_hasDerivAt_coeff [Nonempty κ] (hμ : Function.Injective μ)
    (hy : y.charpoly = ∏ k, (X - C (μ k))) (π : 𝕜[X]) (hπ : π.degree < Fintype.card κ)
    (hπ' : π.coeff (Fintype.card κ - 1) = 0) :
    ∃ z : Matrix κ κ 𝕜, z.trace = 0 ∧
      (∀ k, -((scalar κ (μ k) - y).adjugate * z).trace = π.eval (μ k)) ∧
      ∀ i, HasDerivAt (fun s : 𝕜 => (y + s • z).charpoly.coeff i) (π.coeff i) 0 := by
  have hroot : ∀ k, y.charpoly.eval (μ k) = 0 := fun k => by
    rw [hy, eval_prod]
    exact Finset.prod_eq_zero (mem_univ k) (by simp)
  have hne : ∀ k, y.charpoly.derivative.eval (μ k) ≠ 0 := fun k => by
    have hs : y.charpoly.Separable := by
      rw [hy]
      exact separable_prod_X_sub_C_iff.2 hμ
    exact hs.eval₂_derivative_ne_zero (RingHom.id 𝕜) (by simpa [eval₂_id] using hroot k)
  let q := Lagrange.interpolate univ μ fun k => -π.eval (μ k) / y.charpoly.derivative.eval (μ k)
  have hq : ∀ k, -((scalar κ (μ k) - y).adjugate * aeval y q).trace = π.eval (μ k) := by
    intro k
    rw [trace_mul_comm, aeval_mul_adjugate y _ (hroot k), trace_smul, trace_adjugate_scalar_sub,
      Lagrange.eval_interpolate_at_node _ hμ.injOn (mem_univ k), smul_eq_mul,
      div_mul_cancel₀ _ (hne k), neg_neg]
  have hd := hasDerivAt_coeff_charpoly hμ π hπ _ hq
  refine ⟨_, ?_, hq, hd⟩
  have h1 : HasDerivAt (fun s : 𝕜 => -(y + s • aeval y q).charpoly.coeff (Fintype.card κ - 1))
      0 0 := by
    simpa [hπ'] using (hd (Fintype.card κ - 1)).fun_neg
  simp only [← trace_eq_neg_charpoly_coeff, trace_add, trace_smul, smul_eq_mul] at h1
  have h2 : HasDerivAt (fun s : 𝕜 => y.trace + s * (aeval y q).trace) (aeval y q).trace 0 := by
    simpa using ((hasDerivAt_id (0 : 𝕜)).mul_const (aeval y q).trace).const_add y.trace
  exact h2.unique h1

/-- **Regularity on the slice.** At a block companion matrix with simple eigenvalues the variation
can be taken in the first block column. -/
theorem exists_supported_hasDerivAt_coeff {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    [Nonempty (Fin m × ι)] {y : Matrix (Fin m × ι) (Fin m × ι) 𝕜}
    (hslice : ∀ (i j : Fin m) a b, (j : ℕ) ≠ 0 →
      y (i, a) (j, b) = if (i : ℕ) + 1 = j ∧ a = b then 1 else 0)
    {μ : Fin m × ι → 𝕜} (hμ : Function.Injective μ) (hy : y.charpoly = ∏ k, (X - C (μ k)))
    (π : 𝕜[X]) (hπ : π.degree < Fintype.card (Fin m × ι))
    (hπ' : π.coeff (Fintype.card (Fin m × ι) - 1) = 0) :
    ∃ z : Matrix (Fin m × ι) (Fin m × ι) 𝕜, z.trace = 0 ∧
      (∀ p (j : Fin m) b, (j : ℕ) ≠ 0 → z p (j, b) = 0) ∧
      ∀ i, HasDerivAt (fun s : 𝕜 => (y + s • z).charpoly.coeff i) (π.coeff i) 0 := by
  obtain ⟨z, hz, hval, -⟩ := exists_traceless_hasDerivAt_coeff hμ hy π hπ hπ'
  obtain ⟨u, hu0, hu⟩ := exists_traceless_sub_commutator_supported y hslice z hz
  refine ⟨_, hu0, hu, hasDerivAt_coeff_charpoly hμ π hπ _ fun k => ?_⟩
  rw [mul_sub, trace_sub, trace_adjugate_mul_commutator y u _ ?_, sub_zero, hval k]
  rw [hy, eval_prod]
  exact Finset.prod_eq_zero (mem_univ k) (by simp)

end Symplectic.NilpotentSlice
