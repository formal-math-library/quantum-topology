import Canon.Other.Proofs.Lemmas.CharacterVariety.TraceIdentities
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Powers and traces in `SL₂`

A power of a matrix of determinant one is a combination of the matrix and the identity whose
coefficients are Chebyshev polynomials in the trace. Over a local `ℂ`-algebra a matrix of
determinant one and finite order has a trace in `ℂ`: of the linear factors of `X ^ N - 1` all but
one conjugate pair are invertible at the matrix.
-/

open Matrix Polynomial
open scoped MatrixGroups

namespace Canon.CharacterVariety

section Chebyshev

variable {R : Type*} [CommRing R] {M : Matrix (Fin 2) (Fin 2) R}

/-- `M ^ (j + 1) = S_j(t) M - S_{j-1}(t)` for a matrix of determinant one and trace `t`. -/
lemma pow_succ_eq_chebyshev_smul_sub (hM : M.det = 1) (j : ℕ) :
    M ^ (j + 1) = (Chebyshev.S R j).eval M.trace • M -
      (Chebyshev.S R (j - 1)).eval M.trace • (1 : Matrix (Fin 2) (Fin 2) R) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, ih, sub_mul, smul_mul_assoc, mul_self_eq_trace_smul_sub_one hM, smul_mul_assoc,
      one_mul]
    push_cast
    rw [show ((j : ℤ) + 1 - 1) = j by ring, show (j : ℤ) + 1 = ((j : ℤ) - 1) + 2 by ring,
      Chebyshev.S_add_two]
    simp only [sub_add_cancel, eval_sub, eval_mul, eval_X]
    module

/-- `μ ^ (j + 1) = S_j(t) μ - S_{j-1}(t)` for a root `μ` of `X ^ 2 - t X + 1`. -/
lemma pow_succ_eq_chebyshev_mul_sub {μ t : R} (hμ : μ * μ = t * μ - 1) (j : ℕ) :
    μ ^ (j + 1) = (Chebyshev.S R j).eval t * μ - (Chebyshev.S R (j - 1)).eval t := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, ih]
    push_cast
    rw [show ((j : ℤ) + 1 - 1) = j by ring, show (j : ℤ) + 1 = ((j : ℤ) - 1) + 2 by ring,
      Chebyshev.S_add_two]
    simp only [sub_add_cancel, eval_sub, eval_mul, eval_X]
    linear_combination (Chebyshev.S R j).eval t * hμ

/-- Powers of elements of `SL₂` with equal traces have equal traces. -/
lemma trace_pow_eq_of_trace_eq {A B : SL(2, R)} (h : A.1.trace = B.1.trace) (j : ℕ) :
    (A ^ j).1.trace = (B ^ j).1.trace := by
  cases j with
  | zero => rw [pow_zero, pow_zero]
  | succ j =>
    rw [SpecialLinearGroup.coe_pow, SpecialLinearGroup.coe_pow,
      pow_succ_eq_chebyshev_smul_sub A.2, pow_succ_eq_chebyshev_smul_sub B.2]
    simp only [trace_sub, trace_smul, h]

end Chebyshev

/-- The trace of an element of `SL₂` of finite order over a local `ℂ`-algebra is a constant. -/
theorem exists_trace_eq_algebraMap_of_pow_eq_one {R : Type*} [CommRing R] [Algebra ℂ R]
    [IsLocalRing R] {M : SL(2, R)} {N : ℕ} (hN : 0 < N) (hM : M ^ N = 1) :
    ∃ c : ℂ, M.1.trace = algebraMap ℂ R c := by
  classical
  have hprim := Complex.isPrimitiveRoot_exp N hN.ne'
  have hprod := X_pow_sub_one_eq_prod hN hprim
  set s : Finset ℂ := nthRootsFinset N (1 : ℂ) with hs
  set lin : ℂ → Matrix (Fin 2) (Fin 2) R := fun z => aeval M.1 (X - C z) with hlin
  have hzero : aeval M.1 (∏ z ∈ s, (X - C z) : ℂ[X]) = 0 := by
    rw [← hprod, map_sub, map_pow, aeval_X, map_one, ← SpecialLinearGroup.coe_pow, hM,
      SpecialLinearGroup.coe_one, sub_self]
  have hdet : ∀ z : ℂ, (lin z).det =
      algebraMap ℂ R (z * z) - algebraMap ℂ R z * M.1.trace + 1 := fun z => by
    have h := M.2
    rw [Matrix.det_fin_two] at h ⊢
    simp [lin, Matrix.algebraMap_matrix_apply, Matrix.trace_fin_two]
    linear_combination h
  obtain ⟨μ, hμs, hμ⟩ : ∃ μ ∈ s, ¬IsUnit (lin μ).det := by
    by_contra hall
    push Not at hall
    have h := congrArg Matrix.det hzero
    rw [Matrix.det_zero] at h
    have hu : IsUnit ((Matrix.detMonoidHom.comp ((aeval M.1 : ℂ[X] →ₐ[ℂ] _) :
        ℂ[X] →* Matrix (Fin 2) (Fin 2) R)) (∏ z ∈ s, (X - C z))) := by
      rw [map_prod]
      exact IsUnit.prod_iff.2 hall
    simp only [MonoidHom.coe_comp, Function.comp_apply, MonoidHom.coe_coe,
      Matrix.coe_detMonoidHom] at hu
    exact not_isUnit_zero (h ▸ hu)
  have hμ0 : μ ≠ 0 := by
    intro h
    rw [hs, mem_nthRootsFinset hN, h, zero_pow hN.ne'] at hμs
    exact zero_ne_one hμs
  have hμinv : μ⁻¹ ∈ s := by
    rw [hs, mem_nthRootsFinset hN] at hμs ⊢
    rw [inv_pow, hμs, inv_one]
  set P : Finset ℂ := {μ, μ⁻¹} with hP
  have hPs : P ⊆ s := by simp [hP, Finset.insert_subset_iff, hμs, hμinv]
  -- off the pair the factors are invertible, so the product over the pair vanishes
  have hout : ∀ z ∈ s \ P, IsUnit (lin z).det := by
    intro z hz
    simp only [Finset.mem_sdiff, hP, Finset.mem_insert, Finset.mem_singleton, not_or] at hz
    by_contra hzu
    have hne : (μ - z) * (z * μ - 1) ≠ 0 := by
      refine mul_ne_zero (sub_ne_zero.2 (Ne.symm hz.2.1)) fun h => hz.2.2 ?_
      field_simp
      linear_combination h
    have hd : algebraMap ℂ R ((μ - z) * (z * μ - 1)) =
        algebraMap ℂ R z * (lin μ).det + -algebraMap ℂ R μ * (lin z).det := by
      rw [hdet, hdet]; simp only [map_mul, map_sub, map_one]; ring
    refine (IsLocalRing.mem_maximalIdeal _).1 ?_ ((isUnit_iff_ne_zero.2 hne).map (algebraMap ℂ R))
    rw [hd]
    exact add_mem (Ideal.mul_mem_left _ _ ((IsLocalRing.mem_maximalIdeal _).2 hμ))
      (Ideal.mul_mem_left _ _ ((IsLocalRing.mem_maximalIdeal _).2 hzu))
  have hu : IsUnit (aeval M.1 (∏ z ∈ s \ P, (X - C z) : ℂ[X])) := by
    refine (Matrix.isUnit_iff_isUnit_det _).2 ?_
    show IsUnit ((Matrix.detMonoidHom.comp ((aeval M.1 : ℂ[X] →ₐ[ℂ] _) :
      ℂ[X] →* Matrix (Fin 2) (Fin 2) R)) _)
    rw [map_prod]
    exact IsUnit.prod_iff.2 hout
  have hpair : aeval M.1 (∏ z ∈ P, (X - C z) : ℂ[X]) = 0 := by
    rw [← Finset.prod_sdiff hPs, map_mul] at hzero
    exact hu.mul_right_eq_zero.1 hzero
  rcases eq_or_ne μ μ⁻¹ with heq | hne
  · refine ⟨2 * μ, ?_⟩
    rw [hP, ← heq, Finset.pair_eq_singleton, Finset.prod_singleton, map_sub, aeval_X, aeval_C,
      sub_eq_zero] at hpair
    simp [hpair, Matrix.trace_fin_two, Matrix.algebraMap_matrix_apply, two_mul]
  · refine ⟨μ + μ⁻¹, sub_eq_zero.1 ?_⟩
    have h : (M.1.trace - algebraMap ℂ R (μ + μ⁻¹)) • M.1 = 0 := by
      rw [hP, Finset.prod_pair hne] at hpair
      simp only [map_mul, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one, sub_mul,
        mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul,
        mul_self_eq_trace_smul_sub_one M.2, inv_mul_cancel₀ hμ0, one_smul] at hpair
      rw [sub_smul, map_add, add_smul, algebraMap_smul, algebraMap_smul]
      linear_combination (norm := module) hpair
    have h' := congrArg (· * (M⁻¹ : SL(2, R)).1) h
    simp only [smul_mul_assoc, ← SpecialLinearGroup.coe_mul, mul_inv_cancel,
      SpecialLinearGroup.coe_one, zero_mul] at h'
    simpa using congrFun (congrFun h' 0) 0

end Canon.CharacterVariety
