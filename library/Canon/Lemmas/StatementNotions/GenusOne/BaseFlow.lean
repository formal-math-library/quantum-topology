/-
The base locus of a lattice of rank one is stable under exponentials.
-/
import Canon.Lemmas.StatementNotions.GenusOne.BaseForms
import Mathlib.Algebra.Algebra.Rat
import Mathlib.RingTheory.Nilpotent.Exp

/-!
# Exponentials of vector fields and the base locus

The value of a polynomial along the flow of a nilpotent matrix is a polynomial in the time, whose
derivatives are the values of the derivatives along the linear vector field of the matrix.  The
fields that keep a lattice keep the equations of its base locus, so these vanish along the flow.

## Main results

* `StatementNotions.GenusOne.exp_mulVec_mem_baseLocus`
-/

noncomputable section

open IsLocalRing MvPolynomial
open scoped Matrix Nat

namespace StatementNotions.GenusOne

/-- A polynomial whose derivatives vanish at a point vanishes along the flow of a nilpotent matrix
through it. -/
theorem eval_exp_mulVec_eq_zero {k ι : Type*} [Field k] [CharZero k] [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι k} (hA : IsNilpotent A) {v : ι → k} {f : MvPolynomial ι k}
    (h : ∀ i : ℕ, eval v ((linearField A)^[i] f) = 0) : eval (IsNilpotent.exp A *ᵥ v) f = 0 := by
  obtain ⟨N, hN⟩ := hA
  let u (j : ι) : Polynomial k :=
    ∑ i ∈ Finset.range N, Polynomial.monomial i ((i ! : k)⁻¹ * (A ^ i *ᵥ v) j)
  have hu (j i) : (u j).coeff i = (i ! : k)⁻¹ * (A ^ i *ᵥ v) j := by
    simp only [u, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq',
      Finset.mem_range]
    split_ifs with hi
    · rfl
    · rw [pow_eq_zero_of_le (not_lt.1 hi) hN, Matrix.zero_mulVec, Pi.zero_apply, mul_zero]
  have hu' (j) : Polynomial.derivative (u j) = ∑ l, A j l • u l := by
    ext i
    have h1 : (A *ᵥ (A ^ i *ᵥ v)) j = ∑ l, A j l * (A ^ i *ᵥ v) l := rfl
    have h2 : (i + 1 : k) ≠ 0 := i.cast_add_one_ne_zero
    rw [Polynomial.coeff_derivative, hu, pow_succ', ← Matrix.mulVec_mulVec, h1,
      Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_smul, hu, smul_eq_mul, mul_left_comm (A j _), ← Finset.mul_sum]
    rw [Nat.factorial_succ]
    push_cast
    field_simp
  have hd (f) : Polynomial.derivative (aeval u f) = aeval u (linearField A f) := by
    induction f using MvPolynomial.induction_on with
    | C a => simp [linearField]
    | add f g hf hg => rw [map_add, map_add, hf, hg, map_add, map_add]
    | mul_X f j hf =>
      rw [map_mul, Polynomial.derivative_mul, hf, aeval_X, hu', Derivation.leibniz, linearField,
        mkDerivation_X]
      simp [mul_comm, add_comm]
  have he (c : k) (f) : (aeval u f).eval c = eval (fun j ↦ (u j).eval c) f :=
    (comp_aeval_apply u (Polynomial.aeval c) f).trans (by simp [aeval_eq_eval])
  have hi (i f) : Polynomial.derivative^[i] (aeval u f) = aeval u ((linearField A)^[i] f) := by
    induction i generalizing f with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply, hd, ih, Function.iterate_succ_apply]
  have hf : aeval u f = 0 := by
    ext i
    have h0 : (fun j ↦ (u j).eval 0) = v := by
      ext j
      simp [← Polynomial.coeff_zero_eq_eval_zero, hu]
    have h1 := he 0 ((linearField A)^[i] f)
    rw [← hi, h0, h, ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_iterate_derivative,
      zero_add, Nat.descFactorial_self, smul_eq_zero] at h1
    exact h1.resolve_left i.factorial_ne_zero
  have h1 : (fun j ↦ (u j).eval 1) = IsNilpotent.exp A *ᵥ v := by
    ext j
    rw [IsNilpotent.exp_eq_sum hN, Matrix.sum_mulVec, Finset.sum_apply, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.smul_mulVec, Pi.smul_apply, Rat.smul_def]
    simp
  rw [← h1, ← he, hf, Polynomial.eval_zero]

variable {R K k ι : Type*} [CommRing R] [IsLocalRing R] [Field K] [Algebra R K] [Field k]
  [Algebra k R] [Algebra k K] [IsScalarTower k R K] {x : ι → K} {D : Submodule R K}

/-- **The base locus is stable under exponentials** of the vector fields that keep the lattice. -/
theorem exp_mulVec_mem_baseLocus [CharZero k] [Fintype ι] [DecidableEq ι]
    (ξ : Derivation k K K) (hR : ∀ r : R, ∃ r' : R, ξ (algebraMap R K r) = algebraMap R K r')
    (hR' : ∀ r ∈ maximalIdeal R, ∃ r' ∈ maximalIdeal R,
      ξ (algebraMap R K r) = algebraMap R K r') {A : Matrix ι ι k} (hA : IsNilpotent A) {θ η : K}
    (hx : ∀ j, ξ (x j) = ∑ l, A j l • x l + θ * x j) (hD : ∀ d ∈ D, ξ d + η * d ∈ D) {v : ι → k}
    (hv : v ∈ baseLocus R k x D) : IsNilpotent.exp A *ᵥ v ∈ baseLocus R k x D := by
  intro n f hf hfx
  refine eval_exp_mulVec_eq_zero hA fun i ↦ ?_
  suffices h : ((linearField A)^[i] f).IsHomogeneous n ∧ aeval x ((linearField A)^[i] f) ∈
      traceForms R x D n ⊔ maximalIdeal R • Submodule.span R (Set.range x) ^ n from hv n _ h.1 h.2
  induction i with
  | zero => exact ⟨hf, hfx⟩
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨isHomogeneous_linearField A ih.1, aeval_linearField_mem ξ hR hR' hx hD ih.1 ih.2⟩

end StatementNotions.GenusOne

end
