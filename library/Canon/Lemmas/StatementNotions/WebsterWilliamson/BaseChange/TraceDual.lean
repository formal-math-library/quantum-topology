import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Trace.Basic

/-!
# The trace dual basis

The multiplication by an element of a finite separable extension of fields has transposed matrices
in a basis and in its dual basis for the trace form.

## Main results

* `WebsterWilliamson.sum_mul_traceDual`: the sum of the products of the elements of a basis with the
  elements of its dual basis is one.
* `WebsterWilliamson.exists_matrix_smul_eq`: finitely many algebraic elements over a ring are
  simultaneous eigenvalues of integral matrices, up to a denominator.
-/

open Module Basis

namespace WebsterWilliamson

section

variable {K L ι : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
  [Algebra.IsSeparable K L] [Fintype ι] [DecidableEq ι] (b : Basis ι K L)

theorem repr_eq_trace (x : L) (j : ι) :
    b.repr x j = Algebra.trace K L (x * b.traceDual j) := by
  have := b.traceDual.traceDual_repr_apply x j
  rwa [traceDual_traceDual] at this

/-- The multiplication by `a` in a basis. -/
theorem sum_trace_smul (a : L) (l : ι) :
    ∑ j, Algebra.trace K L (a * b l * b.traceDual j) • b j = a * b l := by
  refine .trans (Finset.sum_congr rfl fun j _ ↦ ?_) (b.sum_repr (a * b l))
  rw [repr_eq_trace b]

/-- The multiplication by `a` in the dual basis is given by the transposed matrix. -/
theorem sum_trace_smul_traceDual (a : L) (j : ι) :
    ∑ l, Algebra.trace K L (a * b l * b.traceDual j) • b.traceDual l = a * b.traceDual j := by
  refine .trans (Finset.sum_congr rfl fun l _ ↦ ?_) (b.traceDual.sum_repr (a * b.traceDual j))
  rw [traceDual_repr_apply, Algebra.traceForm_apply, mul_right_comm]

theorem sum_mul_traceDual : ∑ j, b j * b.traceDual j = 1 := by
  refine sub_eq_zero.1 ((traceForm_nondegenerate K L).1 _ fun x ↦ ?_)
  rw [map_sub, LinearMap.sub_apply, Algebra.traceForm_apply, Algebra.traceForm_apply, one_mul,
    Finset.sum_mul, map_sum, sub_eq_zero, Algebra.trace_eq_matrix_trace b, Matrix.trace]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.diag_apply, Algebra.leftMulMatrix_eq_repr_mul, repr_eq_trace b, mul_comm, mul_assoc]

end

/-- Finitely many elements `a` of an algebraic extension of `R` have a common denominator `N` and
matrices `M` over `R` with a common left eigenvector `b` and a common right eigenvector `c` for the
eigenvalues `N a`, such that the product of `b` and `c` is one. -/
theorem exists_matrix_smul_eq (R : Type*) {A : Type*} [CommRing R] [Field A] [CharZero A]
    [Algebra R A] [FaithfulSMul R A] [Algebra.IsAlgebraic R A] (S : Finset A) :
    ∃ (n : ℕ) (N : R) (b c : Fin n → A), algebraMap R A N ≠ 0 ∧ ∑ j, b j * c j = 1 ∧
      ∀ a ∈ S, ∃ M : Fin n → Fin n → R, (∀ l, ∑ j, M j l • b j = N • (a * b l)) ∧
        ∀ j, ∑ l, M j l • c l = N • (a * c j) := by
  have := IsDomain.of_faithfulSMul R A
  let K := FractionRing R
  let : Algebra K A := FractionRing.liftAlgebra R A
  have : CharZero K := (algebraMap K A).charZero
  have : Algebra.IsAlgebraic K A :=
    IsFractionRing.comap_isAlgebraic_iff.1 ‹Algebra.IsAlgebraic R A›
  let L := IntermediateField.adjoin K (S : Set A)
  have : FiniteDimensional K L :=
    IntermediateField.finiteDimensional_adjoin fun x _ ↦ Algebra.IsIntegral.isIntegral x
  let b := Module.finBasis K L
  -- the common denominator of the matrices
  obtain ⟨N, hN⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors R)
    fun x : S × Fin (finrank K L) × Fin (finrank K L) ↦
      Algebra.trace K L (⟨x.1, IntermediateField.subset_adjoin K _ x.1.2⟩ * b x.2.2 *
        b.traceDual x.2.1)
  refine ⟨finrank K L, N, fun j ↦ b j, fun j ↦ b.traceDual j, ?_, ?_, fun a ha ↦ ?_⟩
  · exact (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective R A)).2
      (nonZeroDivisors.coe_ne_zero N)
  · have := congrArg L.val (sum_mul_traceDual b)
    rwa [map_sum, map_one] at this
  choose M hM using fun j l ↦ hN (⟨a, ha⟩, j, l)
  have h (j l) (x : A) : M j l • x = N.1 • Algebra.trace K L
      (⟨a, IntermediateField.subset_adjoin K _ ha⟩ * b l * b.traceDual j) • x := by
    rw [← algebraMap_smul K (M j l), hM, smul_assoc]
  refine ⟨M, fun l ↦ ?_, fun j ↦ ?_⟩
  · have := congrArg L.val (sum_trace_smul b ⟨a, IntermediateField.subset_adjoin K _ ha⟩ l)
    rw [map_sum] at this
    simp_rw [h, ← Finset.smul_sum]
    exact congrArg _ this
  · have := congrArg L.val
      (sum_trace_smul_traceDual b ⟨a, IntermediateField.subset_adjoin K _ ha⟩ j)
    rw [map_sum] at this
    simp_rw [h, ← Finset.smul_sum]
    exact congrArg _ this

end WebsterWilliamson
