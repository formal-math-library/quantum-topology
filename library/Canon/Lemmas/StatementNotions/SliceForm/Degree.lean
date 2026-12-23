/-
The Killing form of a graded Lie algebra.
-/
import Canon.Lemmas.StatementNotions.SliceForm.Basic
import Mathlib.Algebra.Lie.Killing

/-!
# The Killing form and degrees

Elements of a graded Lie algebra whose degrees do not add up to zero are orthogonal for the Killing
form.  This is stated in a basis of homogeneous elements, over a commutative algebra.

## Main results

* `StatementNotions.repr_lie_baseChange`: the bracket in coordinates.
* `StatementNotions.killingForm_baseChange_eq_sum`: the Killing form in coordinates.
* `StatementNotions.IsGradedEigenbasis.killingForm_eq_zero`: the orthogonality.
* `StatementNotions.IsGradedEigenbasis.degree_of_repr_lie`: the degrees of a bracket.
-/

open LieAlgebra Module TensorProduct

namespace StatementNotions

section Coordinates

variable {k K L ι : Type*} [CommRing k] [CommRing K] [Algebra k K] [LieRing L] [LieAlgebra k L]
  [Fintype ι] (b : Basis ι k L) (x z : K ⊗[k] L)

/-- The coordinates of a bracket. -/
theorem repr_lie_baseChange (l : ι) : (b.baseChange K).repr ⁅x, z⁆ l = ∑ i, ∑ j,
    (b.baseChange K).repr x i * (b.baseChange K).repr z j *
      algebraMap k K (b.repr ⁅b i, b j⁆ l) := by
  conv_lhs => rw [← (b.baseChange K).sum_repr x, ← (b.baseChange K).sum_repr z]
  simp only [sum_lie, lie_sum, smul_lie, lie_smul, Basis.baseChange_apply,
    LieAlgebra.ExtendScalars.bracket_tmul, map_sum, map_smul, Finsupp.coe_finsetSum,
    Finset.sum_apply, Finsupp.smul_apply, Basis.baseChange_repr_tmul, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [smul_eq_mul, Algebra.smul_def, mul_one]
  ring

/-- The Killing form in coordinates. -/
theorem killingForm_baseChange_eq_sum : killingForm K (K ⊗[k] L) x z = ∑ i, ∑ j,
    (b.baseChange K).repr x i * (b.baseChange K).repr z j *
      algebraMap k K (killingForm k L (b i) (b j)) := by
  have := Module.Free.of_basis b
  have := Module.Finite.of_basis b
  conv_lhs => rw [← (b.baseChange K).sum_repr x, ← (b.baseChange K).sum_repr z]
  rw [show killingForm K (K ⊗[k] L) = (killingForm k L).baseChange K from
    LieModule.traceForm_baseChange k L L K]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Basis.baseChange_apply,
    Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [LinearMap.BilinForm.baseChange_tmul]
  simp only [smul_eq_mul, Algebra.smul_def, mul_one]
  ring

end Coordinates

namespace IsGradedEigenbasis

variable {k K L ι : Type*} [CommRing k] [CommRing K] [Algebra k K] [LieRing L] [LieAlgebra k L]
  {b : Basis ι k L} {d : ι → ℤ} {w : ι → k} {y : L} (hb : IsGradedEigenbasis b d w y)

include hb

variable [Fintype ι]

/-- The degrees of a bracket are the sums of the degrees. -/
theorem degree_of_repr_lie {x z : K ⊗[k] L} {l : ι} (h : (b.baseChange K).repr ⁅x, z⁆ l ≠ 0) :
    ∃ i j, (b.baseChange K).repr x i ≠ 0 ∧ (b.baseChange K).repr z j ≠ 0 ∧ d l = d i + d j := by
  rw [repr_lie_baseChange] at h
  obtain ⟨i, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨j, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨i, j, left_ne_zero_of_mul (left_ne_zero_of_mul h),
    right_ne_zero_of_mul (left_ne_zero_of_mul h),
    hb.degree_eq i j l fun h0 ↦ right_ne_zero_of_mul h (by rw [h0, map_zero])⟩

/-- Elements whose degrees do not add up to zero are orthogonal. -/
theorem killingForm_eq_zero {x z : K ⊗[k] L}
    (h : ∀ i j, (b.baseChange K).repr x i ≠ 0 → (b.baseChange K).repr z j ≠ 0 → d i + d j ≠ 0) :
    killingForm K (K ⊗[k] L) x z = 0 := by
  classical
  rw [killingForm_baseChange_eq_sum b]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by_contra fun hij ↦
    h i j (left_ne_zero_of_mul (left_ne_zero_of_mul hij))
      (right_ne_zero_of_mul (left_ne_zero_of_mul hij)) (by_contra fun hd ↦
        right_ne_zero_of_mul hij ?_)
  rw [killingForm_apply_apply, LinearMap.trace_eq_matrix_trace k b, Matrix.trace,
    Finset.sum_eq_zero, map_zero]
  intro l _
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, LinearMap.comp_apply, ad_apply, ad_apply,
    ← b.sum_repr ⁅b j, b l⁆, lie_sum, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun n _ ↦ by_contra fun h0 ↦ hd ?_
  rw [lie_smul, map_smul, Finsupp.smul_apply] at h0
  have h1 := hb.degree_eq j l n (left_ne_zero_of_smul h0)
  have h2 := hb.degree_eq i n l (right_ne_zero_of_smul h0)
  omega

end IsGradedEigenbasis

end StatementNotions
