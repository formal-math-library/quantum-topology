/-
Woronowicz's relations of the quantum group SU_q(2).
-/
import Canon.QuantumGroup.SUq

/-!
# The relations of `SU_q(2)`

For two elements `a`, `c` of a C*-algebra the matrix `!![a, -q c*; c, a*]` is unitary exactly when
`a*a + c*c = 1`, `a a* + q² c c* = 1`, `c*c = c c*`, `a c = q c a` and `a c* = q c* a`, and then
both elements have norm at most one.
-/

noncomputable section

open Matrix

namespace CompactMatrixQuantumGroup.SUq

variable {B : Type*} [CStarAlgebra B] (q : ℝ) (a c : B)

/-- The matrix of two elements is unitary exactly when they satisfy Woronowicz's relations. -/
theorem mem_unitary_iff_relations :
    !![a, -((q : ℂ) • star c); c, star a] ∈ unitary (Matrix (Fin 2) (Fin 2) B) ↔
      star a * a + star c * c = 1 ∧ a * star a + (q : ℂ) ^ 2 • (c * star c) = 1 ∧
        star c * c = c * star c ∧ a * c = (q : ℂ) • (c * a) ∧
        a * star c = (q : ℂ) • (star c * a) := by
  rw [Unitary.mem_iff, ← Matrix.ext_iff, ← Matrix.ext_iff]
  simp only [Fin.forall_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Matrix.one_apply_eq, ne_eq, one_ne_zero, zero_ne_one, not_false_eq_true,
    Matrix.one_apply_ne, star_star, star_neg, star_smul, RCLike.star_def, Complex.conj_ofReal,
    neg_mul, mul_neg, smul_neg, neg_neg, smul_mul_assoc, mul_smul_comm, smul_smul, ← sq]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, ⟨-, -⟩⟩, ⟨⟨h3, h4⟩, ⟨-, h5⟩⟩⟩
    have hn : star c * c = c * star c :=
      add_right_cancel ((add_comm _ _).trans (h1.trans h5.symm))
    have hac : a * c = (q : ℂ) • (c * a) := by
      have h := congrArg star h2
      simp only [star_add, star_neg, star_smul, star_mul, star_star, RCLike.star_def,
        Complex.conj_ofReal, star_zero] at h
      exact (neg_add_eq_zero.1 h).symm
    refine ⟨h1, ?_, hn, hac, ?_⟩
    · rw [← hn]; exact h3
    · exact add_neg_eq_zero.1 h4
  · rintro ⟨h1, h2, h3, h4, h5⟩
    have h4' : (q : ℂ) • (star a * star c) = star c * star a := by
      simpa using (congrArg star h4).symm
    have h5' : (q : ℂ) • (star a * c) = c * star a := by
      simpa using (congrArg star h5).symm
    refine ⟨⟨⟨h1, ?_⟩, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
    · rw [h4', neg_add_cancel]
    · rw [h4, neg_add_cancel]
    · rw [add_comm]; exact h2
    · rw [h3]; exact h2
    · rw [h5, add_neg_cancel]
    · rw [h5', add_neg_cancel]
    · rw [← h3, add_comm]; exact h1

end CompactMatrixQuantumGroup.SUq

end
