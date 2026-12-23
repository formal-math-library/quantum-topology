import Canon.Lemmas.TensorCat.VecG.ToricDouble
import Canon.Lemmas.TensorCat.ModularRep
import Canon.TensorCat.ModularRep

/-!
# The S-matrix and the T-matrix of the toric code as a quantum double

The toric code `TensorCat.VecG.ToricDouble` is the Drinfeld centre of the complex vector spaces
graded by the group with two elements.  In the labelling of its classes of simple objects by
`ℤ/2 × ℤ/2` its T-matrix `TensorCat.twistMatrix` is `diag (1, 1, 1, -1)`, of order two, and
its S-matrix `TensorCat.dualSMatrix` has the entries `(-1) ^ (s₁ t₂ + s₂ t₁)`.

* `TensorCat.VecG.exists_twistMatrix_dualSMatrix_toricDouble`: the labelling and the two
  matrices.
* `TensorCat.VecG.orderOf_twistMatrix_toricDouble`: the T-matrix has order two.
-/

open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

namespace TensorCat

namespace VecG

open CategoryTheory MonoidalCategory Matrix

/-- The classes of simple objects of the toric code, the Drinfeld centre of the complex vector
spaces graded by the group with two elements, are labelled by `ℤ/2 × ℤ/2`, the label `0` being
the class of the unit object and the tensor product adding the labels; in this labelling the
T-matrix is the diagonal matrix of the signs `(-1) ^ (t₁ t₂)` and the S-matrix has the entries
`(-1) ^ (s₁ t₂ + s₂ t₁)`. -/
theorem exists_twistMatrix_dualSMatrix_toricDouble [DecidableEq (SimpleClass ToricDouble)] :
    ∃ e : ZMod 2 × ZMod 2 ≃ SimpleClass ToricDouble,
      Nonempty ((e 0).out ≅ 𝟙_ ToricDouble) ∧
      (∀ s t, Nonempty ((e (s + t)).out ≅ (e s).out ⊗ (e t).out)) ∧
      twistMatrix ℂ (pivotalTwist ToricDouble pivotalIso pivotalIso_naturality) =
        (Matrix.diagonal fun t : ZMod 2 × ZMod 2 =>
          (-1 : ℂ) ^ (t.1.val * t.2.val)).submatrix e.symm e.symm ∧
      dualSMatrix ℂ (pivotalTwist ToricDouble pivotalIso pivotalIso_naturality) =
        (Matrix.of fun s t : ZMod 2 × ZMod 2 =>
          (-1 : ℂ) ^ (s.1.val * t.2.val + s.2.val * t.1.val)).submatrix e.symm e.symm := by
  obtain ⟨e, h0, hadd, hT, hS⟩ := exists_toricDouble_simpleClass_equiv
  refine ⟨e, h0, hadd, ?_, ?_⟩
  · rw [Matrix.submatrix_diagonal_equiv]
    refine congrArg Matrix.diagonal (funext fun a => ?_)
    rw [Function.comp_apply, ← hT, Equiv.apply_symm_apply]
  · ext a b
    rw [dualSMatrix_apply, Matrix.submatrix_apply, Matrix.of_apply, ← hS,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- The T-matrix of the toric code, the Drinfeld centre of the complex vector spaces graded by
the group with two elements, has order two. -/
theorem orderOf_twistMatrix_toricDouble [Fintype (SimpleClass ToricDouble)]
    [DecidableEq (SimpleClass ToricDouble)] :
    orderOf (twistMatrix ℂ (pivotalTwist ToricDouble pivotalIso pivotalIso_naturality)) = 2 := by
  obtain ⟨e, -, -, hT, -⟩ := exists_toricDouble_simpleClass_equiv
  refine orderOf_eq_prime ?_ ?_
  · rw [twistMatrix_pow_eq_one_iff]
    intro a
    obtain ⟨t, rfl⟩ := e.surjective a
    rw [hT, ← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  · intro h
    have h1 := (twistMatrix_pow_eq_one_iff ℂ (pivotalTwist ToricDouble
      pivotalIso pivotalIso_naturality) 1).mp
      (by rw [pow_one, h]) (e (1, 1))
    rw [hT, pow_one, show (1 : ZMod 2).val * (1 : ZMod 2).val = 1 by decide, pow_one] at h1
    norm_num at h1

end VecG

end TensorCat
