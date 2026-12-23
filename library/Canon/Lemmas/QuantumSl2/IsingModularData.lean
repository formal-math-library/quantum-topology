import Canon.Lemmas.QuantumSl2.IsingClasses
import Canon.Lemmas.TensorCat.ModularRep
import Canon.TensorCat.ModularRep

/-!
# The S-matrix and the T-matrix of quantum `sl₂` at a sixteenth root of unity

The quotient category `QuantumSl2.FundamentalQuotient s` of quantum `sl₂`, for `q = s ^ 2` with
`q ^ 2` a primitive fourth root of unity, has three classes of simple objects.  In the order
of the unit object, the fundamental object and the third simple object its T-matrix
`TensorCat.twistMatrix` is `diag (1, s ^ 3, -1)`, of order sixteen, and its S-matrix
`TensorCat.dualSMatrix` has the rows `(1, d, 1)`, `(d, 0, -d)`, `(1, -d, 1)` with `d ^ 2 = 2`.

* `QuantumSl2.FundamentalQuotient.exists_twistMatrix_dualSMatrix_of_four`: the labelling and
  the two matrices.
* `QuantumSl2.FundamentalQuotient.orderOf_twistMatrix_of_four`: the T-matrix has order
  sixteen.
-/

namespace QuantumSl2

open CategoryTheory MonoidalCategory TensorCat Matrix

universe u

namespace FundamentalQuotient

variable {k : Type u} [Field k] [IsAlgClosed k] {s : kˣ}

/-- When `q ^ 2 = s ^ 4` is a primitive fourth root of unity, the classes of simple objects of
the quotient category of quantum `sl₂` are labelled by `Fin 3`, the label `0` being the class of
the unit object and the label `1` that of the fundamental object; in this labelling the
T-matrix is `diag (1, s ^ 3, -1)` and the S-matrix has the rows `(1, d, 1)`, `(d, 0, -d)`,
`(1, -d, 1)`, where `d = s ^ 2 + s ^ (-2)` satisfies `d ^ 2 = 2`. -/
theorem exists_twistMatrix_dualSMatrix_of_four
    [DecidableEq (SimpleClass (FundamentalQuotient s))] (hs : IsPrimitiveRoot ((s : k) ^ 4) 4) :
    ∃ d : k, d ^ 2 = 2 ∧ ∃ e : Fin 3 ≃ SimpleClass (FundamentalQuotient s),
      Nonempty ((e 0).out ≅ 𝟙_ (FundamentalQuotient s)) ∧
      Nonempty ((e 1).out ≅ fundamental s) ∧
      twistMatrix k (twist s) =
        (Matrix.diagonal ![1, (s : k) ^ 3, -1]).submatrix e.symm e.symm ∧
      dualSMatrix k (twist s) =
        (!![1, d, 1; d, 0, -d; 1, -d, 1]).submatrix e.symm e.symm := by
  obtain ⟨e, h0, h1, hT, hS⟩ := exists_simpleClass_equiv_of_four hs
  refine ⟨_, sq_add_inv_sq_of_four hs, e, h0, h1, ?_, ?_⟩
  · rw [Matrix.submatrix_diagonal_equiv]
    refine congrArg Matrix.diagonal (funext fun a => ?_)
    rw [Function.comp_apply, ← hT, Equiv.apply_symm_apply]
  · ext a b
    rw [dualSMatrix_apply, Matrix.submatrix_apply, ← hS, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]

/-- When `q ^ 2 = s ^ 4` is a primitive fourth root of unity, the T-matrix of the quotient
category of quantum `sl₂` has order sixteen. -/
theorem orderOf_twistMatrix_of_four [Fintype (SimpleClass (FundamentalQuotient s))]
    [DecidableEq (SimpleClass (FundamentalQuotient s))] (hs : IsPrimitiveRoot ((s : k) ^ 4) 4) :
    orderOf (twistMatrix k (twist s)) = 16 := by
  obtain ⟨e, -, -, hT, -⟩ := exists_simpleClass_equiv_of_four hs
  have h16 := isPrimitiveRoot_sixteen hs
  have h8 := pow_eight_eq_neg_one hs
  have key : ∀ n : ℕ, twistMatrix k (twist s) ^ n = 1 ↔ 16 ∣ n := by
    intro n
    rw [twistMatrix_pow_eq_one_iff, ← (h16.pow_of_coprime 3 (by norm_num)).pow_eq_one_iff_dvd]
    constructor
    · intro h
      have h1 := h (e 1)
      rwa [hT] at h1
    · intro h a
      obtain ⟨i, rfl⟩ := e.surjective a
      rw [hT]
      fin_cases i
      · exact one_pow n
      · exact h
      · have h24 : (s : k) ^ 24 = -1 := by
          rw [show 24 = 16 + 8 from rfl, pow_add, h16.pow_eq_one, one_mul, h8]
        change (-1 : k) ^ n = 1
        rw [← h24, ← pow_mul, show 24 * n = 3 * n * 8 by ring, pow_mul, pow_mul, h, one_pow]
  rw [orderOf_eq_iff (by norm_num)]
  exact ⟨(key 16).mpr dvd_rfl, fun m hm hm0 h => by
    have := Nat.le_of_dvd hm0 ((key m).mp h)
    omega⟩

end FundamentalQuotient

end QuantumSl2
