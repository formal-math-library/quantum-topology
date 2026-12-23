/-
The comodule of `O_q(SL_2)` whose coefficients are the squares of the generators, at `q ^ 2 = -1`.
-/
import Canon.Lemmas.Comodule.Dual
import Canon.QuantumGroup.OqSL

/-!
# The squares of the generators of `O_q(SL_2)`

When `q ^ 2 = -1` the squares of the generators of `O_q(SL_2)` are the coefficients of a comodule of
dimension `2`, the twist of the vector comodule by the quantum Frobenius homomorphism.

* `QuantumGroup.OqSL.isComatrix_sq`, `QuantumGroup.OqSL.squareComodule`.
-/

open scoped TensorProduct

namespace QuantumGroup.OqSL

variable {k : Type*} [Field k] {q : kˣ} (hq : (q : k) ^ 2 = -1)

include hq in
/-- When `q ^ 2 = -1` the squares of the generators of `O_q(SL_2)` are the coefficients of a
comodule. -/
theorem isComatrix_sq :
    FDComod.IsComatrix (k := k) fun i j : Fin 2 => (x i j : (OqSL k q 2).1) ^ 2 := by
  have h := isQMatrix_x (R := k) (q := q) (n := 2)
  refine ⟨fun i j => ?_, fun i j => ?_⟩
  · have hr := h.row i (show (0 : Fin 2) < 1 by decide)
    have hc := h.col (show (0 : Fin 2) < 1 by decide) j
    rw [Bialgebra.comul_pow, coalgebra_comul_x, Fin.sum_univ_two, Fin.sum_univ_two, sq, add_mul,
      mul_add, mul_add]
    simp only [Algebra.TensorProduct.tmul_mul_tmul, hr, hc, TensorProduct.smul_tmul_smul, ← sq, hq,
      neg_one_smul, Algebra.TensorProduct.tmul_pow]
    abel
  · rw [Bialgebra.counit_pow, coalgebra_counit_x]
    split_ifs <;> simp

/-- The comodule of `O_q(SL_2)` whose coefficients are the squares of the generators, when
`q ^ 2 = -1`. -/
noncomputable def squareComodule : FDComod k (OqSL k q 2).1 :=
  FDComod.ofMatrix _ (isComatrix_sq hq)

end QuantumGroup.OqSL
