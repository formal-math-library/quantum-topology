/-
The exchange operator of the vector comodule of `O_q(SL_n)` and Jimbo's R-matrix.
-/
import Canon.Lemmas.KazhdanWenzl.WordComoduleTower
import Canon.QuantumGroup.JimboRMatrix

/-!
# Jimbo's R-matrix on the square of the vector comodule

* `Published5.toLinearMap_vectorExchange`: the exchange operator on `V ⊗ V`, for the vector comodule
  `V` of `O_q(SL_n)`, is `q` times Jimbo's R-matrix.
-/

universe u

namespace Published5

open QuantumGroup QuantumGroup.OqSL

variable {k : Type u} [Field k] (q : kˣ) (n : ℕ)

/-- The exchange operator of `V ⊗ V` is `q` times Jimbo's R-matrix. -/
theorem toLinearMap_vectorExchange :
    FDComod.Hom.toLinearMap (vectorExchange q n) = (q : k) • jimboRMatrix q n := by
  refine ((Pi.basisFun k (Fin n)).tensorProduct (Pi.basisFun k (Fin n))).ext fun p => ?_
  have h1 : (q : k) * ((q⁻¹ : kˣ) : k) = 1 := by simp
  rw [LinearMap.smul_apply, jimboRMatrix, Module.Basis.constr_basis,
    Module.Basis.tensorProduct_apply, Pi.basisFun_apply, Pi.basisFun_apply]
  refine (toLinearMap_vectorExchange_single q n p.1 p.2).trans ?_
  rcases lt_trichotomy p.1 p.2 with h | h | h
  · rw [HeckeAlgebraB.TensorRep.alpha_of_lt _ _ h, HeckeAlgebraB.TensorRep.beta, if_neg h.ne,
      if_neg h.ne, if_neg h.not_gt, zero_smul, zero_add, add_zero]
  · rw [h, HeckeAlgebraB.TensorRep.alpha_self, HeckeAlgebraB.TensorRep.beta, if_pos rfl,
      if_pos rfl, zero_smul, add_zero, smul_smul, sq]
  · rw [HeckeAlgebraB.TensorRep.alpha, HeckeAlgebraB.TensorRep.beta, if_neg h.ne', if_neg h.ne',
      if_neg h.not_gt, if_neg h.ne', if_pos h, smul_add, smul_smul, mul_sub, h1, sq, add_comm]

end Published5
