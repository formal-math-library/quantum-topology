/-
The exchange operator and the antisymmetriser of the vector comodule of `O_q(SL_n)`.
-/
import Canon.Lemmas.KazhdanWenzl.WordComoduleHecke
import Canon.Published3.QuantumGroup.VectorComodule

/-!
# The exchange operator and the antisymmetriser of the vector comodule

The proofs define the exchange operator of `V ⊗ V`, for the vector comodule `V` of `O_q(SL_n)`,
through the representation of the Hecke algebra on words of length two. It is the rescaled
R-matrix, and so the antisymmetrisers agree too.

* `Published3.Links.VectorComodule.vectorExchange_agreement`: the exchange operators agree.
* `Published3.Links.VectorComodule.vectorAntisym_agreement`: the antisymmetrisers agree.
-/

namespace Published3.Links.VectorComodule

universe u

open scoped TensorProduct

open CategoryTheory MonoidalCategory QuantumGroup

variable {k : Type u} [Field k] (q : kˣ) (n : ℕ)

/-- The exchange operator that comes from the words of length two is the rescaled R-matrix. -/
theorem vectorExchange_agreement :
    OqSL.vectorExchange q n = Published3.VectorComodule.exchange q n :=
  FDComod.hom_ext <| VectorRMatrix.ext_two fun a b => by
    have hq : (q : k) * (q : k)⁻¹ = 1 := mul_inv_cancel₀ q.ne_zero
    refine (OqSL.toLinearMap_vectorExchange_single q n a b).trans ?_
    rw [VectorComodule.toLinearMap_exchange, LinearMap.smul_apply,
      VectorRMatrix.jimboRMatrix_single, HeckeAlgebraB.TensorRep.alpha,
      HeckeAlgebraB.TensorRep.beta, VectorRMatrix.diagCoeff, VectorRMatrix.flipCoeff,
      smul_add, smul_smul, smul_smul, Units.val_inv_eq_inv_val]
    rcases lt_trichotomy a b with h | rfl | h
    · simp [h.ne, h, h.not_gt]
    · simp [pow_two]
    · rw [if_neg h.ne', if_neg h.not_gt, if_neg h.ne', if_neg h.ne', if_pos h, if_neg h.ne']
      congr 2
      · linear_combination hq
      · ring

/-- The projections of `V ⊗ V` onto its antisymmetric part agree. -/
theorem vectorAntisym_agreement :
    OqSL.vectorAntisym q n = Published3.VectorComodule.antisymmetriser q n := by
  rw [OqSL.vectorAntisym, vectorExchange_agreement]
  rfl

end Published3.Links.VectorComodule
