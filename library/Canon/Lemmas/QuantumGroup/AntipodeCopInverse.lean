/-
The antipode of the opposite coproduct of the quantum group inverts the antipode.
-/
import Canon.Lemmas.QuantumGroup.HopfAlgebra
import Canon.QuantumGroup.AntipodeCop

/-!
# The two antipodes of `U_q(𝔤)` are inverse to each other

The Hopf algebra `U_q(𝔤)` of the library has the antipode `S` with `S E_i = -E_i K_i⁻¹`; the
antipode `Uq.antipodeCop` for the opposite coproduct has `S' E_i = -K_i⁻¹ E_i`.  This file proves
`S (S' x) = x`.
-/

namespace QuantumGroup

namespace Uq

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ]
variable {k : Type*} [Field k] {q : kˣ} {C : CartanDatum I} {R : LatticeDatum C Λ}

/-- The antipode for the opposite coproduct is the algebra map `Uq.antipodeOp` to the opposite
algebra, read in `U_q(𝔤)`. -/
theorem antipodeCop_apply (x : Uq k q R) :
    antipodeCop k q R x = (antipodeOp k q R x).unop :=
  rfl

/-- The antipode of `U_q(𝔤)` undoes the antipode for the opposite coproduct:
`S (S' x) = x`. -/
theorem antipode_antipodeCop (x : Uq k q R) :
    HopfAlgebra.antipode k (antipodeCop k q R x) = x := by
  have hmul : ∀ a b : Uq k q R, HopfAlgebra.antipode k (a * b) =
      HopfAlgebra.antipode k b * HopfAlgebra.antipode k a := fun a b => by
    rw [antipode_apply, antipode_apply, antipode_apply, map_mul, MulOpposite.unop_mul]
  have hmul' : ∀ a b : Uq k q R, antipodeCop k q R (a * b) =
      antipodeCop k q R b * antipodeCop k q R a := fun a b => by
    rw [antipodeCop_apply, antipodeCop_apply, antipodeCop_apply, map_mul, MulOpposite.unop_mul]
  induction x using induction_on with
  | algebraMap r =>
    rw [antipodeCop_apply, AlgHom.commutes, MulOpposite.algebraMap_apply, MulOpposite.unop_op,
      antipode_apply, AlgHom.commutes, MulOpposite.algebraMap_apply, MulOpposite.unop_op]
  | E i =>
    rw [antipodeCop_apply, antipodeOp_E, MulOpposite.unop_op, map_neg, hmul, antipode_apply,
      antipode_apply, antipode_E, antipode_K, MulOpposite.unop_op, MulOpposite.unop_op, neg_neg,
      neg_mul, neg_neg, mul_assoc, K_mul_K, neg_add_cancel, K_zero, mul_one]
  | F i =>
    rw [antipodeCop_apply, antipodeOp_F, MulOpposite.unop_op, map_neg, hmul, antipode_apply,
      antipode_apply, antipode_F, antipode_K, MulOpposite.unop_op, MulOpposite.unop_op,
      mul_neg, neg_neg, ← mul_assoc, K_mul_K, neg_add_cancel, K_zero, one_mul]
  | K μ =>
    rw [antipodeCop_apply, antipodeOp_K, MulOpposite.unop_op, antipode_apply, antipode_K,
      MulOpposite.unop_op, neg_neg]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | mul x y hx hy => rw [hmul', hmul, hx, hy]

end Uq

end QuantumGroup
