/-
The operators of the generators on the representations of the representation ring.
-/
import Canon.Lemmas.RepresentationRing.Generators
import Canon.RepresentationTheory.QuantumGroup.SlTwo.RepresentationRing.TensorProduct

/-!
# The operators of the generators on `V_n` and on tensor products

We compute the operators of `H`, `E` and `F` on the representation `V_n` of `U_h(sl₂)`, and that of
`H` on a tensor product.

## Main results

* `ComparisonTheorems.RepresentationRing.op_irrep`, `ComparisonTheorems.RepresentationRing.op_tensor_H`: the
  operators on `V_n` and on a tensor product.
-/

open PowerSeries TensorProduct QuantumSl2 QuantumSl2.UhRibbon SharedLemmasB.HadicSlTwo

noncomputable section

namespace ComparisonTheorems.RepresentationRing

/-- The operators of the generators on `V_n`. -/
theorem op_irrep (n : ℕ) (g : Generator) (x : Fin (n + 1) → ℚ⟦X⟧) :
    op (irrep n) g x = (repGen n (0, g)).mulVec x := by
  rw [← irrepMatrix_eq, ← TensorPower.lift_gen _ (evalSeries_irrepMatrix n)]
  rfl

/-- The operator of `H` on a tensor product. -/
theorem op_tensor_H (V W : FinRep) :
    op (tensor V W) .H = (op V .H).rTensor W + (op W .H).lTensor V := by
  have h1 : op (tensor V W) .H =
      Hadic.completionLift ℚ (Hadic.tensorEnd ℚ V W) (comul (gen 0 .H)) := rfl
  rw [h1, comul, TensorPower.lift_gen, comulGen, map_add, Hadic.tmul, Hadic.tmul,
    Hadic.completionLift_toCompletion, Hadic.completionLift_toCompletion]
  refine TensorProduct.ext' fun v w => ?_
  rw [LinearMap.add_apply, Hadic.tensorEnd_tmul_tmul, Hadic.tensorEnd_tmul_tmul, one_smul, one_smul]
  rfl

end ComparisonTheorems.RepresentationRing

end
