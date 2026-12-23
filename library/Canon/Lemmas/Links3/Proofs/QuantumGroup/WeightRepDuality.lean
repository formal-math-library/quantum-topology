import Canon.Lemmas.Links3.Proofs.QuantumGroup.WeightRepDual
import Canon.Other.Proofs.QuantumGroup.WeightRepresentation.Dual
import Canon.Published3.QuantumGroup.WeightRepDuality

/-!
# The dualities of weight representations in the proofs and officially

The evaluations and coevaluations of the two duals of a weight representation of the proofs are the
official ones: the same linear maps on the same modules.

## Main results

* `evaluation_ofCanon`, `leftEvaluation_ofCanon`: the evaluations.
* `exactPairing_ofCanon`, `leftExactPairing_ofCanon`: the dualities.
-/

noncomputable section

open CategoryTheory MonoidalCategory

universe u

namespace Published3.Links.WeightRepDuality

open Published3.QuantumGroup WeightRep

variable {I X : Type*} [AddCommGroup X] {D : Canon.CartanDatum I} {R : Canon.RootDatum D X}
  {S : Type u} [CommRing S] {q : Sˣ} (V : Canon.WeightRepresentation R q)

instance : Module.Free S (ofCanon V).V :=
  V.free

/-- **The evaluation** `V^* ⊗ V ⟶ 𝟙`. -/
theorem evaluation_ofCanon :
    (WeightRep.evaluation (ofCanon V)).1 = V.evaluation.toLinearMap :=
  rfl

/-- **The evaluation on the other side**, `V ⊗ *V ⟶ 𝟙`. -/
theorem leftEvaluation_ofCanon :
    (WeightRep.leftEvaluation (ofCanon V)).1 = V.leftEvaluation.toLinearMap :=
  rfl

/-- The canonical elements of `V ⊗ V^*` agree. -/
theorem comm_canonicalTensor :
    TensorProduct.comm S _ _ (canonicalTensor S V.space) = V.coevaluationTensor := by
  refine V.tensorDualEquiv.injective ?_
  rw [Canon.WeightRepresentation.coevaluationTensor, LinearEquiv.apply_symm_apply]
  exact (congrArg (dualTensorHom S V.space V.space) (TensorProduct.comm_comm ..)).trans
    dualTensorHom_canonicalTensor

/-- **The duality** of `V` and `V^*`. -/
theorem exactPairing_ofCanon :
    (WeightRep.exactPairing (ofCanon V)).evaluation'.1 = V.exactPairing.evaluation'.toLinearMap ∧
      (WeightRep.exactPairing (ofCanon V)).coevaluation'.1 =
        V.exactPairing.coevaluation'.toLinearMap :=
  ⟨rfl, congrArg (LinearMap.toSpanSingleton S _) (comm_canonicalTensor V)⟩

/-- **The duality on the other side**, of `*V` and `V`. -/
theorem leftExactPairing_ofCanon :
    (WeightRep.leftExactPairing (ofCanon V)).evaluation'.1 =
        V.leftExactPairing.evaluation'.toLinearMap ∧
      (WeightRep.leftExactPairing (ofCanon V)).coevaluation'.1 =
        V.leftExactPairing.coevaluation'.toLinearMap := by
  refine ⟨rfl, congrArg (LinearMap.toSpanSingleton S _) ?_⟩
  change canonicalTensor S V.space = TensorProduct.comm S _ _ V.coevaluationTensor
  rw [← comm_canonicalTensor, TensorProduct.comm_comm]

end Published3.Links.WeightRepDuality
