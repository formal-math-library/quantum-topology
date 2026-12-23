import Canon.Lemmas.Links3.Proofs.QuantumGroup.SeriesOperators
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeightPairScalar

/-!
# Functions of two weights on a tensor product of weight representations

The operator `Canon.WeightRepresentation.pairWeightScalar` of a function of two weights is the
official one, for the decompositions of the two representations into their weight spaces.
-/

universe u v w

namespace Published3.Links.SeriesOperators

variable {I : Type w} {D : Canon.CartanDatum I} {X : Type v} [AddCommGroup X]
  {R : Canon.RootDatum D X} {S : Type u} [CommRing S] {q : Sˣ}
  (V W : Canon.WeightRepresentation R q)

/-- The operator that is the scalar `f μ ν` on the tensors of weights `μ` and `ν` is the official
operator of the function `f`. -/
theorem pairWeightScalar_eq_weightOperator [DecidableEq X] (f : X → X → S) :
    V.pairWeightScalar W f =
      weightOperator (isInternal_weightSpace V) (isInternal_weightSpace W) f :=
  V.ext_tensor W fun _ _ v hv w hw => by
    rw [V.pairWeightScalar_tmul W f hv hw, weightOperator_tmul _ _ _ ⟨v, hv⟩ ⟨w, hw⟩]

end Published3.Links.SeriesOperators
