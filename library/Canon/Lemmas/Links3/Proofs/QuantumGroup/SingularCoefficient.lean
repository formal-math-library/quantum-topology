import Canon.Lemmas.Links3.Proofs.QuantumGroup.SimpleHighestWeight
import Canon.Lemmas.Links3.Proofs.QuantumGroup.WeightRepTensor
import Canon.Published3.QuantumGroup.SingularCoefficient

/-!
# The leading coefficients of singular vectors

The proofs identify the singular vectors of weight `l + μ` in a product `L ⊗ U`, for a simple
representation `L` of big highest weight `l`, with the vectors of weight `μ` in `U`.  The map is the
official leading coefficient.

## Main results

* `Published3.Links.SingularCoefficient.singularEquiv_apply`: the maps agree.
-/

namespace Published3.Links.SingularCoefficient

open Canon Canon.WeightRepresentation WeightRep SimpleHighestWeight
open Published3.QuantumGroup.WeightRep (highestWeightSpace singularCoefficient tensorObj)

universe u

variable {I : Type} {D : Canon.CartanDatum I} {k : Type u} [Field k] {q : kˣ}
  (L U : WeightRepresentation D.weightLattice q)

/-- The singular vectors of a product are those of the official product. -/
theorem singular_eq (ν : I → ℤ) :
    singular (L.tensor U) ν = (tensorObj (ofCanon L) (ofCanon U)).highestWeightSpace ν :=
  congrArg₂ (· ⊓ ·) (congrFun (tensorWeightSpace_eq L U) ν)
    (iInf_congr fun i => congrArg LinearMap.ker (tensorE_ofCanon L U i).symm)

variable {L U} {l : I → ℤ} {v : L.space} {φ : L.space →ₗ[k] k}

/-- **Leading coefficients.**  The isomorphism of the proofs from the singular vectors of `L ⊗ U` to
the vectors of `U` is the official leading coefficient. -/
theorem singularEquiv_apply (hD : D.IsFiniteType) (h : IsHighest L l v φ) (hU : IsBig U l)
    (μ : I → ℤ) (x : singular (L.tensor U) (l + μ)) : h.singularEquiv hD hU μ x =
      singularCoefficient (isHighestCoefficient hD h) (ofCanon U) μ
        ⟨(x : (L.tensor U).space), (singular_eq L U (l + μ)).le x.2⟩ :=
  rfl

end Published3.Links.SingularCoefficient
