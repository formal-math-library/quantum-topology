import Canon.Lemmas.Links3.Proofs.QuantumGroup.CoordinateSL
import Canon.Other.Proofs.Lemmas.QuantumGroup.VectorComodule
import Canon.QuantumGroup.OqSL.VectorComodule

/-!
# The coaction of `O_q(SL_n)` on column vectors

The coaction `e j ↦ ∑ i, e i ⊗ x i j` on `kⁿ` is written for two presentations of the quantum
coordinate algebra.  The isomorphism of the presentations takes one coaction to the other.

## Main result

* `Published3.Links.VectorCoaction.vectorCoact_agreement`
-/

open scoped TensorProduct

namespace Published3.Links.VectorCoaction

universe u

variable {k : Type u} [Field k] (n : ℕ) (q : kˣ)

/-- **The coactions on column vectors agree** under the isomorphism of the two presentations of
`O_q(SL_n)` that matches the generators. -/
theorem vectorCoact_agreement :
    LinearMap.lTensor (Fin n → k) (CoordinateSL.equiv n q : Canon.CoordinateSL n q →ₗ[k] _) ∘ₗ
        Canon.CoordinateSL.vectorCoact n q =
      (QuantumGroup.OqSL.vectorComodule q n).coact := by
  refine (Pi.basisFun k (Fin n)).ext fun j => ?_
  rw [LinearMap.comp_apply, Canon.CoordinateSL.vectorCoact_basis, map_sum, Pi.basisFun_apply]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_)
    (QuantumGroup.OqSL.vectorCoact_single q n j).symm
  rw [LinearMap.lTensor_tmul, Pi.basisFun_apply]
  exact congrArg _ (CoordinateSL.equiv_gen n q i j)

end Published3.Links.VectorCoaction
