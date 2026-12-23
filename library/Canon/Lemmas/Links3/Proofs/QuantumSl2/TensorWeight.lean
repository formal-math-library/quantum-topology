import Canon.Lemmas.QuantumGroup.Sl2RMatrix.TensorPower
import Canon.Published3.QuantumSl2.TensorWeight
import Canon.QuantumSl2.Tensor

/-!
# Weights of tensors of basis vectors: two versions that agree

A proof in the library writes the weight of the tensor `v_{a 1} ⊗ ⋯ ⊗ v_{a m}` in the tensor power
`V_n^{⊗m}` of a Weyl module of quantum `sl₂` as the sum of the numbers `n - 2 a_l`.  This is the
official weight for `m` factors equal to `V_n`.
-/

namespace Published3.Links.TensorWeight

/-- The two versions of the weight of a tensor of basis vectors agree, for the tensor powers of a
Weyl module. -/
theorem weight_eq {k : Type*} [Field k] (q : kˣ) {m n : ℕ} (a : Fin m → Fin (n + 1)) :
    QuantumGroup.Sl2RMatrix.weight n m a = tensorWeight (fun _ => QuantumSl2.weylModule q n) a :=
  rfl

end Published3.Links.TensorWeight
