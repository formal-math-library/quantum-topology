import Canon.Lemmas.QuantumInvariant.TypeACabling.IdempotentModule
import Canon.Published3.QuantumGroup.VectorDynkinLabel

/-!
# Weights of the basis tensors of the powers of the vector representation

The proofs about type A number the basis vectors of the vector representation of `sl_{n+1}` from the
highest weight down, the classical series from the lowest weight up. The weight of a basis tensor is
the sum of the weights of its factors.

## Main results

* `vectorDynkinLabel_rev`: the labels of a basis vector.
* `wordWeight_eq`: the labels of a basis tensor.
-/

open ClassicalSeries Matrix

namespace Published3.Links.WordWeight

variable {n : ℕ}

/-- The **Dynkin labels** of the basis vector number `a`, counted from the highest weight down, are
the differences of neighbouring coordinates of the `a`-th unit vector. -/
theorem vectorDynkinLabel_rev (a : Fin (n + 1)) (i : Fin n) :
    vectorDynkinLabel A (n + 1) a.rev i =
      QuantumGroup.CartanDatum.typeAWeight n (Pi.single a 1) i := by
  have hw : A.vectorWeight (n + 1) a.rev = Pi.single a 1 := by
    funext l
    simp [vectorWeight, dim, Pi.single_apply, Fin.ext_iff]
  have hr : A.simpleRoot (n + 1) i = Pi.single i.castSucc 1 - Pi.single i.succ 1 := by
    funext l
    simp [simpleRoot, Pi.single_apply, Fin.ext_iff]
  change ((1 : ℕ) : ℤ) * (A.simpleRoot (n + 1) i ⬝ᵥ A.vectorWeight (n + 1) a.rev) /
    ((1 : ℕ) : ℤ) = _
  rw [hw, hr, sub_dotProduct, Nat.cast_one, one_mul, Int.ediv_one, single_one_dotProduct,
    single_one_dotProduct]
  rfl

/-- The weight of a **basis tensor** of a power of the vector representation of `sl_{n+1}` is the
sum of the weights of its factors. -/
theorem wordWeight_eq {m : ℕ} (g : Fin m → Fin (n + 1)) :
    QuantumInvariant.wordWeight g = ∑ j, vectorDynkinLabel A (n + 1) (g j).rev :=
  Finset.sum_congr rfl fun j _ => funext fun i => (vectorDynkinLabel_rev (g j) i).symm

end Published3.Links.WordWeight
