/-
The coefficients of the vector representation of quantum `𝔰𝔩₂` as matrix coefficients.
-/
import Canon.Lemmas.QuantumGroup.RankOneVectorRep
import Canon.Published3.Hopf.MatrixCoefficient

/-!
# The coefficients of the vector representation of quantum `𝔰𝔩₂`

The linear forms `QuantumGroup.Uq.vectorCoeff` on the quantum group of `𝔰𝔩₂` are the official matrix
coefficients of its vector representation, at the standard basis and its dual.

## Main results

* `Published3.Links.VectorCoefficient.vectorCoeff_eq`
-/

namespace Published3.Links.VectorCoefficient

/-- The coefficient at a row `i` and a column `j` is the matrix coefficient of the `i`-th coordinate
and the `j`-th basis vector. -/
theorem vectorCoeff_eq (k : Type*) [Field k] (q : kˣ) (m : ℕ) (hq : (q : k) ^ (4 * (m + 1)) ≠ 1)
    (i j : Fin 2) :
    QuantumGroup.Uq.vectorCoeff k q m hq i j =
      matrixCoefficient
        ((Matrix.toLinAlgEquiv' : Matrix (Fin 2) (Fin 2) k ≃ₐ[k] _).toAlgHom.comp
          (QuantumGroup.Uq.vectorRep k q m hq))
        (LinearMap.proj i) (Pi.single j 1) :=
  LinearMap.ext fun u => by
    change _ = (Matrix.mulVec _ (Pi.single j 1)) i
    rw [Matrix.mulVec_single_one]
    rfl

end Published3.Links.VectorCoefficient
