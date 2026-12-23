import Canon.Other.Proofs.QuantumGroup.CoordinateSL.Weight
import Canon.Published3.QuantumGroup.VectorDynkinLabel

/-!
# Weights of the coordinate vectors: two versions that agree

A proof in the library writes the weight `ε i` of the `i`-th basis vector of the vector
representation of `SL(n)` in fundamental weights. These coordinates are the official Dynkin labels,
which number the basis vectors from the lowest weight up.
-/

namespace Published3.Links.CoordinateWeight

open ClassicalSeries

/-- The two versions of the weights of the vector representation of `SL(n)`, in fundamental weights,
agree; the basis vectors are numbered in opposite orders. -/
theorem coordinateWeight_eq {n : ℕ} (i : Fin n) :
    Canon.CoordinateSL.coordinateWeight i = vectorDynkinLabel A n i.rev := by
  funext j
  have hj : (j : ℕ) < n - 1 := j.isLt
  have hw (l : Fin n) : A.vectorWeight n i.rev l = if l = i then 1 else 0 := by
    have h : ((Fin.rev (n := A.dim n) i.rev : Fin (A.dim n)) : ℕ) = i :=
      congrArg Fin.val (Fin.rev_rev i)
    simp [vectorWeight, h, Fin.ext_iff]
  have hr : A.simpleRoot n j i =
      (if (i : ℕ) = j then 1 else 0) - (if (i : ℕ) = j + 1 then 1 else 0) :=
    if_pos (by omega)
  change _ = 1 * (A.simpleRoot n j ⬝ᵥ A.vectorWeight n i.rev) / 1
  simp [dotProduct, hw, hr, Canon.CoordinateSL.coordinateWeight, eq_comm]

end Published3.Links.CoordinateWeight
