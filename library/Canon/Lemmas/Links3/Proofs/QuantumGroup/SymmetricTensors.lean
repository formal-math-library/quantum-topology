import Canon.Lemmas.Links3.QuantumGroup.SymmetricTensors
import Canon.Lemmas.QuantumInvariant.TypeACabling.SymmetricWords

/-!
# The symmetry condition on functions of words and the q-symmetric tensors

A function on the words of length `k` in the letters `0, …, N - 1` is `q`-symmetric exactly when it
gives the coordinates of a `q`-symmetric tensor.
-/

namespace Published3.Links.QSymmetricWords

open WordCoordinates

variable {R : Type*} [CommRing R] {N k : ℕ}

/-- A function on words satisfies the symmetry condition for a unit `q` exactly when the tensor with
these coordinates is `q`-symmetric. -/
theorem isWordSymmetric_iff (q : Rˣ) (v : (Fin k → Fin N) → R) :
    QuantumInvariant.IsWordSymmetric (q : R) v ↔
      ∑ w, v w • PiTensorProduct.tprod R (fun j => (Pi.single (w j) 1 : Fin N → R)) ∈
        qSymmetricTensors q N k := by
  have hw : ∀ w, PiTensorProduct.tprod R (fun j => (Pi.single (w j) 1 : Fin N → R)) =
      wordBasis R N k w := fun w => by
    simp [wordBasis]
  rw [QSymmetric.mem_iff]
  simp only [hw, Module.Basis.repr_sum_self]
  rfl

end Published3.Links.QSymmetricWords
