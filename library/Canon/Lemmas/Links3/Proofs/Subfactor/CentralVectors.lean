import Canon.Lemmas.Subfactor.CentralVectors
import Canon.Subfactor.CentralVectors

/-!
# Central vectors of the tensor powers of a subfactor

Some proofs about subfactors compute the central vectors `Subfactor.TensorPowerSucc.central N k` of
the tensor power `M ⊗_N ⋯ ⊗_N M` with `k + 1` factors, for a subalgebra `N` of a complex algebra
`M`. For a subfactor of finite index they are the official central vectors
`Subfactor.centralVectors`, which count the factors by a positive integer.
-/

namespace Published3.Links

open Subfactor

/-- For a subalgebra `N` of a complex algebra, the central vectors of the tensor power with `k`
factors are the same in both versions. -/
theorem centralVectors_agreement_of_subalgebra {M : Type*} [Ring M] [Algebra ℂ M]
    (N : Subalgebra ℂ M) (k : ℕ+) :
    TensorPower.centralVectors N k = TensorPowerSucc.central N k.natPred :=
  rfl

/-- **Central vectors.** For a subfactor `N ≤ M` of finite index, the official space `V_k` of
central vectors of the tensor power with `k` factors is the space that the proofs compute, for the
subalgebra `N` of the algebra `M`. -/
theorem centralVectors_agreement {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (N M : VonNeumannAlgebra H) (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor)
    (hNM : N ≤ M) (hfin : VonNeumannAlgebra.jonesIndex N M ≠ ⊤) (k : ℕ+) :
    centralVectors N M hN hM hNM hfin k =
      TensorPowerSucc.central (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) k.natPred :=
  rfl

end Published3.Links
