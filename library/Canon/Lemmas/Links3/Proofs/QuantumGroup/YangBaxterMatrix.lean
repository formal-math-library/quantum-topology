import Canon.Lemmas.Hopf.FRT.QuantumEquation

/-!
# The quantum Yang–Baxter equation of a matrix

`Bialgebra.FRT.IsQYBE` is the equation for the entries of a matrix indexed by pairs, and the
published `IsQuantumYangBaxter` the equation for an endomorphism of `V ⊗ V`.  In the product of a
basis of `V` with itself they agree.

## Main results

* `Published3.Links.YangBaxterMatrix.isQYBE_iff_isQuantumYangBaxter`
-/

namespace Published3.Links.YangBaxterMatrix

open Module
open scoped TensorProduct

universe u

variable {k : Type u} [CommRing k] {ι : Type} [Fintype ι] [DecidableEq ι] {V : Type*}
  [AddCommGroup V] [Module k V]

/-- A matrix solves the equation in coordinates exactly when the endomorphism that it represents in
the product of a basis with itself is a solution. -/
theorem isQYBE_iff_isQuantumYangBaxter (b : Basis ι k V) (M : Matrix (ι × ι) (ι × ι) k) :
    Bialgebra.FRT.IsQYBE M ↔
      IsQuantumYangBaxter (Matrix.toLin (b.tensorProduct b) (b.tensorProduct b) M) :=
  ⟨fun h => h.isQuantumYangBaxter b, fun h => by
    simpa only [LinearMap.toMatrix_toLin] using Bialgebra.FRT.IsQYBE.of_isQuantumYangBaxter b h⟩

end Published3.Links.YangBaxterMatrix
