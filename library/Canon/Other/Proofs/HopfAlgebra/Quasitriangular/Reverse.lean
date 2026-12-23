import Canon.Other.Proofs.HopfAlgebra.Quasitriangular

/-!
# The reverse of a universal R-matrix

A universal R-matrix `R` gives a second one, `R₂₁⁻¹`, whose category of modules has the inverse
braiding.
-/

open scoped TensorProduct

namespace Canon

variable {k H : Type*} [CommRing k] [Ring H] [Bialgebra k H] {R : H ⊗[k] H}

/-- The reverse `R₂₁⁻¹` of a universal R-matrix `R`, the flip of its inverse.


-/
noncomputable def IsUniversalRMatrix.reverseElement (hR : IsUniversalRMatrix R) : H ⊗[k] H :=
  tensorFlip k ((hR.isUnit.unit⁻¹ : (H ⊗[k] H)ˣ) : H ⊗[k] H)

end Canon
