import Canon.Other.Proofs.HopfAlgebra.Factorizable
import Mathlib.RingTheory.HopfAlgebra.Basic

/-!
# The clasp element

The clasp element of a quasitriangular Hopf algebra is the monodromy `R₂₁ R` with the antipode on
its first leg; contracting functionals with that leg gives the clasp map.
-/

noncomputable section

open scoped TensorProduct

namespace Canon

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H]

/-- The clasp element `c = (S ⊗ id)(R₂₁ R)` of `R`.

-/
def claspElement (R : H ⊗[k] H) : H ⊗[k] H :=
  (HopfAlgebra.antipode k).rTensor H (monodromy R)

/-- The clasp map: the functional `f` goes to `(f ⊗ id)(c)`, for the clasp element `c`.
-/
def claspMap (R : H ⊗[k] H) : Module.Dual k H →ₗ[k] H :=
  (TensorProduct.lid k H).toLinearMap ∘ₗ
    LinearMap.applyₗ (claspElement R) ∘ₗ LinearMap.rTensorHom H

end Canon

end
