import Canon.Other.Proofs.HopfAlgebra.Clasp

/-!
# The clasp map through the Drinfeld map

The clasp element is the monodromy with the antipode on its first leg, so the clasp map is the
Drinfeld map after the antipode.

## Main results

* `Canon.claspMap_eq_drinfeldMap`
-/

noncomputable section

open scoped TensorProduct
open HopfAlgebra

namespace Canon

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H]

/-- The clasp map is the Drinfeld map after the antipode. -/
theorem claspMap_eq_drinfeldMap (R : H ⊗[k] H) (f : Module.Dual k H) :
    claspMap R f = drinfeldMap R (f ∘ₗ antipode k) := by
  simp [claspMap, claspElement, drinfeldMap, LinearMap.rTensor_comp]

end Canon

end
