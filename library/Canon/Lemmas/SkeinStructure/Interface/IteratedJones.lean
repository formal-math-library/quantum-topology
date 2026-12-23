/-
The defining formulas of the iterated DAHA-Jones values.
-/
import Canon.DAHA.TypeA.IteratedJones

/-!
# Iterated DAHA-Jones values by their formulas

The cabling map is unfolded through this file alone.

## Main results

* `SkeinStructure.dahaCableMap_apply`.
-/

noncomputable section

namespace SkeinStructure

open DAHA.TypeA

variable {K : Type*} [Field K]

/-- The cabling map of a word at a polynomial. -/
theorem dahaCableMap_apply (n : ℕ) (r v : Kˣ) (g : FreeGroup (Fin 2)) (f : Laurent K n) :
    cableMap n r v g f = scaledRep n (r ^ 2) 1 v (tauWord n r v g (scaledOfLaurent f)) 1 :=
  rfl

end SkeinStructure

end
