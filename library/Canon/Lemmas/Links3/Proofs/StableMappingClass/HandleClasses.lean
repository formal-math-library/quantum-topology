import Canon.Lemmas.StableMappingClass.Torelli.PushBasis
import Mathlib.LinearAlgebra.Finsupp.VectorSpace

/-!
# Homology classes of the handles

The class `b` of the handle `i`, which some proofs read off from the generator `b i` of the
fundamental group, is a member of the standard basis of the exponent vectors.

## Main results

* `Published3.Links.HandleClasses.classB_eq`: the class `b` of a handle.
-/

open Surface.Johnson StableMappingClass.Torelli

namespace Published3.Links.HandleClasses

variable {g : ℕ}

/-- **The class `b` of a handle** is a member of the standard basis. -/
theorem classB_eq (i : Fin g) : classB g i = Finsupp.basisSingleOne (R := ℤ) (Sum.inr i) := by
  rw [classB, handleB_coe, Finsupp.coe_basisSingleOne]
  exact expo_of _

/-- There is no class `b` beyond the genus. -/
theorem classB_of_le {i : ℕ} (h : g ≤ i) : classB g i = 0 := by
  rw [classB, handleB_of_le h, expo_one]

end Published3.Links.HandleClasses
