import Canon.Lemmas.Skein.CommutatorPresentation
import Canon.Skein.Torus.CyclicCommutator

/-!
# The deformed commutators in the free algebra and in any algebra

The old set `Skein.TorusProductToSum.commutatorRelations z` consists of the three deformed
commutators of the generators of the free algebra.  The official set
`Skein.cyclicCommutatorRelators z t` consists of those of any three elements `t` of an algebra.  So
the old set is the official one at the three generators, and every official set is the image of the
old one under the homomorphism that sends the generators to the three elements.

## Main results

* `SharedLemmas.commutatorRelations_eq_cyclicCommutatorRelators`: the old set is an official one.
* `SharedLemmas.cyclicCommutatorRelators_eq_image`: each official set comes from the old one.
-/

open Skein Skein.TorusProductToSum

namespace SharedLemmas

variable {R B : Type*} [CommRing R] [Ring B] [Algebra R B] (z : Rˣ)

/-- The old set of relators is the official one for the generators of the free algebra. -/
theorem commutatorRelations_eq_cyclicCommutatorRelators :
    commutatorRelations z = cyclicCommutatorRelators z (FreeAlgebra.ι R (X := Fin 3)) := by
  ext x
  simp [commutatorRelations_eq, cyclicCommutatorRelators, Fin.exists_fin_succ, eq_comm]

/-- A homomorphism carries the official relators of three elements to those of their images. -/
theorem image_cyclicCommutatorRelators {B' : Type*} [Ring B'] [Algebra R B'] (φ : B →ₐ[R] B')
    (t : Fin 3 → B) :
    φ '' cyclicCommutatorRelators z t = cyclicCommutatorRelators z (φ ∘ t) := by
  simp only [cyclicCommutatorRelators, ← Set.range_comp, Function.comp_def, map_sub, map_smul,
    map_mul]

/-- The official relators of three elements are the images of the old ones. -/
theorem cyclicCommutatorRelators_eq_image (t : Fin 3 → B) :
    cyclicCommutatorRelators z t = FreeAlgebra.lift R t '' commutatorRelations z := by
  rw [commutatorRelations_eq_cyclicCommutatorRelators, image_cyclicCommutatorRelators,
    FreeAlgebra.ι_comp_lift]

end SharedLemmas
