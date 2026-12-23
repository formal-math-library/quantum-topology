import Canon.Lemmas.Port.CharacterVariety.HandlebodyDensity.Generators
import Canon.Lemmas.Port.CharacterVariety.HandlebodyDensity.Twist
import Canon.Lemmas.Port.Combinatorics.SurfaceWord.Standard
import Mathlib.GroupTheory.PresentedGroup

/-!
# The universal tuple of the standard surface group

A tuple satisfying the surface relation is the image of the loops and arcs of the standard surface
group under a representation.
-/

open Port.SurfaceWord

namespace Port.CharacterVariety.HandlebodyDensity

variable {g : ℕ}

/-- The representation of the surface group with the standard generators of a tuple satisfying
the relation. -/
noncomputable def representationOfTuple {G : Type*} [Group G] (P : Tuple G)
    (hP : P.Relation g) :
    PresentedGroup {orientableWord g} →* G :=
  PresentedGroup.toGroup (f := P.standard g) fun r hr => by
    rw [Set.mem_singleton_iff.1 hr, Tuple.lift_standard_orientableWord, hP, mul_inv_cancel]

end Port.CharacterVariety.HandlebodyDensity
