import Canon.Other.Proofs.Lemmas.CharacterVariety.HandlebodyDensity.Generators
import Canon.Other.Proofs.Lemmas.CharacterVariety.HandlebodyDensity.Twist
import Canon.Other.Proofs.Lemmas.Combinatorics.SurfaceWord.Standard
import Mathlib.GroupTheory.PresentedGroup

/-!
# The universal tuple of the standard surface group

A tuple satisfying the surface relation is the image of the loops and arcs of the standard surface
group under a representation.
-/

open Canon.SurfaceWord

namespace Canon.CharacterVariety.HandlebodyDensity

variable {g : ℕ}

/-- The loops and arcs as elements of the surface group. -/
def universalTuple (g : ℕ) :
    Tuple (PresentedGroup {orientableWord g}) :=
  ofStandard g PresentedGroup.of

lemma relation_universalTuple : (universalTuple g).Relation g := by
  refine relation_ofStandard ?_
  rw [show FreeGroup.lift (PresentedGroup.of (rels := {orientableWord g})) =
    PresentedGroup.mk {orientableWord g} from FreeGroup.ext_hom _ _ fun x => by
      rw [FreeGroup.lift_apply_of]; rfl]
  exact PresentedGroup.one_of_mem (Set.mem_singleton _)

/-- The representation of the surface group with the standard generators of a tuple satisfying
the relation. -/
noncomputable def representationOfTuple {G : Type*} [Group G] (P : Tuple G)
    (hP : P.Relation g) :
    PresentedGroup {orientableWord g} →* G :=
  PresentedGroup.toGroup (f := P.standard g) fun r hr => by
    rw [Set.mem_singleton_iff.1 hr, Tuple.lift_standard_orientableWord, hP, mul_inv_cancel]

/-- The universal tuple goes to the given one. -/
lemma universalTuple_map {G : Type*} [Group G] (P : Tuple G) (hP : P.Relation g) :
    (∀ i < g, ((universalTuple g).map (representationOfTuple P hP)).x i = P.x i) ∧
      ∀ i < g, ((universalTuple g).map (representationOfTuple P hP)).s i = P.s i := by
  have e : (universalTuple g).map (representationOfTuple P hP) = ofStandard g (P.standard g) := by
    rw [universalTuple, ofStandard_map]
    congr 1
    funext x
    exact PresentedGroup.toGroup.of _
  rw [e]
  exact ofStandard_standard g P

end Canon.CharacterVariety.HandlebodyDensity
