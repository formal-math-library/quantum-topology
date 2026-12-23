import Canon.Lemmas.Port.Notions.Knot.Diagram.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Canon.Lemmas.Port.Knot.ProjectionComponents
import Canon.Lemmas.Port.Knot.Wirtinger.Group
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.Tactic.FinCases

/-!
# Dihedral representations of the Wirtinger group of a knot diagram

The generators of the Wirtinger group of a knot diagram are all conjugate. A homomorphism to a
dihedral group therefore sends all of them to reflections, and is then a Fox colouring, or all of
them to one rotation.
-/

noncomputable section

namespace Port.LinkDiagram

open DihedralGroup

variable {D : LinkDiagram} {G : Type*} [Group G] {g : Fin D.numCrossings × Fin 4 → G}

/-- A labelling is conjugate at the two ends of a passage through a crossing. -/
lemma IsWirtingerLabelling.isConj_opposite (hg : D.IsWirtingerLabelling g)
    (x : Fin D.numCrossings × Fin 4) : IsConj (g x) (g (D.opposite x)) := by
  obtain ⟨c, s⟩ := x
  have h02 : IsConj (g (c, 0)) (g (c, 2)) := by
    rw [hg.lower, isConj_iff]
    cases D.isPositive c
    · exact ⟨(g (c, 1))⁻¹, by simp⟩
    · exact ⟨g (c, 1), by simp⟩
  unfold UnorientedDiagram.opposite
  fin_cases s
  · exact h02
  · show IsConj (g (c, 1)) (g (c, 3))
    rw [hg.upper]
  · exact h02.symm
  · show IsConj (g (c, 3)) (g (c, 1))
    rw [hg.upper]

/-- The slots of a knot diagram with a crossing form one component, and it has no free circle. -/
lemma rel_of_isKnotDiagram (hD : D.IsKnotDiagram) (x y : Fin D.numCrossings × Fin 4) :
    D.numFreeCircles = 0 ∧ generatedSetoid D.edge D.opposite x y := by
  rw [UnorientedDiagram.IsKnotDiagram, UnorientedDiagram.numComponents,
    numClassesUnder_eq_card_quotient D.edge_injective D.opposite_involutive.injective] at hD
  have hpos : 0 < Nat.card (Quotient (generatedSetoid D.edge D.opposite)) :=
    have : Nonempty (Quotient (generatedSetoid D.edge D.opposite)) := ⟨Quotient.mk _ x⟩
    Nat.card_pos
  refine ⟨by omega, Quotient.exact ?_⟩
  exact ((Nat.card_eq_one_iff_unique.1 (by omega)).1).elim _ _

/-- All values of a labelling of a knot diagram are conjugate. -/
lemma IsWirtingerLabelling.isConj (hg : D.IsWirtingerLabelling g) (hD : D.IsKnotDiagram)
    (x y : Fin D.numCrossings × Fin 4) : IsConj (g x) (g y) := by
  induction (rel_of_isKnotDiagram hD x y).2 with
  | rel a b h =>
    rcases h with rfl | rfl
    · rw [hg.edge]
    · exact hg.isConj_opposite a
  | refl a => exact IsConj.refl _
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih ih' => exact ih.trans ih'

end Port.LinkDiagram
