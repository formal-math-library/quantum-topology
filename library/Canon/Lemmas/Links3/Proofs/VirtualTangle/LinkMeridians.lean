import Canon.Lemmas.Links3.Proofs.Virtual.VirtualCode
import Canon.Lemmas.Links3.Proofs.VirtualTangle.Diagram
import Canon.Other.Proofs.Lemmas.Knot.TwoBridge.KnotGroup
import Canon.Published3.VirtualTangle.WirtingerColouring

/-!
# Labellings of the codes of link diagrams by meridians

The code of a link diagram `Canon.UnorientedDiagram` is the code of a virtual tangle diagram without
ends.  A labelling of its slots by the elements of a group is a labelling by meridians exactly when
it is an official Wirtinger colouring of this tangle diagram.

## Main results

* `Published3.Links.LinkMeridians.isMeridianLabelling_iff`
-/

namespace Published3.Links.LinkMeridians

open VirtualStates VirtualTangleCode

variable {G : Type*} [Group G]

/-- **Labellings by meridians** are the official Wirtinger colourings, which have any elements `l`
at the closed curves without crossings. -/
theorem isMeridianLabelling_iff (U : Canon.UnorientedDiagram) (f : Fin U.numCrossings × Fin 4 → G)
    (l : Fin (ofCode (closedTangle U)).arcs.loops → G) :
    U.IsMeridianLabelling f ↔ (ofCode (closedTangle U)).IsWirtingerColouring
      (Sum.elim (Sum.elim Fin.elim0 fun x => f (x.1, x.2)) l) := by
  have hrule : ∀ v : Fin 4 → G, Canon.UnorientedVirtualTangleDiagram.MeridianRule v ↔
      WirtingerRelation 0 v := fun v => by
    refine and_congr inv_eq_iff_eq_inv.symm ?_
    rw [← inv_inj (a := v 2)]
    simp [mul_assoc]
  constructor
  · intro h
    refine ⟨?_, fun c => (hrule _).1 (h.rule c)⟩
    rintro (i | ⟨c, s⟩)
    · exact i.elim0
    · exact h.edge (c, s)
  · exact fun h => ⟨fun x => h.pair (.inr ⟨x.1, x.2⟩), fun c => (hrule _).2 (h.crossing c)⟩

end Published3.Links.LinkMeridians
