import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.Graphs.Drawing
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.Graphs.LabelledRegions
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.Graphs.MonogonDisc
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.MinimalSphere.BoundaryCompression

/-!
# No region of a drawing has one corner

A region with one corner is a disc cut off by an arc which meets the tube only along that corner.
On the surgery sphere this is a trivial arc, which a good level does not have; on the level it is
a loop arc, a boundary compression of the trace, which a minimal reducing sphere does not have.

## Main results

* `Canon.PropertyR.SurgerySphere.GoodLevel.Drawing.exists_ne_sector_eq_mark`
* `Canon.PropertyR.SurgerySphere.GoodLevel.Drawing.exists_ne_sector_eq_point`
-/

noncomputable section

open Set Metric Function
open scoped Manifold

attribute [local instance] finrank_real_complex_fact'

namespace Canon.PropertyR

namespace SurgerySphere.GoodLevel.Drawing

variable {K : Knot} {S : SurgerySphere K} {L : S.GoodLevel} (D : L.Drawing)

/-- No region on the surgery sphere has one corner. -/
theorem exists_ne_sector_eq_mark [NeZero S.marks.card] [NeZero L.points.card]
    (c : GraphDart (ZMod S.marks.card) L.points.card) :
    ∃ e, e ≠ c ∧ D.markDraw.sector e = D.markDraw.sector c := by
  by_contra! huniq
  obtain ⟨g, hgc, hgi, hmem, hup⟩ := D.markDraw.exists_cutOffDisc (M := S.surgered.carrier)
    (fun v => ⟨(v, 0), D.base_markDraw _⟩) (fun e he => not_not.1 fun h => huniq e h he)
    (J := fun y => S.collar (y, 0))
    (fun a b h => congrArg Prod.fst (S.collar_isOpenEmbedding.injective h))
    (σ := S.newTube) D.mark D.markSide
    (fun x w _ hx => by
      obtain ⟨i, -, hi⟩ := D.marks_gaps.bijOn.surjOn ((S.newTube_mem_iff x w).1 hx)
      exact ⟨i, hi⟩)
    D.collar_markDraw
  refine L.no_trivialArc g ⟨hgc, hgi, hmem, fun z hz hpos => ?_⟩
  obtain ⟨t, ht, hgt⟩ := hup z hz hpos
  exact ⟨_, D.arc_mem_planar c.swap t ht, (L.side_eq_zero_iff _).2 ⟨_, rfl⟩,
    by rw [D.map_arc c.swap t ht, Prod.swap_swap, hgt]⟩

/-- For a minimal reducing sphere no region on the level has one corner. -/
theorem exists_ne_sector_eq_point [NeZero S.marks.card] [NeZero L.points.card] (hS : S.IsMinimal)
    (c : GraphDart (ZMod L.points.card) S.marks.card) :
    ∃ e, e ≠ c ∧ D.pointDraw.sector e = D.pointDraw.sector c := by
  by_contra! huniq
  obtain ⟨g, hgc, hgi, hmem, hup⟩ := D.pointDraw.exists_cutOffDisc (M := SphereThree)
    (fun v => ⟨(v, 0), D.base_pointDraw _⟩) (fun e he => not_not.1 fun h => huniq e h he)
    (J := fun y => L.collar (y, 0))
    (fun a b h => congrArg Prod.fst (L.collar_isOpenEmbedding.injective h))
    (σ := S.tube) D.knotPoint D.pointSide
    (fun x w hw hx => by
      obtain ⟨j, -, hj⟩ := D.points_gaps.bijOn.surjOn
        ((L.tube_mem_iff x w (by linarith)).1 ((L.side_eq_zero_iff _).2 hx))
      exact ⟨j, hj⟩)
    D.collar_pointDraw
  refine hS.not_isLoopArc L g ⟨hgc, hgi, hmem, fun z hz hpos => ?_⟩
  obtain ⟨t, ht, hgt⟩ := hup z hz hpos
  exact hgt ▸ D.arc_mem_planar c t ht

/-- For a minimal reducing sphere each region on the level has two corners. -/
theorem exists_ne_cornerRegion_eq_point [NeZero S.marks.card] [NeZero L.points.card]
    (hS : S.IsMinimal) (c : GraphDart (ZMod L.points.card) S.marks.card) :
    ∃ c', c' ≠ c ∧
      D.pointDraw.cornerRegion D.pointMap c' = D.pointDraw.cornerRegion D.pointMap c := by
  obtain ⟨e, hne, he⟩ := D.exists_ne_sector_eq_point hS (D.pointMap.after.symm c)
  exact ⟨D.pointMap.after e, fun h => hne (by rw [← h, Equiv.symm_apply_apply]),
    Subtype.ext ((D.pointDraw.cornerRegion_after e).trans he)⟩

end SurgerySphere.GoodLevel.Drawing

end Canon.PropertyR

end
