import Canon.Other.Proofs.Lemmas.Knot.GordonLuecke.Graphs.Drawing
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.Graphs.LabelledRegions
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.Graphs.MonogonDisc

/-!
# Good levels have no face with one corner

A face with one corner in either drawing is a disc cut off from its sphere by an arc of
intersection, meeting the tube only along that corner, so the arc is trivial.

## Main results

* `Canon.GordonLuecke.SurgeryPair.GoodLevels.Drawing.exists_ne_cornerRegion_eq_dual`
* `Canon.GordonLuecke.SurgeryPair.GoodLevels.Drawing.exists_ne_cornerRegion_eq_knot`
-/

noncomputable section

open Set Metric Function
open scoped Manifold

attribute [local instance] finrank_real_complex_fact'

namespace Canon.GordonLuecke

open PropertyR (SphereGraph mirror)

/-- A drawing on a level without trivial arcs, with the meridian discs of radius one half as its
vertices, has no region with one corner. -/
theorem SphereLevel.exists_ne_sector_eq {f : Circle × ℂ → SphereThree} (L : SphereLevel f)
    {V D : Type*} [Finite V] [Finite D] (G : SphereGraph V D) (centre : V → Circle) (side : V → Bool)
    (hcentre : ∀ z ∈ L.points, ∃ v, centre v = z) (hbase : Surjective G.base)
    (hchart : ∀ v, ∀ w ∈ ball (0 : ℂ) 2,
      L.collar (G.chart v (mirror (side v) w), 0) = f (centre v, w / 2))
    {A : Set SphereThree} (harc : ∀ d, ∀ t ∈ Icc (0 : ℝ) 1, L.collar (G.arc d t, 0) ∈ A)
    (hno : ∀ D, ¬ L.IsTrivialArc A D) (c : D) : ∃ e, e ≠ c ∧ G.sector e = G.sector c := by
  classical
  by_contra! huniq
  obtain ⟨g, hgc, hgi, hmem, hup⟩ := G.exists_cutOffDisc hbase
    (fun e he => not_not.1 fun h => huniq e h he) (J := fun y => L.collar (y, 0))
    (fun a b h => congrArg Prod.fst (L.collar_isOpenEmbedding.injective h)) (σ := f) centre side
    (fun x w hw hx => hcentre x
      ((L.tube_mem_iff x w (by linarith)).1 ((L.side_eq_zero_iff _).2 hx)))
    hchart
  refine hno (fun z => L.collar (g z, 0))
    ⟨L.collar_isOpenEmbedding.continuous.comp_continuousOn (hgc.prodMk continuousOn_const),
      fun a ha b hb h => hgi ha hb (congrArg Prod.fst (L.collar_isOpenEmbedding.injective h)),
      fun z _ => (L.side_eq_zero_iff _).2 ⟨g z, rfl⟩, hmem, fun z hz hpos => ?_⟩
  obtain ⟨t, ht, hgt⟩ := hup z hz hpos
  exact hgt ▸ harc c t ht

namespace SurgeryPair.GoodLevels.Drawing

variable {S : SurgeryPair} {L : S.GoodLevels} (D : L.Drawing)

/-- Each face on the level of the dual knot has two corners. -/
theorem exists_ne_cornerRegion_eq_dual
    (c : GraphDart (ZMod L.dualLevel.points.card) (S.framing.natAbs * L.level.points.card)) :
    ∃ c', c' ≠ c ∧ D.dualDraw.cornerRegion D.dualMap c' = D.dualDraw.cornerRegion D.dualMap c := by
  obtain ⟨e, hne, he⟩ := L.dualLevel.exists_ne_sector_eq D.dualDraw
    (fun i => Circle.exp (D.dualAngle i.val)) D.dualSide
    (fun z hz => by
      obtain ⟨j, rfl⟩ := D.dual_lift.range_exp.symm.subset hz
      exact ⟨j, D.dual_lift.exp_eq_iff.2 (by simp)⟩)
    (fun v => ⟨(v, 0), D.base_dualDraw _⟩) D.collar_dualDraw
    (A := S.map '' ((coreCircle S.tube)ᶜ ∩ {x | L.level.side x = 0}))
    (fun d t ht => ⟨_, ⟨D.arc_notMem (D.pair d) t ht, (L.level.side_eq_zero_iff _).2 ⟨_, rfl⟩⟩,
      D.map_arc d t ht⟩)
    L.no_dual_trivialArc (D.dualMap.after.symm c)
  exact ⟨D.dualMap.after e, fun h => hne (by rw [← h, Equiv.symm_apply_apply]),
    Subtype.ext ((D.dualDraw.cornerRegion_after e).trans he)⟩

/-- Each face on the level of the knot has two corners. -/
theorem exists_ne_cornerRegion_eq_knot
    (c : GraphDart (ZMod L.level.points.card) (S.framing.natAbs * L.dualLevel.points.card)) :
    ∃ c', c' ≠ c ∧ D.knotDraw.cornerRegion D.knotMap c' = D.knotDraw.cornerRegion D.knotMap c := by
  obtain ⟨e, hne, he⟩ := L.level.exists_ne_sector_eq D.knotDraw
    (fun l => Circle.exp (D.knotAngle l.val)) D.knotSide
    (fun z hz => by
      obtain ⟨j, rfl⟩ := D.knot_lift.range_exp.symm.subset hz
      exact ⟨j, D.knot_lift.exp_eq_iff.2 (by simp)⟩)
    (fun v => ⟨(v, 0), D.base_knotDraw _⟩) D.collar_knotDraw
    (A := (coreCircle S.tube)ᶜ ∩ {x | L.dualLevel.side (S.map x) = 0})
    (fun d t ht => ⟨D.arc_notMem d t ht, by
      obtain ⟨d, rfl⟩ := D.pair.surjective d
      exact (L.dualLevel.side_eq_zero_iff _).2 ⟨_, (D.map_arc d t ht).symm⟩⟩)
    L.no_trivialArc (D.knotMap.after.symm c)
  exact ⟨D.knotMap.after e, fun h => hne (by rw [← h, Equiv.symm_apply_apply]),
    Subtype.ext ((D.knotDraw.cornerRegion_after e).trans he)⟩

end SurgeryPair.GoodLevels.Drawing

end Canon.GordonLuecke

end
