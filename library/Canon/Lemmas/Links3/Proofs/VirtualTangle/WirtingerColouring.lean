import Canon.Lemmas.Links3.Proofs.VirtualTangle.Diagram
import Canon.Other.Proofs.Lemmas.Knot.Tangle.MeridianLabelling
import Canon.Published3.VirtualTangle.WirtingerColouring

/-!
# Labellings of tangle codes by meridians are Wirtinger colourings

## Main results

* `Published3.Links.VirtualTangleCode.meridianRule_iff`: the relations at a crossing.
* `Published3.Links.VirtualTangleCode.isMeridianLabelling_iff`: the labellings of a code.
-/

namespace Published3.Links.VirtualTangleCode

open Canon.UnorientedVirtualTangleDiagram

variable {b : ℕ} {G : Type*} [Group G]

/-- **The relations at a crossing** whose under strand runs through the slots `0` and `2`. -/
theorem meridianRule_iff {v : Fin 4 → G} : MeridianRule v ↔ WirtingerRelation 0 v := by
  have h : (v 1)⁻¹ * (v 0)⁻¹ * v 1 = ((v 1)⁻¹ * v 0 * v 1)⁻¹ := by group
  rw [MeridianRule, h]
  exact and_congr inv_eq_iff_eq_inv.symm inv_eq_iff_eq_inv.symm

/-- **The labellings of a code by meridians** are the Wirtinger colourings of its diagram, which
have any elements `l` at the closed curves without crossings. -/
theorem isMeridianLabelling_iff {D : Canon.UnorientedVirtualTangleDiagram b} {f : D.Place → G}
    (l : Fin (ofCode D).arcs.loops → G) : D.IsMeridianLabelling f ↔
      (ofCode D).IsWirtingerColouring (Sum.elim (f ∘ (slotEquiv D.numCrossings b).symm) l) := by
  have hs := (slotEquiv D.numCrossings b).symm_apply_apply
  refine ⟨fun h => ⟨fun x => (congrArg f (hs _)).trans (h.edge _),
    fun c => meridianRule_iff.1 (h.rule c)⟩,
    fun h => ⟨fun x => ?_, fun c => meridianRule_iff.2 (h.crossing c)⟩⟩
  have h := h.pair (slotEquiv D.numCrossings b x)
  rw [pair_slotEquiv] at h
  exact (congrArg f (hs _)).symm.trans (h.trans (congrArg (fun y => (f y)⁻¹) (hs x)))

end Published3.Links.VirtualTangleCode
