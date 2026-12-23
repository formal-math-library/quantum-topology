import Canon.Other.Proofs.Lemmas.Knot.GordonLuecke.Level.Crossing.ArcEnds
import Canon.Other.Proofs.Lemmas.Knot.GordonLuecke.Level.Swap

/-!
# Fibres and ends seen from the dual knot

The map of a surgery pair carries the part of a fibre of the heights outside the tube to that of
the inverse pair, component to component, and the ends of an arc trivial on the level of the knot
to those of one trivial on the dual level of the inverse pair.

## Main results

* `Canon.GordonLuecke.LevelWindow.isDualArcEnds_iff`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

namespace Canon.GordonLuecke

namespace SurgeryPair

variable {S : SurgeryPair}

/-- The heights of the inverse pair at an image are those at the point, exchanged. -/
theorem heights_symm_map {x : SphereThree} (hx : x ∉ coreCircle S.tube) :
    S.symm.heights (S.map x) = (S.heights x).swap :=
  Prod.ext rfl (congrArg (fun q : SphereThree => q.1 3) (S.invMap_map hx))

/-- The inverse map carries a component of the inverse pair back. -/
theorem invMap_mem_component {T : Set (ℝ × ℝ)} {x : SphereThree} {y : SphereThree}
    (hx : x ∈ S.outside)
    (hy : y ∈ connectedComponentIn (S.symm.outside ∩ S.symm.heights ⁻¹' (Prod.swap '' T))
      (S.map x)) :
    S.invMap y ∈ connectedComponentIn (S.outside ∩ S.heights ⁻¹' T) x := by
  set F := S.symm.outside ∩ S.symm.heights ⁻¹' (Prod.swap '' T)
  have hxF : S.map x ∈ F := by
    by_contra h
    rw [connectedComponentIn_eq_empty h] at hy
    exact hy
  have hc : ContinuousOn S.invMap (connectedComponentIn F (S.map x)) := fun z hz =>
    (S.contMDiffAt_invMap (S.symm.notMem_core_of_mem_outside
      (connectedComponentIn_subset F _ hz).1)).continuousAt.continuousWithinAt
  refine (isPreconnected_connectedComponentIn.image _ hc).subset_connectedComponentIn
    ⟨S.map x, mem_connectedComponentIn hxF, S.invMap_map (S.notMem_core_of_mem_outside hx)⟩ ?_
    (mem_image_of_mem _ hy)
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨hzo, r, hrT, hr⟩ := connectedComponentIn_subset F _ hz
  obtain ⟨w, hw, rfl⟩ := S.exists_map_eq (S.symm.notMem_core_of_mem_outside hzo)
  rw [heights_symm_map hw] at hr
  obtain rfl := Prod.swap_injective hr
  rw [S.invMap_map hw]
  exact ⟨(S.map_mem_outside_iff hw).1 hzo, hrT⟩

/-- A component free of tangencies is carried to one free of tangencies of the inverse pair. -/
theorem disjoint_component_symm {T : Set (ℝ × ℝ)} {x : SphereThree} (hx : x ∈ S.outside)
    (h : Disjoint (connectedComponentIn (S.outside ∩ S.heights ⁻¹' T) x) S.tangencies) :
    Disjoint (connectedComponentIn (S.symm.outside ∩ S.symm.heights ⁻¹' (Prod.swap '' T))
      (S.map x)) S.symm.tangencies := by
  refine disjoint_left.2 fun y hy hyt => ?_
  have hyc : y ∉ coreCircle S.dualTube := hyt.1
  refine disjoint_left.1 h (S.invMap_mem_component hx hy)
    (S.mem_tangencies_of_map_mem (S.invMap_notMem hyc) ?_)
  rwa [S.map_invMap hyc]

end SurgeryPair

namespace LevelWindow

variable {S : SurgeryPair} {W : LevelWindow S} {q : ℝ × ℝ} {x x' : SphereThree}

/-- The ends of an arc trivial on the level of the knot are carried to those of one trivial on the
dual level of the inverse pair. -/
theorem isDualArcEnds_iff :
    W.IsDualArcEnds q x x' ↔ x ∉ coreCircle S.tube ∧ x' ∉ coreCircle S.tube ∧
      W.symm.IsKnotArcEnds q.swap (S.map x) (S.map x') := by
  constructor
  · intro h
    obtain ⟨hx, hx', -, -⟩ := h.coreOf_eq
    have hc := S.notMem_core_of_mem_outside (S.isCompact_outside.isClosed.frontier_subset hx)
    have hc' := S.notMem_core_of_mem_outside (S.isCompact_outside.isClosed.frontier_subset hx')
    obtain ⟨ha, hb, D, hD, rfl, rfl⟩ := h
    exact ⟨hc, hc', S.map_notMem hc, S.map_notMem hc', hb, ha, D,
      (S.symm_map_image_zeros _).symm ▸ hD, S.invMap_map hc, S.invMap_map hc'⟩
  · rintro ⟨hc, hc', -, -, hb, ha, D, hD, e, e'⟩
    exact ⟨ha, hb, D, S.symm_map_image_zeros _ ▸ hD, (S.invMap_map hc).symm.trans e,
      (S.invMap_map hc').symm.trans e'⟩

/-- The ends of an arc trivial on the dual level are carried to those of one trivial on the
level of the knot of the inverse pair. -/
theorem isKnotArcEnds_iff :
    W.IsKnotArcEnds q x x' ↔ x ∉ coreCircle S.tube ∧ x' ∉ coreCircle S.tube ∧
      W.symm.IsDualArcEnds q.swap (S.map x) (S.map x') := by
  have key : ∀ f : SphereThree → ℝ,
      (coreCircle S.symm.tube)ᶜ ∩ {y | f (S.symm.map y) = 0} =
        S.map '' ((coreCircle S.tube)ᶜ ∩ {x | f x = 0}) := fun f => by
    refine Subset.antisymm (fun y hy => ⟨S.invMap y, ⟨S.invMap_notMem hy.1, hy.2⟩,
      S.map_invMap hy.1⟩) ?_
    rintro _ ⟨x, ⟨hx, hf⟩, rfl⟩
    refine ⟨S.map_notMem hx, ?_⟩
    show f (S.invMap (S.map x)) = 0
    rwa [S.invMap_map hx]
  constructor
  · rintro ⟨hx, hx', ha, hb, D, hD, e, e'⟩
    exact ⟨hx, hx', hb, ha, D, (key _).symm ▸ hD, e, e'⟩
  · rintro ⟨hx, hx', hb, ha, D, hD, e, e'⟩
    exact ⟨hx, hx', ha, hb, D, key _ ▸ hD, e, e'⟩

end LevelWindow

end Canon.GordonLuecke

end
