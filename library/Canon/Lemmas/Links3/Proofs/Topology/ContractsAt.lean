import Canon.Lemmas.StatementNotions.CompactSupport.PointLimit
import Canon.Published3.Topology.LocallyContractibleAt

/-!
# Contraction at a point is local contractibility at the point

## Main results

* `Published3.Links.contractsAt_iff_isLocallyStronglyContractibleAt`
-/

namespace Published3.Links

open Set

/-- A space contracts at a point exactly when it is locally strongly contractible at the point. -/
theorem contractsAt_iff_isLocallyStronglyContractibleAt {Y : Type} [TopologicalSpace Y] (y : Y) :
    StatementNotions.ContractsAt y ↔ IsLocallyStronglyContractibleAt y := by
  constructor
  · intro h U hU
    obtain ⟨V, hV, hyV, hVU, H, h0, h1, hy⟩ :=
      h (interior U) isOpen_interior (mem_interior_iff_mem_nhds.2 hU)
    exact ⟨V, hVU.trans interior_subset, hV.mem_nhds hyV, ⟨{
      toContinuousMap := (ContinuousMap.inclusion interior_subset).comp H
      map_zero_left := fun x => Subtype.ext (h0 x)
      map_one_left := fun x => Subtype.ext (h1 x)
      prop' := fun t x hx => Subtype.ext ((hy t x hx).trans hx.symm) }⟩⟩
  · intro h W hW hy
    obtain ⟨V, hVW, hV, ⟨F⟩⟩ := h W (hW.mem_nhds hy)
    exact ⟨interior V, isOpen_interior, mem_interior_iff_mem_nhds.2 hV,
      interior_subset.trans hVW,
      F.toContinuousMap.comp
        (.prodMap (.id _) (ContinuousMap.inclusion interior_subset)),
      fun x => congrArg Subtype.val (F.apply_zero _),
      fun x => congrArg Subtype.val (F.apply_one _),
      fun t x hx => (congrArg Subtype.val (F.eq_fst t hx)).trans hx⟩

end Published3.Links
