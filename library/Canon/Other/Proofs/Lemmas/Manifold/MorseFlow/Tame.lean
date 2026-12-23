import Canon.Other.Proofs.Lemmas.Manifold.MorseDynamics.Skeleton
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.CollarChart

/-!
# Every middle surface is tame

The two graphs of a flow with one source and one sink are closed and disjoint, and the middle
surface is carried by the backward flow into every neighbourhood of the lower graph.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon.HeegaardFlow.MiddleSurface

variable {M : ClosedOrientedManifold 3} {H : HeegaardFlow M} (m : H.MiddleSurface)

/-- The facts about the graphs used for gluing hold for every middle surface. -/
theorem isTame : m.IsTame where
  isClosed_lowGraph := (LinearZeroFlow.isCompact_lowGraph H.hasBranchesToExtrema).isClosed
  isClosed_highGraph := (LinearZeroFlow.isCompact_highGraph H.hasBranchesToExtrema).isClosed
  disjoint := LinearZeroFlow.disjoint_lowGraph_highGraph H.hasBranchesToExtrema
  eventually_mem U hU hsub := by
    set C := m.collar '' (univ ×ˢ {0})
    have hC : IsCompact C := (isCompact_univ.prod isCompact_singleton).image
      m.isLocalDiffeomorph.contMDiff.continuous
    have hd : Disjoint C H.highGraph := disjoint_left.2 fun x ⟨z, _, e⟩ hx =>
      (m.range_eq ▸ ⟨z, e⟩ : x ∈ (H.lowGraph ∪ H.highGraph)ᶜ) (.inr hx)
    obtain ⟨T, hT⟩ :=
      LinearZeroFlow.exists_time_mapsTo_lowGraph H.hasBranchesToExtrema hU hsub hC hd
    refine eventually_atBot.2 ⟨-T, fun t ht p => ?_⟩
    have := hT (-t) (by linarith) (mem_image_of_mem m.collar (mk_mem_prod (mem_univ p) rfl))
    rwa [neg_neg, m.flow_collar, add_zero] at this

end Canon.HeegaardFlow.MiddleSurface
