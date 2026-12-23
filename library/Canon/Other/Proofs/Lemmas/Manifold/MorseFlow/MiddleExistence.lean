import Canon.Other.Proofs.Lemmas.Manifold.Flow.Clock
import Canon.Other.Proofs.Lemmas.Manifold.MorseDynamics.Skeleton
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.MiddleSurface
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Regions
import Canon.Other.Proofs.Lemmas.Manifold.ProductFactorOrientation
import Canon.Other.Proofs.Lemmas.Manifold.StepTime
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Existence of the middle surface

Between the two graphs of a flow with branches to extrema there is a clock: with a smooth
function `g` equal to one near the lower and zero near the upper graph, the time of a point is
the limit of `T - ∫ g` over the orbit segment of times in `[-T, T]`. The zero set of the clock is
the middle surface.

## Main results

* `LinearZeroFlow.exists_flowClock`: the clock;
* `HeegaardFlow.nonempty_middleSurface`: the middle surface of a connected manifold.
-/

noncomputable section

open Set Filter Function Module
open scoped Manifold ContDiff Topology

namespace Canon

namespace LinearZeroFlow

variable {M : ClosedOrientedManifold 3} {H : LinearZeroFlow M} (hH : H.HasBranchesToExtrema)
include hH

/-- A clock between the two graphs. -/
theorem exists_flowClock :
    ∃ c : FlowClock (n := 2) H.flow H.field, c.domain = (H.lowGraph ∪ H.highGraph)ᶜ := by
  have hl := isCompact_lowGraph hH
  have hh := isCompact_highGraph hH
  obtain ⟨g, hg0, hg1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 3) (n := ⊤)
    hh.isClosed hl.isClosed (disjoint_lowGraph_highGraph hH).symm
  obtain ⟨U₀, hU₀, hhU, hUg0⟩ := mem_nhdsSet_iff_exists.1 hg0
  obtain ⟨U₁, hU₁, hlU, hUg1⟩ := mem_nhdsSet_iff_exists.1 hg1
  set D : Set M.carrier := (H.lowGraph ∪ H.highGraph)ᶜ
  have hDo : IsOpen D := (hl.union hh).isClosed.isOpen_compl
  have hDm : ∀ x ∈ D, ∀ t, H.flow t x ∈ D := fun x hx t h => hx <| h.imp
    (H.flow_mem_lowGraph_iff t).1 (H.flow_mem_highGraph_iff t).1
  obtain ⟨τ, hτ, hflow⟩ := H.isFlow.exists_time_of_step g.contMDiff hDo fun C hC hCD => by
    obtain ⟨R₁, hR₁⟩ := exists_time_mapsTo_lowGraph hH hU₁ hlU hC
      (disjoint_left.2 fun x hx h => hCD hx (Or.inr h))
    obtain ⟨R₀, hR₀⟩ := exists_time_mapsTo_highGraph hH hU₀ hhU hC
      (disjoint_left.2 fun x hx h => hCD hx (Or.inl h))
    exact ⟨max R₀ R₁, fun x hx u hu =>
      ⟨hUg0 (hR₀ u ((le_max_left _ _).trans hu) hx), hUg1 (hR₁ u ((le_max_right _ _).trans hu) hx)⟩⟩
  exact ⟨{ domain := D
           time := τ
           isFlow := H.isFlow
           isOpen_domain := hDo
           mapsTo := hDm
           contMDiffOn_time := hτ
           time_flow := hflow }, rfl⟩

/-- An orbit between the graphs crosses the frontier of an open set containing the lower graph
whose closure misses the upper one. -/
theorem exists_flow_mem_frontier {U : Set M.carrier} (hU : IsOpen U) (hlU : H.lowGraph ⊆ U)
    (hhU : Disjoint (closure U) H.highGraph) {x : M.carrier}
    (hx : x ∈ (H.lowGraph ∪ H.highGraph)ᶜ) : ∃ t, H.flow t x ∈ frontier U := by
  obtain ⟨R, hR⟩ := exists_time_mapsTo_lowGraph hH hU hlU isCompact_singleton
    (disjoint_singleton_left.2 fun h => hx (Or.inr h))
  obtain ⟨R', hR'⟩ := exists_time_mapsTo_highGraph hH isClosed_closure.isOpen_compl
    (fun y hy hy' => disjoint_left.1 hhU hy' hy) isCompact_singleton
    (disjoint_singleton_left.2 fun h => hx (Or.inl h))
  have hc : Continuous fun t => H.flow t x :=
    H.isFlow.continuous.comp (continuous_id.prodMk continuous_const)
  have hne : (fun t => H.flow t x) ⁻¹' U ≠ univ := fun h =>
    hR' R' le_rfl rfl (subset_closure (by simpa using h.ge (mem_univ R')))
  obtain ⟨t, ht⟩ := (nonempty_frontier_iff (s := (fun t => H.flow t x) ⁻¹' U)).2
    ⟨⟨-R, hR R le_rfl rfl⟩, hne⟩
  exact ⟨t, hc.frontier_preimage_subset U ht⟩

end LinearZeroFlow

namespace HeegaardFlow

variable {M : ClosedOrientedManifold 3}

/-- The middle surface exists in a connected manifold. -/
theorem nonempty_middleSurface (H : HeegaardFlow M) [ConnectedSpace M.carrier] :
    Nonempty H.MiddleSurface := by
  have hH := H.hasBranchesToExtrema
  obtain ⟨c, hc⟩ := LinearZeroFlow.exists_flowClock hH
  have hl := LinearZeroFlow.isCompact_lowGraph hH
  have hh := LinearZeroFlow.isCompact_highGraph hH
  obtain ⟨U, V, hU, hV, hlU, hhV, hd⟩ := SeparatedNhds.of_isCompact_isCompact hl hh
    (LinearZeroFlow.disjoint_lowGraph_highGraph hH)
  have hUV : Disjoint (closure U) H.highGraph := (hd.closure_left hV).mono_right hhV
  have hKd : frontier U ⊆ c.domain := by
    rw [hc]
    rintro x hx (h | h)
    · rw [hU.frontier_eq] at hx; exact hx.2 (hlU h)
    · exact disjoint_left.1 hUV (frontier_subset_closure hx) h
  have : CompactSpace c.Section := FlowClock.compactSpace_section isClosed_frontier.isCompact hKd
    fun x hx => LinearZeroFlow.exists_flow_mem_frontier hH hU hlU hUV (hc ▸ hx)
  set C : c.Section × ℝ → M.carrier := c.flowOut
  have hC : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ C :=
    FlowClock.isLocalDiffeomorph_flowOut
  have hbij : ∀ z, Bijective (differential ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) C z) := fun z =>
    bijective_differential (hC z) (by simp)
  set O := M.orientation.comap C (hC.contMDiff.of_le (by simp)) hbij
  obtain ⟨o, ho⟩ := ManifoldOrientation.exists_prod_eq ManifoldOrientation.real (0 : ℝ)
    (fun s t u => by
      rw [tangentCoordChange, tangentBundleCore_coordChange_model_space])
    (fun _ => rfl) O
  have hconn : ConnectedSpace c.Section := by
    rw [connectedSpace_iff_univ]
    have hD : IsConnected (range C) := by
      rw [FlowClock.range_flowOut, hc]
      exact LinearZeroFlow.isConnected_compl_lowGraph_union_highGraph hH
    have : IsConnected (univ : Set (c.Section × ℝ)) := by
      rw [← image_univ] at hD
      exact ⟨hD.nonempty.of_image, ((Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
        hC.contMDiff.continuous FlowClock.injective_flowOut
        hC.isLocalHomeomorph.isOpenMap).isInducing.isPreconnected_image).1 hD.isPreconnected⟩
    simpa using this.image Prod.fst continuous_fst.continuousOn
  let F : ClosedOrientedManifold 2 := { carrier := c.Section, orientation := o }
  exact ⟨{
    surface := F
    collar := C
    connectedSpace := hconn
    isLocalDiffeomorph := hC
    injective := FlowClock.injective_flowOut
    range_eq := FlowClock.range_flowOut.trans hc
    flow_collar := fun p s t => FlowClock.flow_flowOut p s t
    preservesOrientation := fun z => by
      have h := M.orientation.isOrientationPreserving_comap C (hC.contMDiff.of_le (by simp)) hbij z
      rw [show (M.orientation.comap C _ hbij).orient z = (o.prod ManifoldOrientation.real).orient z
        from congrArg (·.orient z) ho.symm, ManifoldOrientation.prod_orient] at h
      exact h }⟩

end HeegaardFlow

end Canon
