import Canon.Other.Proofs.Lemmas.Manifold.GraphSplitting.Model
import Canon.Other.Proofs.Lemmas.Manifold.MorseDynamics.BranchPush
import Canon.Other.Proofs.Lemmas.Manifold.MorseDynamics.Skeleton
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Regions
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.GraphConnected
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.GraphModels

/-!
# Two graph models that split a closed three-manifold

Disjoint models of the two graphs of a flow with branches to extrema are, in one of the two orders,
as the criterion for finiteness of the skein module needs: connected, the second of no larger genus,
and the flow moves compact sets off the first graph into the second thickening.

## Main results

* `exists_splitting`: the two models in the order of their genus;
* `exists_graphModels`: every connected closed three-manifold has two such models.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.GraphSplitting

variable {M : ClosedOrientedManifold 3} {H : LinearZeroFlow M}

/-- The flow at times proportional to a parameter moves a compact set into an open one through
injective immersions keeping an invariant set. -/
theorem exists_carry {G C U : Set M.carrier} (T : ℝ)
    (hG : ∀ t x, H.flow t x ∈ G ↔ x ∈ G) (hT : MapsTo (H.flow T) C U) :
    ∃ g : ℝ → M.carrier → M.carrier,
      ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun p : ℝ × M.carrier => g p.1 p.2) ∧
        (∀ s, Injective (g s)) ∧ (∀ s p, Injective (mfderiv (𝓡 3) (𝓡 3) (g s) p)) ∧ g 0 = id ∧
        (∀ s, g s '' G = G) ∧ g 1 '' C ⊆ U := by
  have hsm : ∀ t, ContMDiff (𝓡 3) (𝓡 3) ∞ (H.flow t) := fun t =>
    H.isFlow.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
  refine ⟨fun s => H.flow (s * T),
    H.isFlow.contMDiff.comp
      ((((contDiff_id.mul contDiff_const).contMDiff).comp contMDiff_fst).prodMk
      contMDiff_snd),
    fun s => (fun x y h => by simpa [H.isFlow.neg_apply] using congrArg (H.flow (-(s * T))) h),
    fun s p => ?_, funext fun x => by simp [H.isFlow.map_zero], fun s => ?_,
    by simpa using hT.image_subset⟩
  · refine (LeftInverse.injective (g := mfderiv (𝓡 3) (𝓡 3) (H.flow (-(s * T)))
      (H.flow (s * T) p)) fun v => ?_)
    have e : H.flow (-(s * T)) ∘ H.flow (s * T) = id :=
      funext fun x => H.isFlow.neg_apply _ x
    have := mfderiv_comp p ((hsm (-(s * T))).mdifferentiableAt (by simp))
      ((hsm (s * T)).mdifferentiableAt (by simp))
    rw [e, mfderiv_id] at this
    exact (DFunLike.congr_fun this v).symm
  · refine Subset.antisymm (image_subset_iff.2 fun x hx => (hG _ x).2 hx) fun x hx => ?_
    exact ⟨H.flow (-(s * T)) x, (hG _ x).2 hx, H.isFlow.apply_neg _ x⟩

/-- **The two models in the order of their genus.** -/
theorem exists_splitting [ConnectedSpace M.carrier] (hH : H.HasBranchesToExtrema)
    {o : ManifoldOrientation (𝓡 3) M.carrier} (Γl Γh : Skein.GraphModel o)
    (hl : Γl.spine = H.lowGraph) (hh : Γh.spine = H.highGraph)
    (hd : Disjoint Γl.closedRegion Γh.closedRegion) :
    ∃ Γ₁ Γ₂ : Skein.GraphModel o, Disjoint Γ₁.closedRegion Γ₂.closedRegion ∧
      Γ₁.IsConnectedGraph ∧ Γ₂.IsConnectedGraph ∧ Γ₂.genus ≤ Γ₁.genus ∧
      ∀ C, IsCompact C → Disjoint C Γ₁.spine → ∃ g : ℝ → M.carrier → M.carrier,
        ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun p : ℝ × M.carrier => g p.1 p.2) ∧
          (∀ s, Injective (g s)) ∧ (∀ s p, Injective (mfderiv (𝓡 3) (𝓡 3) (g s) p)) ∧ g 0 = id ∧
          (∀ s, g s '' Γ₁.spine = Γ₁.spine) ∧ g 1 '' C ⊆ Γ₂.region := by
  have cl : Γl.IsConnectedGraph :=
    Γl.isConnectedGraph_of_isConnected_spine (hl ▸ LinearZeroFlow.isConnected_lowGraph hH)
  have ch : Γh.IsConnectedGraph :=
    Γh.isConnectedGraph_of_isConnected_spine (hh ▸ LinearZeroFlow.isConnected_highGraph hH)
  rcases le_total Γh.genus Γl.genus with hg | hg
  · refine ⟨Γl, Γh, hd, cl, ch, hg, fun C hC hCd => ?_⟩
    obtain ⟨T, hT⟩ := LinearZeroFlow.exists_time_mapsTo_highGraph hH Γh.isOpen_region
      (hh ▸ Γh.spine_subset_region) hC (hl ▸ hCd)
    exact exists_carry T (hl.symm ▸ fun t x => H.flow_mem_lowGraph_iff t) (hT T le_rfl)
  · refine ⟨Γh, Γl, hd.symm, ch, cl, hg, fun C hC hCd => ?_⟩
    obtain ⟨T, hT⟩ := LinearZeroFlow.exists_time_mapsTo_lowGraph hH Γl.isOpen_region
      (hl ▸ Γl.spine_subset_region) hC (hh ▸ hCd)
    exact exists_carry (-T) (hh.symm ▸ fun t x => H.flow_mem_highGraph_iff t) (hT T le_rfl)

/-- A connected closed three-manifold has two graph models that split it. -/
theorem exists_graphModels (M : ClosedOrientedManifold 3) [ConnectedSpace M.carrier]
    (o : ManifoldOrientation (𝓡 3) M.carrier) :
    ∃ Γ₁ Γ₂ : Skein.GraphModel o, Disjoint Γ₁.closedRegion Γ₂.closedRegion ∧
      Γ₁.IsConnectedGraph ∧ Γ₂.IsConnectedGraph ∧ Γ₂.genus ≤ Γ₁.genus ∧
      ∀ C, IsCompact C → Disjoint C Γ₁.spine → ∃ g : ℝ → M.carrier → M.carrier,
        ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun p : ℝ × M.carrier => g p.1 p.2) ∧
          (∀ s, Injective (g s)) ∧ (∀ s p, Injective (mfderiv (𝓡 3) (𝓡 3) (g s) p)) ∧ g 0 = id ∧
          (∀ s, g s '' Γ₁.spine = Γ₁.spine) ∧ g 1 '' C ⊆ Γ₂.region := by
  obtain ⟨H₀, hH₀⟩ := exists_linearZeroFlow_hasBranchesToExtrema M
  obtain ⟨H, -, hH, hs, hs'⟩ := exists_isStraight hH₀
  obtain ⟨U, V, hU, hV, hlU, hhV, hUV⟩ := SeparatedNhds.of_isCompact_isCompact
    (LinearZeroFlow.isCompact_lowGraph hH) (LinearZeroFlow.isCompact_highGraph hH)
    (LinearZeroFlow.disjoint_lowGraph_highGraph hH)
  obtain ⟨Γl, hl, hlsub⟩ := exists_graphModel o hH hs hU hlU
  obtain ⟨Γh, hh, hhsub⟩ := exists_graphModel (M := M.reverse) o hH.reverse hs' hV
    (H.lowGraph_reverse.symm ▸ hhV)
  exact exists_splitting hH Γl Γh hl (hh.trans H.lowGraph_reverse) (hUV.mono hlsub hhsub)

end Canon.GraphSplitting

end
