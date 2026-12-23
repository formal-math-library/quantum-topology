/-
Lifting maps through a map with finite fibres.
-/
import Mathlib.Topology.ExtendFrom
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.ContinuousMap.Basic

/-!
# Lifts through maps with finite fibres

Let `π : X → S` be a map with finite fibres from a compact space, one-to-one off the preimage of a
set `Z`.  A map into `S` that sends a dense set off `Z` lifts to `X` if each point has small
neighbourhoods that meet the dense set in connected sets: the lift over the dense set is unique,
and by connectedness it comes near one point of each fibre only.

## Main results

* `StatementNotions.StateSurfaceGuts.exists_lift_of_finite_fibres`
-/

open Set Filter Topology

namespace StatementNotions.StateSurfaceGuts

variable {X S K : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] [TopologicalSpace S]
  [T2Space S] [TopologicalSpace K]

/-- **Lifting through a map with finite fibres.** -/
theorem exists_lift_of_finite_fibres {π : X → S} (hπ : Continuous π)
    (hfin : ∀ y, (π ⁻¹' {y}).Finite) {Z : Set S} (hinj : InjOn π (π ⁻¹' Z)ᶜ) {Φ : K → S}
    (hΦ : Continuous Φ) {K₀ : Set K} (hd : Dense K₀) (hoff : ∀ x ∈ K₀, Φ x ∉ Z)
    (hran : ∀ x ∈ K₀, Φ x ∈ range π)
    (hcon : ∀ x, ∀ W ∈ 𝓝 x, ∃ V ∈ 𝓝 x, V ⊆ W ∧ IsPreconnected (V ∩ K₀)) :
    ∃ Λ : C(K, X), ∀ x, π (Λ x) = Φ x := by
  rcases isEmpty_or_nonempty K with hK | hK
  · exact ⟨⟨fun x => isEmptyElim x, continuous_of_const fun x => isEmptyElim x⟩,
      fun x => isEmptyElim x⟩
  have : Nonempty X := by
    obtain ⟨x, hx⟩ := hd.nonempty
    exact ⟨(hran x hx).choose⟩
  choose! f hf using hran
  have hne : ∀ x, (𝓝[K₀] x).NeBot := fun x => mem_closure_iff_nhdsWithin_neBot.1 (hd x)
  -- the limits of the lift over the dense set lie over the right points
  have hcl : ∀ x z, ClusterPt z (map f (𝓝[K₀] x)) → π z = Φ x := by
    intro x z hz
    have h1 : map π (map f (𝓝[K₀] x)) ≤ 𝓝 (Φ x) := by
      rw [map_map]
      refine Tendsto.congr' ?_ ((hΦ.tendsto x).mono_left nhdsWithin_le_nhds)
      filter_upwards [self_mem_nhdsWithin] with v hv
      exact (hf v hv).symm
    have h2 : ClusterPt (π z) (map π (map f (𝓝[K₀] x))) :=
      hz.map hπ.continuousAt tendsto_map
    exact eq_of_nhds_neBot (h2.mono h1)
  have hcont : ContinuousOn f K₀ := fun x hx => by
    refine le_nhds_of_unique_clusterPt fun z hz => ?_
    have h1 := hcl x z hz
    refine hinj (fun h => hoff x hx (h1 ▸ h)) (fun h => hoff x hx ?_) (h1.trans (hf x hx).symm)
    rw [← hf x hx]
    exact h
  have hlim : ∀ x, ∃ y, Tendsto f (𝓝[K₀] x) (𝓝 y) := by
    intro x
    obtain ⟨y, hy⟩ := exists_clusterPt_of_compactSpace (map f (𝓝[K₀] x))
    refine ⟨y, le_nhds_of_unique_clusterPt fun z hz => ?_⟩
    by_contra hzy
    -- separate the limit from the rest of the fibre
    obtain ⟨O₁, O₂, hO₁, hO₂, hy₁, hF₂, hO⟩ := SeparatedNhds.of_isCompact_isCompact
      (isCompact_singleton (x := y)) ((hfin (Φ x)).subset (sdiff_subset (t := {y}))).isCompact
      (disjoint_singleton_left.2 fun h => h.2 rfl)
    have hW : (π '' (O₁ ∪ O₂)ᶜ)ᶜ ∈ 𝓝 (Φ x) := by
      refine (hπ.isClosedMap _ (hO₁.union hO₂).isClosed_compl).isOpen_compl.mem_nhds ?_
      rintro ⟨v, hv, hvx⟩
      by_cases hvy : v = y
      · exact hv (Or.inl (hy₁ hvy))
      · exact hv (Or.inr (hF₂ ⟨hvx, hvy⟩))
    obtain ⟨V, hV, hVW, hVc⟩ := hcon x _ (hΦ.continuousAt.preimage_mem_nhds hW)
    have hsub : f '' (V ∩ K₀) ⊆ O₁ ∪ O₂ := by
      rintro _ ⟨v, hv, rfl⟩
      by_contra h
      exact hVW hv.1 ⟨f v, h, hf v hv.2⟩
    have hmem : f '' (V ∩ K₀) ∈ map f (𝓝[K₀] x) :=
      image_mem_map (inter_comm V K₀ ▸ inter_mem_nhdsWithin K₀ hV)
    have hno : ∀ (O O' : Set X) (v : X), Disjoint O O' → IsOpen O' → v ∈ O' →
        ClusterPt v (map f (𝓝[K₀] x)) → ¬ f '' (V ∩ K₀) ⊆ O := by
      intro O O' v hd hO' hv hvc hsub
      obtain ⟨w, hw', hw⟩ := clusterPt_iff_nonempty.1 hvc (hO'.mem_nhds hv) hmem
      exact disjoint_left.1 hd (hsub hw) hw'
    rcases (hVc.image f (hcont.mono inter_subset_right)).subset_or_subset hO₁ hO₂ hO hsub with h | h
    · exact hno O₁ O₂ z hO hO₂ (hF₂ ⟨hcl x z hz, hzy⟩) hz h
    · exact hno O₂ O₁ y hO.symm hO₁ (hy₁ rfl) hy h
  refine ⟨⟨extendFrom K₀ f, continuous_extendFrom hd hlim⟩, fun x => ?_⟩
  obtain ⟨y, hy⟩ := hlim x
  have := hne x
  rw [ContinuousMap.coe_mk, extendFrom_eq (hd x) hy]
  exact hcl x y (ClusterPt.of_le_nhds hy)

end StatementNotions.StateSurfaceGuts
