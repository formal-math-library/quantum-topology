import Canon.Other.Proofs.Lemmas.Manifold.Handlebody.Boundary
import Canon.Other.Proofs.Lemmas.Manifold.HeegaardSplittingManifold
import Canon.Other.Proofs.Lemmas.Topology.LocallySimplePairExtension
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Convex

/-!
# The fundamental group of a space with a Heegaard splitting

Homomorphisms on the fundamental groups of the two handlebodies that agree on that of the surface
extend to the space.

## Main results

* `Canon.IsHeegaardSplitting.isPathConnected_inter`
* `Canon.IsHeegaardSplitting.exists_hom`
-/

noncomputable section

open Set Filter Topology

namespace Canon

/-- A connected set with path-connected small neighbourhoods of its points is path-connected. -/
theorem isPathConnected_of_isConnected_of_local {X : Type*} [TopologicalSpace X] {S : Set X}
    (hS : IsConnected S)
    (h : ∀ y ∈ S, ∃ N : Set X, IsOpen N ∧ y ∈ N ∧ IsPathConnected (N ∩ S)) :
    IsPathConnected S := by
  refine isPathConnected_iff.2 ⟨hS.nonempty, fun a ha b hb => ?_⟩
  refine hS.isPreconnected.induction₂ (fun a b => JoinedIn S a b) (fun y hy => ?_)
    (fun _ _ _ _ _ _ => JoinedIn.trans) (fun _ _ _ _ => JoinedIn.symm) ha hb
  obtain ⟨N, hN, hyN, hc⟩ := h y hy
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hN.mem_nhds hyN), self_mem_nhdsWithin] with z hz hzS
  exact (hc.joinedIn y ⟨hyN, hy⟩ z ⟨hz, hzS⟩).mono inter_subset_right

/-- The image of a convex set under the inverse of a chart is simply connected. -/
theorem simplyConnectedSpace_symm_image {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (Φ : OpenPartialHomeomorph X E) {S : Set E} (hS : Convex ℝ S)
    (hne : S.Nonempty) (hsub : S ⊆ Φ.target) : SimplyConnectedSpace ↥(Φ.symm '' S) := by
  have := hS.contractibleSpace hne
  have := (Φ.symm.homeomorphOfImageSubsetSource hsub rfl).symm.contractibleSpace
  exact inferInstance

variable {M : Type*} [TopologicalSpace M] {g : ℕ} {U V : Set M}

namespace IsHeegaardSplitting

/-- Small neighbourhoods meet each handlebody and the surface in discs or not at all. -/
theorem exists_simple_nhds [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    (h : IsHeegaardSplitting g U V) (y : M) (O : Set M) (hO : O ∈ 𝓝 y) :
    ∃ N : Set M, IsOpen N ∧ y ∈ N ∧ N ⊆ O ∧
      (y ∈ U → SimplyConnectedSpace ↥(N ∩ U)) ∧ (y ∉ U → Disjoint N U) ∧
      (y ∈ V → SimplyConnectedSpace ↥(N ∩ V)) ∧ (y ∉ V → Disjoint N V) ∧
      (y ∈ U ∩ V → IsPathConnected (N ∩ (U ∩ V))) := by
  by_cases hUV : y ∈ U ∩ V
  · obtain ⟨Φ, hy, hΦ⟩ := h.exists_chart hUV.1 hUV.2
    have h0 : (Φ y).1 = 0 := le_antisymm ((hΦ y hy).2.1 hUV.2) ((hΦ y hy).1.1 hUV.1)
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1
      (inter_mem (Φ.open_target.mem_nhds (Φ.map_source hy))
        ((Φ.continuousAt_symm (Φ.map_source hy)).preimage_mem_nhds (by rwa [Φ.left_inv hy])))
    set B := Metric.ball (Φ y) r
    have hBt : B ⊆ Φ.target := fun z hz => (hball hz).1
    have hsplit : ∀ P : Set (ℝ × (ℝ × ℝ)), ∀ W : Set M,
        (∀ z ∈ B, Φ.symm z ∈ W ↔ z ∈ P) → Φ.symm '' B ∩ W = Φ.symm '' (B ∩ P) := by
      intro P W hP
      ext m
      exact ⟨fun ⟨⟨z, hz, e⟩, hm⟩ => ⟨z, ⟨hz, (hP z hz).1 (e ▸ hm)⟩, e⟩,
        fun ⟨z, ⟨hz, hzP⟩, e⟩ => ⟨⟨z, hz, e⟩, e ▸ (hP z hz).2 hzP⟩⟩
    have hmem : ∀ z ∈ B, (Φ.symm z ∈ U ↔ 0 ≤ z.1) ∧ (Φ.symm z ∈ V ↔ z.1 ≤ 0) := fun z hz => by
      simpa only [Φ.right_inv (hBt hz)] using hΦ _ (Φ.map_target (hBt hz))
    have hc : Φ y ∈ B := Metric.mem_ball_self hr
    have hB : Convex ℝ B := convex_ball _ _
    have hge : Convex ℝ {z : ℝ × (ℝ × ℝ) | 0 ≤ z.1} :=
      convex_halfSpace_ge (LinearMap.fst ℝ ℝ (ℝ × ℝ)).isLinear 0
    have hle : Convex ℝ {z : ℝ × (ℝ × ℝ) | z.1 ≤ 0} :=
      convex_halfSpace_le (LinearMap.fst ℝ ℝ (ℝ × ℝ)).isLinear 0
    refine ⟨Φ.symm '' B, Φ.symm.isOpen_image_of_subset_source Metric.isOpen_ball hBt,
      ⟨Φ y, hc, Φ.left_inv hy⟩, image_subset_iff.2 fun z hz => (hball hz).2,
      fun _ => ?_, fun hn => absurd hUV.1 hn, fun _ => ?_, fun hn => absurd hUV.2 hn,
      fun _ => ?_⟩
    · rw [hsplit {z | 0 ≤ z.1} U fun z hz => (hmem z hz).1]
      exact simplyConnectedSpace_symm_image Φ (hB.inter hge) ⟨Φ y, hc, h0.ge⟩
        (inter_subset_left.trans hBt)
    · rw [hsplit {z | z.1 ≤ 0} V fun z hz => (hmem z hz).2]
      exact simplyConnectedSpace_symm_image Φ (hB.inter hle) ⟨Φ y, hc, h0.le⟩
        (inter_subset_left.trans hBt)
    · rw [hsplit {z | 0 ≤ z.1 ∧ z.1 ≤ 0} (U ∩ V) fun z hz =>
        and_congr (hmem z hz).1 (hmem z hz).2]
      exact ((hB.inter (hge.inter hle)).isPathConnected ⟨Φ y, hc, h0.ge, h0.le⟩).image'
        (Φ.continuousOn_symm.mono (inter_subset_left.trans hBt))
  · have key : ∀ W W' : Set M, IsClosed W' → W ∪ W' = univ → y ∉ W' → ∃ N : Set M,
        IsOpen N ∧ y ∈ N ∧ N ⊆ O ∧ SimplyConnectedSpace ↥(N ∩ W) ∧ Disjoint N W' := by
      intro W W' hW' hcov hy
      set c := chartAt (EuclideanSpace ℝ (Fin 3)) y
      have hys := mem_chart_source (EuclideanSpace ℝ (Fin 3)) y
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1
        (inter_mem (c.open_target.mem_nhds (c.map_source hys))
          ((c.continuousAt_symm (c.map_source hys)).preimage_mem_nhds
            (by rw [c.left_inv hys]; exact inter_mem hO (hW'.isOpen_compl.mem_nhds hy))))
      have hBt : Metric.ball (c y) r ⊆ c.target := fun z hz => (hball hz).1
      have hsub : c.symm '' Metric.ball (c y) r ⊆ O ∩ W'ᶜ :=
        image_subset_iff.2 fun z hz => (hball hz).2
      refine ⟨c.symm '' Metric.ball (c y) r, c.symm.isOpen_image_of_subset_source
        Metric.isOpen_ball hBt, ⟨c y, Metric.mem_ball_self hr, c.left_inv hys⟩,
        hsub.trans inter_subset_left, ?_,
        disjoint_left.2 fun m hm hm' => (hsub hm).2 hm'⟩
      rw [inter_eq_self_of_subset_left fun m hm =>
        (hcov.ge (mem_univ m)).resolve_right (hsub hm).2]
      exact simplyConnectedSpace_symm_image c (convex_ball _ _)
        ⟨c y, Metric.mem_ball_self hr⟩ hBt
    by_cases hu : y ∈ U
    · have hv : y ∉ V := fun hv => hUV ⟨hu, hv⟩
      obtain ⟨N, hN, hyN, hNO, hs, hd⟩ := key U V h.isClosed_right h.union_eq_univ hv
      exact ⟨N, hN, hyN, hNO, fun _ => hs, fun hn => absurd hu hn, fun h' => absurd h' hv,
        fun _ => hd, fun h' => absurd h' hUV⟩
    · have hv : y ∈ V := (h.union_eq_univ.ge (mem_univ y)).resolve_left hu
      obtain ⟨N, hN, hyN, hNO, hs, hd⟩ :=
        key V U h.isClosed_left (union_comm U V ▸ h.union_eq_univ) hu
      exact ⟨N, hN, hyN, hNO, fun h' => absurd h' hu, fun _ => hd, fun _ => hs,
        fun hn => absurd hv hn, fun h' => absurd h' hUV⟩

/-- The splitting surface is connected. -/
theorem isConnected_inter (h : IsHeegaardSplitting g U V) : IsConnected (U ∩ V) :=
  h.inter_eq_boundary_left ▸
    h.isHandlebody_left.isConnected_manifoldBoundary.image _ continuous_subtype_val.continuousOn

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The splitting surface is path-connected. -/
theorem isPathConnected_inter (h : IsHeegaardSplitting g U V) : IsPathConnected (U ∩ V) :=
  isPathConnected_of_isConnected_of_local h.isConnected_inter fun y hy =>
    let ⟨N, hN, hyN, _, _, _, _, _, hc⟩ := h.exists_simple_nhds y univ univ_mem
    ⟨N, hN, hyN, hc hy⟩

/-- The first handlebody is path-connected. -/
theorem isPathConnected_left (h : IsHeegaardSplitting g U V) : IsPathConnected U :=
  isPathConnected_of_isConnected_of_local
    (isConnected_iff_connectedSpace.2 h.isHandlebody_left.connectedSpace) fun y hy =>
    let ⟨N, hN, hyN, _, hs, _⟩ := h.exists_simple_nhds y univ univ_mem
    have := hs hy
    ⟨N, hN, hyN, isPathConnected_iff_pathConnectedSpace.2 inferInstance⟩

/-- Homomorphisms on the groups of the two handlebodies that agree on the surface extend to the
space. -/
theorem exists_hom (h : IsHeegaardSplitting g U V) {H : Type*} [Group H] (x : ↥(U ∩ V))
    (ψU : FundamentalGroup U (Set.inclusion inter_subset_left x) →* H)
    (ψV : FundamentalGroup V (Set.inclusion inter_subset_right x) →* H)
    (hψ : ∀ z : FundamentalGroup ↥(U ∩ V) x,
      ψU (FundamentalGroup.map
        ⟨Set.inclusion inter_subset_left, continuous_inclusion inter_subset_left⟩ x z) =
      ψV (FundamentalGroup.map
        ⟨Set.inclusion inter_subset_right, continuous_inclusion inter_subset_right⟩ x z)) :
    ∃ ψ : FundamentalGroup M (x : M) →* H,
      (∀ z : FundamentalGroup U (Set.inclusion inter_subset_left x),
        ψ (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(U, M)) _ z) = ψU z) ∧
      ∀ z : FundamentalGroup V (Set.inclusion inter_subset_right x),
        ψ (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(V, M)) _ z) = ψV z :=
  exists_hom_of_locallySimple_pair h.union_eq_univ h.isPathConnected_left
    h.symm.isPathConnected_left h.isPathConnected_inter h.exists_simple_nhds x ψU ψV hψ

end IsHeegaardSplitting

end Canon

end
