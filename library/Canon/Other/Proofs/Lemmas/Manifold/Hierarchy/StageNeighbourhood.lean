import Canon.Other.Proofs.Lemmas.Manifold.FlowCollar
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.Induction
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.StageImage
import Canon.Other.Proofs.Lemmas.Topology.DisjointNeighbourhoods

/-!
# A common neighbourhood of disjoint stages

A compact side in which spheres bound balls has small open neighbourhoods with the same property,
moved from the open side along a collar and retracting to the side. So finitely many disjoint
stages, each of its own, are stages in one open set that misses any given point off them.

## Main results

* `Canon.Chartwise.exists_open_stages`
-/

noncomputable section

open Set Filter Metric Function Topology
open scoped Manifold ContDiff

namespace Canon.Chartwise

variable {N : Type} [TopologicalSpace N] [T2Space N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {c : N → ℝ}

/-- A small open neighbourhood of a compact side retracting to it in which spheres bound balls. -/
private theorem exists_retracting_nhd (hc : IsCompactSide c)
    (hb : SpheresBoundBalls {x | 0 < c x}) {U : Set N} (hU : IsOpen U)
    (hCU : {x | 0 ≤ c x} ⊆ U) :
    ∃ W, IsOpen W ∧ {x | 0 ≤ c x} ⊆ W ∧ W ⊆ U ∧ SpheresBoundBalls W ∧
      DiscsRetreat W {x | 0 ≤ c x} := by
  classical
  have hcc := hc.contMDiff.continuous
  have hE : IsCompact {x | c x = 0} :=
    hc.isCompact.of_isClosed_subset (isClosed_eq hcc continuous_const) fun x hx => ge_of_eq hx
  obtain ⟨F, X, δ, Ω, hF, hEΩ, -, hδ⟩ := exists_isFlowCollar (H := c) isOpen_univ
    hc.contMDiff.contMDiffOn hE (subset_univ _) (fun x hx => hc.regular x hx) fun x hx => hx
  obtain ⟨u, v, hu, -, h0u, hEv, huv⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (0 : ℝ))) hE (hU.preimage hF.continuous_flow)
    (by
      rintro ⟨s, z⟩ ⟨rfl, hz⟩
      show F 0 z ∈ U
      rw [hF.zero]
      exact hCU (Eq.ge hz))
  obtain ⟨η₀, hη₀, hη₀u⟩ := Metric.isOpen_iff.1 hu 0 (h0u rfl)
  set η := min η₀ (δ / 2)
  have hη : 0 < η := lt_min hη₀ (half_pos hδ)
  have hηδ : η < δ := (min_le_right _ _).trans_lt (half_lt_self hδ)
  -- the open side with a band of the collar
  set W := {x | 0 < c x} ∪ {x | x ∈ Ω ∧ |c x| < η}
  have hWo : IsOpen W := (isOpen_lt continuous_const hcc).union
    (hF.isOpen.inter (isOpen_lt hcc.abs continuous_const))
  have hCW : {x | 0 ≤ c x} ⊆ W := fun x (hx : 0 ≤ c x) => hx.lt_or_eq.elim .inl fun h =>
    .inr ⟨hEΩ h.symm, by rw [← h, abs_zero]; exact hη⟩
  have hWU : W ⊆ U := by
    rintro x (hx | ⟨hxΩ, hx⟩)
    · exact hCU (show 0 < c x from hx).le
    · have h : (c x, collarProjection c F x) ∈ u ×ˢ v :=
        ⟨hη₀u (by rw [mem_ball, Real.dist_eq, sub_zero]; exact hx.trans_le (min_le_left _ _)),
          hEv (hF.projection_mem hxΩ).2⟩
      have h' : F (c x) (collarProjection c F x) ∈ U := huv h
      rwa [hF.flow_projection] at h'
  -- the flow carries it onto the open side
  let Φ : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N :=
    { toFun := F (-η)
      invFun := F η
      left_inv := fun x => by rw [← hF.add, add_neg_cancel, hF.zero]
      right_inv := fun x => by rw [← hF.add, neg_add_cancel, hF.zero]
      contMDiff_toFun := hF.contMDiff_time _
      contMDiff_invFun := hF.contMDiff_time _ }
  have hline : ∀ x, Continuous fun s => c (F s x) := fun x =>
    hcc.comp (hF.continuous_flow.comp (continuous_id.prodMk continuous_const))
  have hback : ∀ x s, c (F s x) = 0 → |s| ≤ η → x ∈ Ω ∧ c x = -s := fun x s h0 hs => by
    obtain ⟨h1, h2⟩ := hF.move _ (hEΩ h0) (-s) (by
      rw [h0, zero_add, abs_neg]; exact hs.trans_lt hηδ)
    rw [← hF.add, neg_add_cancel, hF.zero] at h1 h2
    exact ⟨h1, by rw [h2, h0, zero_add]⟩
  have himage : Φ '' {x | 0 < c x} = W := by
    ext x
    refine ⟨?_, fun hx => ⟨F η x, ?_, Φ.apply_symm_apply x⟩⟩
    · rintro ⟨y, hy : 0 < c y, rfl⟩
      by_cases hne : ∀ s ∈ Icc (-η) 0, c (F s y) ≠ 0
      · refine .inl (show 0 < c (F (-η) y) from lt_of_not_ge fun hle => ?_)
        obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc (neg_nonpos.2 hη.le)
          (hline y).continuousOn ⟨hle, by rw [hF.zero]; exact hy.le⟩
        exact hne s hs hs0
      push Not at hne
      obtain ⟨s, hs, hs0⟩ := hne
      obtain ⟨hyΩ, hcy⟩ := hback y s hs0 (abs_le.2 ⟨hs.1, hs.2.trans hη.le⟩)
      obtain ⟨h1, h2⟩ := hF.move y hyΩ (-η)
        (abs_lt.2 ⟨by linarith, by linarith [hs.1]⟩)
      refine .inr ⟨h1, show |c (F (-η) y)| < η from ?_⟩
      rw [h2, abs_lt]
      exact ⟨by linarith, by linarith [hs.1]⟩
    · show 0 < c (F η x)
      rcases hx with hx | ⟨hxΩ, hx⟩
      · by_contra! hle
        obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' hη.le (hline x).continuousOn
          ⟨hle, by rw [hF.zero]; exact hx.le⟩
        obtain ⟨-, hcx⟩ := hback x s hs0 (abs_le.2 ⟨by linarith [hs.1], hs.2⟩)
        linarith [hs.1, show (0 : ℝ) < c x from hx]
      · have h2 : η ≤ δ / 2 := min_le_right _ _
        obtain ⟨h3, h4⟩ := abs_lt.1 hx
        rw [(hF.move x hxΩ η (abs_lt.2 ⟨by linarith, by linarith⟩)).2]
        linarith
  refine ⟨W, hWo, hCW, hWU, himage ▸ hb.image Φ, ?_⟩
  -- the retraction
  let ρ : W → N := fun a => if 0 ≤ c a then a else collarProjection c F a
  have hρc : Continuous ρ := by
    refine continuous_if_le continuous_const (hcc.comp continuous_subtype_val)
      continuous_subtype_val.continuousOn ?_ fun a ha => ?_
    · refine hF.contMDiffOn_projection.continuousOn.comp continuous_subtype_val.continuousOn ?_
      intro a ha
      exact a.2.elim (fun h => absurd (show c a ≤ 0 from ha) (not_le.2 h)) And.left
    · exact (hF.projection_self ha.symm).symm
  have hρm : ∀ a : W, 0 ≤ c (ρ a) := fun a => by
    by_cases h : 0 ≤ c a
    · simp [ρ, h]
    · have ha := a.2.resolve_left fun h' => h (le_of_lt h')
      simp [ρ, h, (hF.projection_mem ha.1).2]
  exact .of_retraction ⟨fun a => ⟨ρ a, hρm a⟩, hρc.subtype_mk _⟩
    fun a ha => if_pos ha

/-- Disjoint stages, each of its own, are stages in an open set that misses a point off them and
in which spheres bound balls. -/
theorem exists_open_stages {n : ℕ} {k : Fin n → N → ℝ}
    (hk : ∀ i, IsStage {x | 0 ≤ k i x} (k i))
    (hd : Pairwise fun i j => Disjoint {x | 0 ≤ k i x} {x | 0 ≤ k j x}) {p : N}
    (hp : ∀ i, k i p < 0) :
    ∃ O : Set N, IsOpen O ∧ p ∉ O ∧ SpheresBoundBalls O ∧ ∀ i, IsStage O (k i) := by
  obtain ⟨U, hU, hUd⟩ :=
    exists_pairwise_disjoint_open (fun i => (hk i).isCompactSide.isCompact) hd
  choose W hWo hCW hWU hWb hWr using fun i =>
    exists_retracting_nhd (hk i).isCompactSide (hk i).spheresBoundBalls
      ((hU i).1.sdiff (isClosed_singleton (x := p)))
      (fun x hx => ⟨(hU i).2 hx, fun h : x = p => (hp i).not_ge (h ▸ hx)⟩)
  have hmem : ∀ s : Set N, IsPreconnected s → s ⊆ ⋃ i, W i → ∀ i, (s ∩ W i).Nonempty → s ⊆ W i := by
    intro s hs hsW i hi
    refine hs.subset_left_of_subset_union (hWo i) (isOpen_biUnion (s := {j | j ≠ i}) fun j _ => hWo j)
      (disjoint_iUnion₂_right.2 fun j hj =>
        (hUd (Ne.symm hj)).mono ((hWU i).trans sdiff_subset) ((hWU j).trans sdiff_subset)) ?_ hi
    intro x hx
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hsW hx)
    by_cases hji : j = i
    · exact .inl (hji ▸ hj)
    · exact .inr (mem_iUnion₂.2 ⟨j, hji, hj⟩)
  refine ⟨⋃ i, W i, isOpen_iUnion hWo, ?_, ?_, fun i => ?_⟩
  · simp only [mem_iUnion, not_exists]
    exact fun i h => (hWU i h).2 rfl
  · intro V f hV hf hreg hsub hsph
    obtain ⟨e⟩ := hsph
    have : PreconnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      isPreconnected_iff_preconnectedSpace.1 (isPreconnected_sphere (by
        rw [← Module.finrank_eq_rank]; simp) 0 1)
    have hconn : IsPreconnected {x | x ∈ V ∧ f x = 0} :=
      isPreconnected_iff_preconnectedSpace.2
        (e.symm.surjective.denseRange.preconnectedSpace e.symm.continuous)
    obtain ⟨z⟩ : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hsub (e.symm z).2)
    exact (hWb i V f hV hf hreg (hmem _ hconn hsub i ⟨_, (e.symm z).2, hi⟩) ⟨e⟩).mono
      (subset_iUnion W i)
  · refine ⟨(hk i).isCompactSide, (hk i).isConnected, (hCW i).trans (subset_iUnion W i),
      (hk i).spheresBoundBalls, ?_, (hk i).hasInjectiveEdge, (hk i).nonempty_edge,
      (hk i).not_sphere⟩
    intro f hf hfO hfS
    refine hWr i f hf ?_ hfS
    have h1 : (1 : ℂ) ∈ sphere (0 : ℂ) 1 := by simp
    exact fun z hz => hmem _ ((convex_closedBall (0 : ℂ) 1).isPreconnected.image f hf)
      (image_subset_iff.2 hfO) i
      ⟨f 1, mem_image_of_mem f (sphere_subset_closedBall h1), hCW i (hfS h1)⟩
      (mem_image_of_mem f hz)

end Canon.Chartwise

end
