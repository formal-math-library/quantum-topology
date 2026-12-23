/-
The balls that cap off a part of a three-manifold are disjoint.
-/
import Canon.Published5.RicciSurgery.Capped

/-!
# The balls of a capped part are disjoint

When a part of a three-manifold is capped off by balls along disjoint necks, the balls, with their
collars, are disjoint: two of them can only meet within their closed unit balls, and there one of
them would be open and closed in the other.

## Main results

* `Links5.disjoint_source_of_isCapped`.
-/

open Set Metric TopologicalSpace
open scoped Manifold ContDiff

namespace Links5

open Published5.RicciSurgery (IsCapped)

variable {M N ι : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N]
  [T2Space N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {ρ : ℝ}
  {e : ι → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))} {K : Opens M} {φ : K → N}
  {c : ι → OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin 3))}

/-- A point of two balls lies in the closed unit ball of either. -/
theorem norm_le_one_of_mem_source (h : IsCapped ρ e φ c) {i k : ι} (hik : i ≠ k) {q : N}
    (hi : q ∈ (c i).source) (hk : q ∈ (c k).source) : ‖c k q‖ ≤ 1 := by
  -- a point of a ball outside the closed unit ball is a point of the neck
  have hneck : ∀ j, q ∈ (c j).source → 1 < ‖c j q‖ → ∃ x : K, (x : M) ∈ (e j).source ∧ φ x = q := by
    intro j hj h1
    have hy : c j q ∈ (e j).target := by
      rw [h.neck_target]
      exact ⟨h.cap_target j ▸ (c j).map_source hj, fun hle => absurd
        (h1.trans_le (mem_closedBall_zero_iff.1 hle)) (not_lt.2 (inv_le_one_of_one_le₀ h.one_lt.le))⟩
    have hK : (e j).symm (c j q) ∈ K :=
      (h.neck_inter j _ ((e j).map_target hy)).2 (by rwa [(e j).right_inv hy])
    obtain ⟨hs, he⟩ := h.cap_eq j ⟨_, hK⟩ ((e j).map_target hy)
    exact ⟨⟨_, hK⟩, (e j).map_target hy, (c j).injOn hs hj (he.trans ((e j).right_inv hy))⟩
  by_contra! h1
  obtain ⟨x, hx, rfl⟩ := hneck k hk h1
  have h2 : 1 < ‖c i (φ x)‖ := by
    by_contra! hle
    have hm : φ x ∈ (range φ)ᶜ := by
      rw [h.compl_range]
      exact mem_iUnion.2 ⟨i, hi, mem_closedBall_zero_iff.2 hle⟩
    exact hm (mem_range_self x)
  obtain ⟨y, hy, hxy⟩ := hneck i hi h2
  obtain rfl := h.injective hxy
  exact disjoint_left.1 (h.neck_disjoint hik) hy hx

/-- **The balls of a capped part are disjoint.** -/
theorem disjoint_source_of_isCapped (h : IsCapped ρ e φ c) {i k : ι} (hik : i ≠ k) :
    Disjoint (c i).source (c k).source := by
  have hsub : closedBall 0 1 ⊆ (c k).target := by
    rw [h.cap_target]
    exact closedBall_subset_ball h.one_lt
  have hclosed : IsClosed ((c k).source ∩ c k ⁻¹' closedBall 0 1) := by
    rw [← (c k).symm_image_eq_source_inter_preimage hsub]
    exact ((isCompact_closedBall _ _).image_of_continuousOn
      ((c k).continuousOn_symm.mono hsub)).isClosed
  have hS : IsPreconnected (c i).source := by
    rw [← (c i).symm_image_target_eq_source, h.cap_target]
    exact (convex_ball _ _).isPreconnected.image _
      ((c i).continuousOn_symm.mono (h.cap_target i).ge)
  rcases isPreconnected_iff_subset_of_disjoint.1 hS _ _ (c k).open_source hclosed.isOpen_compl
      (fun q hq => or_iff_not_imp_right.2 fun hn => (not_not.1 hn).1)
      (eq_empty_of_forall_notMem fun q hq => hq.2.2 ⟨hq.2.1, mem_closedBall_zero_iff.2
        (norm_le_one_of_mem_source h hik hq.1 hq.2.1)⟩) with hs | hs
  · obtain ⟨v, hv⟩ := exists_between h.one_lt
    obtain ⟨w, hw⟩ := exists_norm_eq (EuclideanSpace ℝ (Fin 3)) (zero_le_one.trans hv.1.le)
    have hw' : w ∈ (c i).target := by
      rw [h.cap_target, mem_ball_zero_iff, hw]
      exact hv.2
    have h1 := norm_le_one_of_mem_source h hik.symm (hs ((c i).map_target hw')) ((c i).map_target hw')
    rw [(c i).right_inv hw', hw] at h1
    exact absurd h1 (not_le.2 hv.1)
  · exact disjoint_left.2 fun q hqi hqk => hs hqi ⟨hqk, mem_closedBall_zero_iff.2
      (norm_le_one_of_mem_source h hik hqi hqk)⟩

end Links5
