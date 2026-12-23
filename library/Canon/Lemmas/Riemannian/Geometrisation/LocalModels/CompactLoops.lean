/-
The loops in a compact set generate finitely.
-/
import Canon.Lemmas.Covering.FiniteGeneration
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Loops in a compact subset

In a path-connected, locally path-connected, semilocally simply connected metric space the
classes of all loops that stay in one compact set lie in a finitely generated subgroup of the
fundamental group (`LocalModels.exists_fg_subgroup_of_isCompact`).  The compact set need not be
connected or locally connected, so closed balls qualify.
-/

open Metric Set Topology unitInterval RelSimplyConnectedCover

namespace LocalModels

variable {X : Type*} [MetricSpace X] [LocallyPathConnectedSpace X]

/-- A compact set is covered by finitely many path-connected open sets such that the union of any
two members that meet is relatively simply connected. The other labels get singletons. -/
theorem exists_finite_cover_of_isCompact (hX : SemilocallySimplyConnected X) {K : Set X}
    (hK : IsCompact K) :
    ∃ (t : Finset X) (V : X → Set X), (∀ c ∈ t, IsOpen (V c)) ∧ (∀ c, IsPathConnected (V c)) ∧
      (∀ c, c ∈ V c) ∧ K ⊆ ⋃ c ∈ t, V c ∧
      ∀ j k, (V j ∩ V k).Nonempty → IsRelSimplyConnected (V j ∪ V k) := by
  classical
  choose W hW hWs using hX
  obtain ⟨δ, hδ, hδW⟩ := lebesgue_number_lemma_of_metric hK (c := fun x => interior (W x))
    (fun x => isOpen_interior)
    (fun x _ => mem_iUnion.2 ⟨x, mem_interior_iff_mem_nhds.2 (hW x)⟩)
  let B : X → Set X := fun c => pathComponentIn (ball c (δ / 4)) c
  have hcB : ∀ c, c ∈ B c := fun c => mem_pathComponentIn_self (mem_ball_self (by positivity))
  have hBo : ∀ c, IsOpen (B c) := fun c => isOpen_ball.pathComponentIn c
  obtain ⟨t, htK, ht⟩ := hK.elim_nhds_subcover B fun c _ => (hBo c).mem_nhds (hcB c)
  let V : X → Set X := fun c => if c ∈ t then B c else {c}
  have hcV : ∀ c, c ∈ V c := fun c => by
    simp only [V]
    split_ifs
    exacts [hcB c, rfl]
  refine ⟨t, V, fun c hc => ?_, fun c => ?_, hcV, ?_, ?_⟩
  · simp only [V, if_pos hc]
    exact hBo c
  · simp only [V]
    split_ifs
    exacts [isPathConnected_pathComponentIn (mem_ball_self (by positivity)),
      isPathConnected_singleton c]
  · refine ht.trans (iUnion₂_mono fun c hc => ?_)
    simp [V, hc]
  rintro j k ⟨z, hzj, hzk⟩
  have near : ∀ c ∈ t, V c ⊆ ball c (δ / 4) := fun c hc => by
    simp only [V, if_pos hc]
    exact pathComponentIn_subset
  have base : ∀ c ∈ t, ∃ w, ball c δ ⊆ W w := fun c hc => by
    obtain ⟨w, hw⟩ := hδW c (htK c hc)
    exact ⟨w, hw.trans interior_subset⟩
  by_cases hj : j ∈ t
  · obtain ⟨w, hw⟩ := base j hj
    refine (hWs w).mono (Subset.trans ?_ hw)
    have h1 : V j ⊆ ball j δ := (near j hj).trans (ball_subset_ball (by linarith))
    by_cases hk : k ∈ t
    · refine union_subset h1 fun a ha => ?_
      have h2 := near k hk ha
      have h3 := near k hk hzk
      have h4 := near j hj hzj
      rw [mem_ball] at h2 h3 h4 ⊢
      linarith [dist_triangle a k j, dist_triangle k z j, dist_comm z k]
    · simp only [V, if_neg hk, mem_singleton_iff] at hzk
      refine union_subset h1 fun a ha => ?_
      simp only [V, if_neg hk, mem_singleton_iff] at ha
      exact h1 (ha ▸ hzk ▸ hzj)
  · simp only [V, if_neg hj, mem_singleton_iff] at hzj
    by_cases hk : k ∈ t
    · obtain ⟨w, hw⟩ := base k hk
      have h1 : V k ⊆ ball k δ := (near k hk).trans (ball_subset_ball (by linarith))
      refine (hWs w).mono (Subset.trans (union_subset ?_ h1) hw)
      intro a ha
      simp only [V, if_neg hj, mem_singleton_iff] at ha
      exact h1 (ha ▸ hzj ▸ hzk)
    · simp only [V, if_neg hk, mem_singleton_iff] at hzk
      have hjk : j = k := hzj ▸ hzk
      refine (hWs j).mono ?_
      simp only [V, if_neg hj, ← hjk, union_self, singleton_subset_iff]
      exact mem_of_mem_nhds (hW j)

variable [PathConnectedSpace X]

/-- The classes of the loops in a compact set lie in a finitely generated subgroup. -/
theorem exists_fg_subgroup_of_isCompact (hX : SemilocallySimplyConnected X) {K : Set X}
    (hK : IsCompact K) (x : X) :
    ∃ F : Subgroup (FundamentalGroup X x), F.FG ∧ ∀ γ : Path x x, range γ ⊆ K →
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) ∈ F := by
  obtain ⟨t, V, hVo, hpc, hc, hcover, hV⟩ := exists_finite_cover_of_isCompact hX hK
  refine ⟨Subgroup.closure (generators x hpc hc t),
    (Subgroup.fg_iff _).2 ⟨_, rfl, generators_finite x hpc hc hV t⟩, fun γ hγ => ?_⟩
  obtain ⟨τ, hτ0, hmono, ⟨n, hn⟩, hτ⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval (c := fun c : t => γ ⁻¹' V c)
      (fun c => (hVo c c.2).preimage γ.continuous) (by
        intro s _
        obtain ⟨c, hct, hc'⟩ := mem_iUnion₂.mp (hcover (hγ (mem_range_self s)))
        exact mem_iUnion.mpr ⟨⟨c, hct⟩, hc'⟩)
  have piece : ∀ m, IsGood x hpc hc t (γ.subpath (τ m) (τ (m + 1))) := fun m => by
    obtain ⟨c, hc'⟩ := hτ m
    refine isGood_of_forall_mem x hpc hc hV t _ c.2 fun s => ?_
    have : (γ.subpath (τ m) (τ (m + 1))) s ∈ range (γ.subpath (τ m) (τ (m + 1))) := mem_range_self s
    rw [Path.range_subpath_of_le _ _ _ (hmono (Nat.le_succ m))] at this
    obtain ⟨u, hu, hu'⟩ := this
    exact hu' ▸ hc' hu
  have key : ∀ m, IsGood x hpc hc t (γ.subpath (τ 0) (τ m)) := fun m => by
    induction m with
    | zero =>
      obtain ⟨c, hc'⟩ := hτ 0
      rw [Path.subpath_self]
      exact isGood_of_forall_mem x hpc hc hV t _ c.2 fun s => hc' ⟨le_rfl, hmono (Nat.le_succ 0)⟩
    | succ m ih => exact (ih.trans (piece m)).of_homotopic ⟨Path.Homotopy.subpathTransSubpath γ _ _ _⟩
  have hgood := key n
  rw [hτ0, hn n le_rfl, Path.subpath_zero_one] at hgood
  obtain ⟨j, hj, k, hk, ha, hb, h, hh, e⟩ := hgood.of_cast _ _
  have e' : Path.Homotopic.Quotient.mk γ = (refClass x hpc hc j x ha).symm.trans
      ((FundamentalGroup.toPath h).trans (refClass x hpc hc k x hb)) := by
    rw [← e, symm_trans_trans]
  have hmul : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) =
      FundamentalGroup.fromPath (refClass x hpc hc k x hb) * h *
        (FundamentalGroup.fromPath (refClass x hpc hc j x ha))⁻¹ := by
    rw [e']
    simp only [FundamentalGroup.mul_def, FundamentalGroup.inv_def]
  rw [hmul]
  exact mul_mem (mul_mem (Subgroup.subset_closure (Or.inr ⟨k, hk, hb, rfl⟩)) hh)
    (inv_mem (Subgroup.subset_closure (Or.inr ⟨j, hj, ha, rfl⟩)))

end LocalModels
