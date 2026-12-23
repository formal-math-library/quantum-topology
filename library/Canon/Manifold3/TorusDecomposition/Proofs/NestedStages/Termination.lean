import Canon.Manifold3.TorusDecomposition.Proofs.NestedStages.BigonPush
import Canon.Manifold3.TorusDecomposition.Proofs.NestedStages.Carried
import Canon.Manifold3.TorusDecomposition.Proofs.NestedStages.Crossed
import Canon.Manifold3.TorusDecomposition.Proofs.NestedStages.DiscPieces
import Canon.Manifold3.TorusDecomposition.Proofs.NestedStages.Plain
import Canon.Manifold3.TorusDecomposition.Proofs.NestedStages.Twisted
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.MeshAround

/-!
# Among long nested stages the groups of one edge are carried into those before it

In a connected 3-manifold whose spheres bound balls a sequence of nested stages has a stage into
whose edge the next edge's loops are carried.  A mesh around the first stage bounds the stages that
are not plain, twisted or crossed.  In a further stage of stages of least weight in the mesh every gap
at the next edge ends on the edge of the stage, and carries the next edge there.

## Main results

* `NormalSurfaces.TorusFiniteness.exists_edgesCarried`
-/

noncomputable section

open Set Geometry Canon Canon.Chartwise
open scoped Manifold ContDiff

namespace NormalSurfaces.TorusFiniteness

variable {N : Type} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N] [ConnectedSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]

/-- **Carried edges.**  Where spheres bound balls, nested stages of every length carry some edge
into the one before it. -/
theorem exists_edgesCarried (hB : SpheresBoundBalls (univ : Set N)) (h : ℕ → N → ℝ)
    (hc : ∀ n, IsNestedStages univ h n) : ∃ j, EdgesCarried h j := by
  classical
  obtain ⟨m, K, φ, hK, hsK, hKB⟩ := exists_isMesh_around
    ((hc 0).isCompactSide 0 le_rfl).isCompact ((hc 0).isConnected 0 le_rfl).nonempty
  set B := {v | {v} ∈ K.faces}.ncard +
    (K.faces ×ˢ ({v | {v} ∈ K.faces} ×ˢ {v | {v} ∈ K.faces})).ncard with hBdef
  set n := B + ({s | s ∈ K.faces ∧ s.card = 2}.ncard + {s | s ∈ K.faces ∧ s.card = 2}.ncard) + 2
    with hn
  have hKO : φ '' K.space ⊆ univ := subset_univ _
  obtain ⟨Φ, hΦ, hΦ', hΦO, hmesh, -, -⟩ := (hc n).exists_isMeshed isOpen_univ hK hKO hsK
  let P : ℕ → Prop := fun w => ∃ h', IsNestedStages univ h' n ∧ IsMeshed K φ h' n ∧
    (∀ k < n, EdgesCarried h' k → EdgesCarried h k) ∧ stageWeight K (fun j => h' j ∘ φ) n = w
  have hP : ∃ w, P w := ⟨_, _, (hc n).comp hΦ hΦ' hΦO, hmesh,
    fun _ _ hk => hk.of_comp hΦ.continuous hΦ'.continuous, rfl⟩
  obtain ⟨h₀, hc₀, hm₀, hk₀, hw₀⟩ := Nat.find_spec hP
  obtain ⟨h₁, hc₁, hk₁, hm₁, hw, hD⟩ :=
    hc₀.exists_hasDiscPieces isOpen_univ hB hKO (fun A hA _ => hKB A hA) hm₀
  have hN : HasNormalTraces K (fun j => h₁ j ∘ φ) n := by
    intro j hj t ht ht3 p hp q hq hpq a ha b hb hab
    by_contra hne
    obtain ⟨Ψ, hΨ, hΨ', hΨO, hm₂, hlt⟩ := hc₁.exists_stageWeight_lt_of_returningArc isOpen_univ
      hKO hm₁ ht ht3 hp hq hpq hj ha.2 hb (Ne.symm hne) ha.1 hab
    exact Nat.find_min hP ((hlt.trans_le hw).trans_eq hw₀) ⟨_, hc₁.comp hΨ hΨ' hΨO, hm₂,
      fun k hk h2 => hk₀ k hk (hk₁ k hk (h2.of_comp hΨ.continuous hΨ'.continuous)), rfl⟩
  -- a plain stage that is neither crossed nor twisted
  set X := {j | 1 ≤ j ∧ j < n ∧ ¬ IsPlainStage K (fun i => h₁ i ∘ φ) j}
  set Y := {j | 1 ≤ j ∧ j < n ∧ ∃ a b : N, h₁ (j + 1) a = 0 ∧ h₁ (j + 1) b = 0 ∧
    b ∉ connectedComponentIn {x | h₁ (j + 1) x = 0} a ∧
    ∃ p : Path a b, ∀ t, 0 ≤ h₁ j (p t) ∧ h₁ (j + 1) (p t) ≤ 0}
  set Z := {j | 1 ≤ j ∧ j < n ∧ IsPlainStage K (fun i => h₁ i ∘ φ) j ∧ ∃ a b,
    IsStageGap K (fun i => h₁ i ∘ φ) j a b ∧ h₁ (j + 1) (φ a) = 0 ∧ h₁ (j + 1) (φ b) = 0 ∧
    φ b ∈ connectedComponentIn {x | h₁ (j + 1) x = 0} (φ a)}
  obtain ⟨j, hj, hjout⟩ : ∃ j ∈ Ico 1 n, j ∉ X ∪ (Y ∪ Z) := by
    refine exists_mem_notMem_of_ncard_lt_ncard ?_ <| (finite_lt_nat n).subset fun j hj => ?_
    · have := (ncard_union_le X (Y ∪ Z)).trans (add_le_add (hc₁.ncard_not_isPlainStage_le hm₁ hN)
        ((ncard_union_le Y Z).trans (add_le_add (ncard_crossed_le hc₁ hm₁)
          (ncard_twisted_le hc₁ hm₁ hKO hD hN))))
      rw [show (Ico 1 n).ncard = n - 1 by simp [← Nat.card_coe_set_eq]]
      omega
    · rcases hj with hj | hj | hj <;> exact hj.2.1
  simp only [mem_union, not_or] at hjout
  obtain ⟨hjX, hjY, hjZ⟩ := hjout
  have hp : IsPlainStage K (fun i => h₁ i ∘ φ) j := by_contra fun h' => hjX ⟨hj.1, hj.2, h'⟩
  refine ⟨j, hk₀ j hj.2 (hk₁ j hj.2 (edgesCarried_of_gaps hc₁ hm₁ hKO hD hj.1 hj.2 hp
    fun a b hg ha => ?_))⟩
  refine hg.2.2.2.1.resolve_right fun hb => ?_
  by_cases hab : φ b ∈ connectedComponentIn {x | h₁ (j + 1) x = 0} (φ a)
  · exact hjZ ⟨hj.1, hj.2, hp, a, b, hg, ha, hb, hab⟩
  obtain ⟨u, v, -, huv, hau, hbv⟩ := hg.1
  have hsub : segment ℝ a b ⊆ K.space :=
    ((convex_segment u v).segment_subset hau hbv).trans fun x hx =>
      K.convexHull_subset_space huv (by rwa [Finset.coe_pair, convexHull_pair])
  have hcont : ContinuousOn φ (range (Path.segment a b)) := by
    rw [Path.range_segment]
    exact hm₁.isMesh.isSmoothComplex.continuousOn.mono hsub
  refine hjY ⟨hj.1, hj.2, φ a, φ b, ha, hb, hab, (Path.segment a b).map' hcont, fun t => ?_⟩
  have ht : Path.segment a b t ∈ segment ℝ a b := Path.range_segment a b ▸ mem_range_self t
  refine ⟨hc₁.segment_gap_subset hg hj.2 ht, ?_⟩
  rw [← insert_endpoints_openSegment] at ht
  show h₁ (j + 1) (φ (Path.segment a b t)) ≤ 0
  rcases ht with ht | ht | ht
  · rw [ht]; exact ha.le
  · rw [ht]; exact hb.le
  · exact (hg.2.2.2.2 _ ht).2.le

end NormalSurfaces.TorusFiniteness
