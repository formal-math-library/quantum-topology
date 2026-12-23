/-
Curves and balls do not disconnect a 3-manifold.
-/
import Canon.Lemmas.Manifold.ComplementCurves
import Canon.Lemmas.Manifold.CutCap

/-!
# Complements of curves and balls

A preconnected set stays preconnected without disjoint pieces, each of which has a preconnected
shell around it in the set.  So countably many smooth curves and finitely many disjoint balls do
not disconnect a connected 3-manifold.

## Main results

* `IsPreconnected.sdiff_iUnion_of_shell`: disjoint pieces with preconnected shells.
* `Manifold.isPreconnected_compl_curves_balls`: curves and balls in a 3-manifold.
-/

open Function Manifold Metric Set
open scoped ContDiff Manifold

/-- A preconnected set stays preconnected without pieces `A k` with closed union that lie in
disjoint open subsets `N k` of the set with `N k \ A k` preconnected. -/
theorem IsPreconnected.sdiff_iUnion_of_shell {X κ : Type*} [TopologicalSpace X] {U : Set X}
    (hU : IsPreconnected U) {A N : κ → Set X} (hA : IsClosed (⋃ k, A k))
    (hN : ∀ k, IsOpen (N k)) (hAN : ∀ k, A k ⊆ N k) (hNU : ∀ k, N k ⊆ U)
    (hd : Pairwise (Disjoint on N)) (h : ∀ k, IsPreconnected (N k \ A k)) :
    IsPreconnected (U \ ⋃ k, A k) := by
  have hNA : ∀ k, N k \ A k ⊆ U \ ⋃ k, A k := fun k x hx => ⟨hNU k hx.1, fun hxA => by
    obtain ⟨l, hl⟩ := mem_iUnion.1 hxA
    rcases eq_or_ne k l with rfl | hkl
    · exact hx.2 hl
    · exact disjoint_left.1 (hd hkl) hx.1 (hAN l hl)⟩
  intro P Q hP hQ hsub hneP hneQ
  by_contra hemp
  have hPQ : ∀ x ∈ U \ ⋃ k, A k, x ∈ P → x ∉ Q := fun x hx hxP hxQ => hemp ⟨x, hx, hxP, hxQ⟩
  have hside : ∀ k, N k \ A k ⊆ P ∨ N k \ A k ⊆ Q := fun k =>
    isPreconnected_iff_subset_of_disjoint.1 (h k) P Q hP hQ ((hNA k).trans hsub)
      (eq_empty_of_forall_notMem fun x hx => hPQ x (hNA k hx.1) hx.2.1 hx.2.2)
  obtain ⟨z, hzU, hzP, hzQ⟩ := hU
    (P \ (⋃ k, A k) ∪ ⋃ k ∈ {k | N k \ A k ⊆ P}, N k)
    (Q \ (⋃ k, A k) ∪ ⋃ k ∈ {k | ¬N k \ A k ⊆ P}, N k)
    ((hP.sdiff hA).union (isOpen_biUnion fun k _ => hN k))
    ((hQ.sdiff hA).union (isOpen_biUnion fun k _ => hN k))
    (fun x hx => by
      by_cases hxA : x ∈ ⋃ k, A k
      · obtain ⟨k, hk⟩ := mem_iUnion.1 hxA
        by_cases hkP : N k \ A k ⊆ P
        · exact Or.inl (Or.inr (mem_biUnion hkP (hAN k hk)))
        · exact Or.inr (Or.inr (mem_biUnion hkP (hAN k hk)))
      · exact (hsub ⟨hx, hxA⟩).imp (fun h => Or.inl ⟨h, hxA⟩) fun h => Or.inl ⟨h, hxA⟩)
    (hneP.mono fun x hx => ⟨hx.1.1, Or.inl ⟨hx.2, hx.1.2⟩⟩)
    (hneQ.mono fun x hx => ⟨hx.1.1, Or.inl ⟨hx.2, hx.1.2⟩⟩)
  rcases hzP with hzP | hzP <;> rcases hzQ with hzQ | hzQ
  · exact hPQ z ⟨hzU, hzP.2⟩ hzP.1 hzQ.1
  · obtain ⟨k, hk, hzk⟩ := mem_iUnion₂.1 hzQ
    have hz : z ∈ N k \ A k := ⟨hzk, fun h => hzP.2 (mem_iUnion_of_mem k h)⟩
    exact hPQ z ⟨hzU, hzP.2⟩ hzP.1 ((hside k).resolve_left hk hz)
  · obtain ⟨k, hk, hzk⟩ := mem_iUnion₂.1 hzP
    exact hPQ z ⟨hzU, hzQ.2⟩ (hk ⟨hzk, fun h => hzQ.2 (mem_iUnion_of_mem k h)⟩) hzQ.1
  · obtain ⟨k, hk, hzk⟩ := mem_iUnion₂.1 hzP
    obtain ⟨l, hl, hzl⟩ := mem_iUnion₂.1 hzQ
    exact disjoint_left.1 (hd (ne_of_mem_of_not_mem (a := k) hk hl)) hzk hzl

namespace Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [ConnectedSpace M]

/-- **Curves and balls do not disconnect a 3-manifold.** -/
theorem isPreconnected_compl_curves_balls {Γ : Set M} {ι : Type*} [Countable ι]
    {c : ι → ℝ → M} {D : ι → Set ℝ} (hD : ∀ i, IsOpen (D i))
    (hc : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 3) ∞ (c i) (D i)) (hΓc : Γ ⊆ ⋃ i, c i '' D i)
    {κ : Type*} [Finite κ] {B : κ → EuclideanSpace ℝ (Fin 3) → M}
    (hB : ∀ k, IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) ∞ (B k))
    (hBi : ∀ k, InjOn (B k) (closedBall 0 2))
    (hd : Pairwise fun k l => Disjoint (B k '' closedBall 0 2) (B l '' closedBall 0 2))
    {r : ℝ} (hr : r < 2) :
    IsPreconnected (Γ ∪ ⋃ k, B k '' closedBall 0 r)ᶜ := by
  have hcl : IsClosed (⋃ k, B k '' closedBall (0 : EuclideanSpace ℝ (Fin 3)) r) :=
    isClosed_iUnion_of_finite fun k =>
      ((isCompact_closedBall 0 r).image (hB k).contMDiff.continuous).isClosed
  have hV := isPreconnected_univ.sdiff_iUnion_of_shell (A := fun k => B k '' closedBall 0 r)
    (N := fun k => B k '' ball 0 2) hcl (fun k => (hB k).isOpenMap _ isOpen_ball)
    (fun k => image_mono (closedBall_subset_ball hr)) (fun k => subset_univ _)
    (fun k l hkl => (hd hkl).mono (image_mono ball_subset_closedBall)
      (image_mono ball_subset_closedBall)) fun k => by
        rw [← ((hBi k).mono ball_subset_closedBall).image_sdiff_subset (closedBall_subset_ball hr)]
        refine IsPreconnected.image ?_ _ (hB k).contMDiff.continuous.continuousOn
        rcases lt_or_ge r 0 with h0 | h0
        · rw [closedBall_eq_empty.2 h0, sdiff_empty]
          exact (convex_ball 0 2).isPreconnected
        · rw [show ball (0 : EuclideanSpace ℝ (Fin 3)) 2 \ closedBall 0 r =
            {x | r < ‖x - 0‖ ∧ ‖x - 0‖ < 2} by ext x; simp [and_comm]]
          exact isPreconnected_norm_sub_mem_Ioo (by simp [← Module.finrank_eq_rank]) 0 h0
  rw [← compl_eq_univ_sdiff] at hV
  rw [compl_union, inter_comm, ← Set.sdiff_eq]
  exact isPreconnected_sdiff_of_curves (I := 𝓡 3) (by simp) hcl.isOpen_compl hV
    (fun x _ => BoundarylessManifold.isInteriorPoint) hD
    (fun i => (hc i).of_le (by simp)) (inter_subset_left.trans hΓc)

end Manifold
