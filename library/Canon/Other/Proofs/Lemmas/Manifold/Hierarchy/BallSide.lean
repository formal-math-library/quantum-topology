import Canon.Other.Proofs.Lemmas.Manifold.ClosedBall
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.SideManifold
import Mathlib.Analysis.Convex.Contractible

/-!
# Sides homeomorphic to the closed ball

When a compact side is homeomorphic to the closed ball, the open side is simply connected and the
edge is connected, as they correspond to the open ball and to its sphere.

## Main results

* `Canon.Chartwise.IsCompactSide.isSimplyConnected_pos_of_homeomorph`
* `Canon.Chartwise.IsCompactSide.isPreconnected_zeros_of_homeomorph`
-/

noncomputable section

open Set Metric Function Topology
open scoped Manifold ContDiff

namespace Canon.Chartwise

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {h : N → ℝ}

/-- A homeomorphism to the closed ball takes the open side to the open ball. -/
private theorem pos_iff_norm_lt (hh : IsCompactSide h)
    (e : {x // 0 ≤ h x} ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) (x : {x // 0 ≤ h x}) :
    0 < h x ↔ ‖(e x : EuclideanSpace ℝ (Fin 3))‖ < 1 := by
  obtain ⟨cs, -, -, hbd, -⟩ := hh.exists_sideManifold
  have h1 : x ∈ manifoldBoundary 3 {x // 0 ≤ h x} ↔ e x ∈ manifoldBoundary 3 _ := by
    rw [← image_manifoldBoundary e, e.injective.mem_set_image]
  rw [hbd, mem_manifoldBoundary_closedBall_iff] at h1
  have h2 : ‖(e x : EuclideanSpace ℝ (Fin 3))‖ ≤ 1 := mem_closedBall_zero_iff.1 (e x).2
  exact ⟨fun hp => h2.lt_of_ne fun he => hp.ne' (h1.2 he),
    fun hlt => (x.2.lt_or_eq).resolve_right fun h0 => hlt.ne (h1.1 h0.symm)⟩

/-- The open side of a compact side homeomorphic to the closed ball is simply connected. -/
theorem IsCompactSide.isSimplyConnected_pos_of_homeomorph (hh : IsCompactSide h)
    (e : {x // 0 ≤ h x} ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    IsSimplyConnected {x | 0 < h x} := by
  let g : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → N := fun y => e.symm y
  have hg : IsEmbedding g := IsEmbedding.subtypeVal.comp e.symm.isEmbedding
  have hset : {x | 0 < h x} = g '' (Subtype.val ⁻¹' ball 0 1) := by
    ext x
    constructor
    · intro hx
      exact ⟨e ⟨x, le_of_lt hx⟩, mem_ball_zero_iff.2 ((pos_iff_norm_lt hh e _).1 hx), by simp [g]⟩
    · rintro ⟨y, hy, rfl⟩
      exact (pos_iff_norm_lt hh e _).2 (by simpa [mem_ball_zero_iff] using hy)
  rw [hset, hg.isSimplyConnected_image, ← IsEmbedding.subtypeVal.isSimplyConnected_image,
    Subtype.image_preimage_coe, inter_eq_right.2 ball_subset_closedBall]
  have := (convex_ball (0 : EuclideanSpace ℝ (Fin 3)) 1).contractibleSpace
    (nonempty_ball.2 one_pos)
  exact inferInstanceAs (SimplyConnectedSpace (ball (0 : EuclideanSpace ℝ (Fin 3)) 1))

/-- The edge of a compact side homeomorphic to the closed ball is connected. -/
theorem IsCompactSide.isPreconnected_zeros_of_homeomorph (hh : IsCompactSide h)
    (e : {x // 0 ≤ h x} ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    IsPreconnected {x | h x = 0} := by
  let g : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → N := fun y => e.symm y
  have hg : IsEmbedding g := IsEmbedding.subtypeVal.comp e.symm.isEmbedding
  have hset : {x | h x = 0} = g '' (Subtype.val ⁻¹' sphere 0 1) := by
    ext x
    constructor
    · intro hx
      refine ⟨e ⟨x, le_of_eq (Eq.symm hx)⟩, ?_, by simp [g]⟩
      refine mem_sphere_zero_iff_norm.2 ((mem_closedBall_zero_iff.1 (e _).2).eq_of_not_lt ?_)
      exact fun hlt => ((pos_iff_norm_lt hh e ⟨x, le_of_eq (Eq.symm hx)⟩).2 hlt).ne' hx
    · rintro ⟨y, hy, rfl⟩
      refine ((e.symm y).2.eq_or_lt).resolve_right (fun hlt => ?_) |>.symm
      have := (pos_iff_norm_lt hh e _).1 hlt
      rw [e.apply_symm_apply] at this
      exact this.ne (mem_sphere_zero_iff_norm.1 hy)
  rw [hset]
  refine IsPreconnected.image ?_ g hg.continuous.continuousOn
  rw [← IsEmbedding.subtypeVal.isInducing.isPreconnected_image, Subtype.image_preimage_coe,
    inter_eq_right.2 sphere_subset_closedBall]
  exact isPreconnected_sphere (by simp [← Module.finrank_eq_rank]) 0 1

end Canon.Chartwise
