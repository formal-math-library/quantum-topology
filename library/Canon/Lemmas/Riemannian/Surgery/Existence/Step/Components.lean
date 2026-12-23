/-
The components of the manifold after a surgery.
-/
import Canon.Lemmas.Riemannian.Surgery.Existence.PostManifold

/-!
# Components after a surgery

Every component of a part completed by caps reaches outside the caps, and there it holds everything
that the corresponding component of the part holds.

* `Riemannian.Surgery.IsCapped.exists_forall_mem_connectedComponent`.
-/

open Set Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace Riemannian.Surgery

open Coord (Space)

/-- **Components over components.** For every point `x` of the completion there is a point `p` of
the part such that every point of the component of `p` in the part comes from a point of the
component of `x` outside the caps. -/
theorem IsCapped.exists_forall_mem_connectedComponent {M B : Type*} [TopologicalSpace M]
    [ChartedSpace (Space 3) M] [TopologicalSpace B] [ChartedSpace (Space 3) B] [T2Space B]
    {ι : Type*} [Finite ι] {R : ℝ} {φ : ι → Space 3 → M} {K : Set M} {j : B → M}
    {ψ : ι → Space 3 → B} (h : IsCapped R φ K j ψ) (hR : 1 < R) (x : B) :
    ∃ p ∈ K, ∀ q ∈ connectedComponentIn K p,
      ∃ y ∈ connectedComponent x, y ∉ ⋃ a, ψ a '' closedBall 0 1 ∧ j y = q := by
  have : Nonempty B := ⟨x⟩
  obtain ⟨old, hs, ht, he, -, -, -⟩ := h.exists_old hR
  -- a point outside the caps in the component
  obtain ⟨x₁, hx₁, hmem⟩ : ∃ x₁ ∈ connectedComponent x, x₁ ∈ old.source := by
    rw [hs]
    by_cases hx : x ∈ ⋃ a, ψ a '' closedBall 0 1
    · obtain ⟨a, z, hz, rfl⟩ := mem_iUnion.1 hx
      obtain ⟨z', hz'⟩ := exists_norm_eq (E := Space 3) (c := (1 + R) / 2) (by linarith)
      refine ⟨ψ a z', ?_, h.apply_notMem hR (by linarith) (by linarith)⟩
      refine (((convex_ball (0 : Space 3) R).isPreconnected).image (ψ a) fun u hu =>
        (h.isLocalDiffeomorphOn_cap a ⟨u, hu⟩).contMDiffAt.continuousAt.continuousWithinAt)
        |>.subset_connectedComponent (mem_image_of_mem _ (Metric.closedBall_subset_ball hR hz)) ?_
      exact mem_image_of_mem _ (mem_ball_zero_iff.2 (by linarith))
    · exact ⟨x, mem_connectedComponent, hx⟩
  have hp : old x₁ ∈ K := ht ▸ old.map_source hmem
  refine ⟨old x₁, hp, fun q hq => ⟨old.symm q, ?_, ?_, ?_⟩⟩
  · rw [connectedComponent_eq hx₁]
    refine (isPreconnected_connectedComponentIn.image old.symm
      (old.continuousOn_symm.mono (ht ▸ connectedComponentIn_subset K _))).subset_connectedComponent
      ⟨old x₁, mem_connectedComponentIn hp, old.left_inv hmem⟩ (mem_image_of_mem _ hq)
  · have hq' : old.symm q ∈ old.source :=
      old.map_target (ht ▸ connectedComponentIn_subset K _ hq)
    rw [hs] at hq'
    exact hq'
  · rw [← he]
    exact old.right_inv (ht ▸ connectedComponentIn_subset K _ hq)

end Riemannian.Surgery

end
