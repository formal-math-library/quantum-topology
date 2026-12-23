/-
Smoothing maps into an open subset of a vector space relative to a closed set.
-/
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Smoothing maps into an open subset of a vector space

A continuous map of a manifold into an open subset of a normed space which is smooth on an open
set may be changed, away from any closed subset of that open set, to a smooth map into the same
open subset: nearby values average to values in a ball inside the open subset.

## Main result

* `Manifold.exists_contMDiff_mem_isOpen_eqOn`
-/

open Set Metric
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- A continuous map into an open subset `S` of a normed space, smooth on the open set `U`, agrees
on the closed subset `A` of `U` with a smooth map into `S`. -/
theorem exists_contMDiff_mem_isOpen_eqOn {S : Set W} (hS : IsOpen S) {F : M → W}
    (hF : Continuous F) (hFS : ∀ x, F x ∈ S) {A U : Set M} (hA : IsClosed A) (hU : IsOpen U)
    (hAU : A ⊆ U) (hFU : ContMDiffOn I 𝓘(ℝ, W) ∞ F U) :
    ∃ G : M → W, ContMDiff I 𝓘(ℝ, W) ∞ G ∧ (∀ x, G x ∈ S) ∧ EqOn G F A := by
  classical
  rcases eq_or_ne S univ with rfl | hS'
  · obtain ⟨G, hG⟩ := exists_contMDiffMap_forall_mem_convex_of_local I (n := ⊤)
      (t := fun x => if x ∈ A then {F x} else univ)
      (fun x => by split_ifs; exacts [convex_singleton _, convex_univ]) fun x => by
        by_cases hx : x ∈ U
        · exact ⟨U, hU.mem_nhds hx, F, hFU, fun y _ => by split_ifs <;> simp⟩
        · exact ⟨Aᶜ, hA.isOpen_compl.mem_nhds fun h => hx (hAU h), 0, contMDiffOn_const,
            fun y hy => by simp [show y ∉ A from hy]⟩
    exact ⟨G, G.contMDiff, fun _ => mem_univ _, fun x hx => by simpa [hx] using hG x⟩
  obtain ⟨c, hc⟩ := (ne_univ_iff_exists_notMem S).1 hS'
  have hd : Continuous fun x => infDist (F x) Sᶜ := (continuous_infDist_pt _).comp hF
  have hpos : ∀ x, 0 < infDist (F x) Sᶜ := fun x =>
    (hS.isClosed_compl.notMem_iff_infDist_pos ⟨c, hc⟩).1 (not_not.2 (hFS x))
  obtain ⟨G, hG⟩ := exists_contMDiffMap_forall_mem_convex_of_local I (n := ⊤)
    (t := fun x => if x ∈ A then {F x} else ball (F x) (infDist (F x) Sᶜ))
    (fun x => by split_ifs; exacts [convex_singleton _, convex_ball _ _]) fun x => by
      by_cases hx : x ∈ U
      · exact ⟨U, hU.mem_nhds hx, F, hFU, fun y _ => by
          split_ifs <;> simp [hpos y]⟩
      · refine ⟨Aᶜ ∩ {y | dist (F x) (F y) < infDist (F y) Sᶜ},
          (hA.isOpen_compl.inter (isOpen_lt (continuous_const.dist hF) hd)).mem_nhds
            ⟨fun h => hx (hAU h), by simpa using hpos x⟩,
          fun _ => F x, contMDiffOn_const, fun y hy => ?_⟩
        simp [show y ∉ A from hy.1, mem_ball.2 hy.2]
  refine ⟨G, G.contMDiff, fun x => ?_, fun x hx => by simpa [hx] using hG x⟩
  have h := hG x
  split_ifs at h with hx
  · rw [mem_singleton_iff] at h
    rw [h]
    exact hFS x
  · by_contra hGS
    exact disjoint_left.1 (disjoint_ball_infDist (x := F x) (s := Sᶜ)) h hGS

end Manifold
