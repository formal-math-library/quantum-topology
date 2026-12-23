/-
Small spheres with their antipodal maps in charted spaces.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# A wide set near a point

In a metric space charted on `ℝⁿ`, `n ≥ 2`, a small coordinate sphere about a point is connected
and its antipodal map moves every point by a definite distance. Small necks are measured against
such a set.

* `Manifold.exists_involution_set`: the sphere and its map.
-/

open Metric Set
open scoped Topology

namespace Manifold

/-- **A wide set near a point**: a connected set in a ball about `m` with a continuous involution
that moves each of its points by at least a positive distance. -/
theorem exists_involution_set {n : ℕ} (hn : 2 ≤ n) {X : Type*} [MetricSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] (m : X) :
    ∃ (T : Set X) (ι : X → X) (s ρ : ℝ), IsConnected T ∧ ContinuousOn ι T ∧ MapsTo ι T T ∧
      (∀ p ∈ T, ι (ι p) = p) ∧ 0 < s ∧ (∀ p ∈ T, s ≤ dist p (ι p)) ∧ T ⊆ closedBall m ρ := by
  set e := chartAt (EuclideanSpace ℝ (Fin n)) m
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (e.open_target.mem_nhds (e.map_source (mem_chart_source _ m)))
  set c := e m
  set S := sphere c r
  have hS : S ⊆ e.target := sphere_subset_closedBall.trans hball
  set a : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun y => 2 • c - y
  have ha : MapsTo a S S := fun y hy => by
    rw [mem_sphere_iff_norm] at hy ⊢
    rw [show a y - c = -(y - c) by simp only [a]; module, norm_neg]
    exact hy
  have hcS : ContinuousOn e.symm S := e.continuousOn_symm.mono hS
  have hT : IsCompact (e.symm '' S) := (isCompact_sphere c r).image_of_continuousOn hcS
  have hsrc : ∀ y ∈ S, e.symm y ∈ e.source := fun y hy => e.map_target (hS hy)
  set ι : X → X := fun p => e.symm (a (e p))
  have hι : ∀ y ∈ S, ι (e.symm y) = e.symm (a y) := fun y hy => by
    simp only [ι, e.right_inv (hS hy)]
  have hmaps : MapsTo ι (e.symm '' S) (e.symm '' S) := by
    rintro _ ⟨y, hy, rfl⟩
    exact hι y hy ▸ mem_image_of_mem _ (ha hy)
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast hn
  have hconn : IsConnected (e.symm '' S) :=
    (isConnected_sphere hrank c hr.le).image _ hcS
  have hιc : ContinuousOn ι (e.symm '' S) :=
    hcS.comp ((continuous_const.sub continuous_id).continuousOn.comp
      (e.continuousOn.mono (image_subset_iff.2 hsrc)) (mapsTo_univ _ _)) fun p hp => by
        obtain ⟨y, hy, rfl⟩ := hp
        show a (e (e.symm y)) ∈ S
        rw [e.right_inv (hS hy)]
        exact ha hy
  obtain ⟨q, hq, hqmin⟩ := hT.exists_isMinOn hconn.nonempty
    ((continuous_dist.comp_continuousOn (continuousOn_id.prodMk hιc)))
  obtain ⟨ρ, hρ⟩ := (isBounded_iff_subset_closedBall m).1 hT.isBounded
  refine ⟨e.symm '' S, ι, dist q (ι q), ρ, hconn, hιc, hmaps, ?_, ?_,
    fun p hp => hqmin hp, hρ⟩
  · rintro _ ⟨y, hy, rfl⟩
    rw [hι y hy, hι _ (ha hy)]
    simp [a]
  · obtain ⟨y, hy, rfl⟩ := hq
    rw [dist_pos, hι y hy]
    intro heq
    have h1 : y = a y := e.symm.injOn (hS hy) (hS (ha hy)) heq
    have h2 : y - c = -(y - c) := by
      conv_lhs => rw [h1]
      simp only [a]
      module
    rw [eq_neg_iff_add_eq_zero, ← two_smul ℝ, smul_eq_zero] at h2
    rw [mem_sphere_iff_norm, h2.resolve_left two_ne_zero, norm_zero] at hy
    exact hr.ne hy

end Manifold
