/-
Limits of length spaces are connected.
-/
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.OpenPartialHomeomorph.Defs

/-!
# Limits of length spaces are connected

* `LimitSpace.preconnectedSpace_of_tendsto_dist`: let a proper, locally connected metric space be
  parametrised by open sets to which parametrisations of length spaces `X i` converge, in the sense
  that all distances converge, and let these be locally Lipschitz and contain balls of a uniform
  size about their points. Then the space is connected.

A point outside a component and nearest to the base point would be a limit of points of `X i` that
are nearer.
-/

open Filter Set Metric
open scoped Topology

namespace LimitSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [MetricSpace H] [ProperSpace H] [LocallyConnectedSpace H]
  {κ : Type*} {X : ℕ → Type*} [∀ i, MetricSpace (X i)] {x : ∀ i, X i}
  {P : κ → OpenPartialHomeomorph E H} {q : ∀ i, κ → E → X i}

/-- **Limits of length spaces are connected.** -/
theorem preconnectedSpace_of_tendsto_dist (hcov : (⋃ a, (P a).target) = univ) {o : κ} {z₀ : E}
    (hz₀ : z₀ ∈ (P o).source) (hbase : ∀ᶠ i in atTop, q i o z₀ = x i)
    (hdist : ∀ a b, ∀ y ∈ (P a).source, ∀ y' ∈ (P b).source,
      Tendsto (fun i => dist (q i a y) (q i b y')) atTop (𝓝 (dist (P a y) (P b y'))))
    (hlip : ∀ a, ∀ z ∈ (P a).source, ∃ r > 0, ∃ C : ℝ, ∀ᶠ i in atTop, ∀ y ∈ ball z r,
      ∀ y' ∈ ball z r, dist (q i a y) (q i a y') ≤ C * ‖y - y'‖)
    (hinner : ∀ a, ∀ z ∈ (P a).source, ∀ s > 0, closedBall z s ⊆ (P a).source →
      ∃ δ > 0, ∀ᶠ i in atTop, ball (q i a z) δ ⊆ q i a '' closedBall z s)
    (hlength : ∀ i y R δ, 0 ≤ R → 0 < δ → dist y (x i) ≤ R + δ →
      ∃ z, dist z (x i) ≤ R ∧ dist z y < 2 * δ) :
    PreconnectedSpace H := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  set p₀ := P o z₀
  set C := connectedComponent p₀
  suffices hC : C = univ by
    rw [preconnectedSpace_iff_univ, ← hC]
    exact isPreconnected_connectedComponent
  by_contra hne
  have hCc : IsClosed Cᶜ := isOpen_connectedComponent.isClosed_compl
  obtain ⟨y, hy, hyd⟩ := hCc.exists_infDist_eq_dist (nonempty_compl.2 hne) p₀
  set d := dist p₀ y
  have hd : 0 < d := dist_pos.2 fun h => hy (h ▸ mem_connectedComponent)
  obtain ⟨b, hb⟩ := mem_iUnion.1 (hcov.ge (mem_univ y))
  set w₀ := (P b).symm y
  have hw₀ : w₀ ∈ (P b).source := (P b).map_target hb
  obtain ⟨r, hr, L, hL⟩ := hlip b w₀ hw₀
  obtain ⟨s, hs, hsP⟩ := nhds_basis_closedBall.mem_iff.1 (inter_mem (ball_mem_nhds w₀ hr)
    (inter_mem ((P b).open_source.mem_nhds hw₀) (((P b).continuousAt hw₀).preimage_mem_nhds
      (show Cᶜ ∈ 𝓝 (P b w₀) from by
        rw [(P b).right_inv hb]
        exact isClosed_connectedComponent.isOpen_compl.mem_nhds hy))))
  obtain ⟨δ, hδ, hδi⟩ := hinner b w₀ hw₀ s hs fun w hw => (hsP hw).2.1
  set η := min (δ / 6) (d / 2)
  have hη : 0 < η := lt_min (by linarith) (by linarith)
  have hηδ : 6 * η ≤ δ := by linarith [min_le_left (δ / 6) (d / 2)]
  have hηd : 2 * η ≤ d := by linarith [min_le_right (δ / 6) (d / 2)]
  have hlim : Tendsto (fun i => dist (q i o z₀) (q i b w₀)) atTop (𝓝 d) := by
    have h := hdist o b z₀ hz₀ w₀ hw₀
    rwa [(P b).right_inv hb] at h
  have hev : ∀ᶠ i in atTop, ∃ w ∈ closedBall w₀ s, dist (q i o z₀) (q i b w) ≤ d - η := by
    filter_upwards [hbase, hδi, hlim.eventually (gt_mem_nhds (show d < d + η by linarith))]
      with i h1 h2 h3
    obtain ⟨z, hz, hzy⟩ := hlength i (q i b w₀) (d - η) (2 * η) (by linarith) (by linarith)
      (by rw [dist_comm, ← h1]; linarith)
    obtain ⟨w, hw, hwz⟩ := h2 (mem_ball.2 (hzy.trans_le (by linarith)))
    exact ⟨w, hw, by rw [hwz, dist_comm, h1]; exact hz⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  choose w hw hwd using hN
  obtain ⟨v, hv, σ, hσ, hσv⟩ := (isCompact_closedBall w₀ s).tendsto_subseq
    fun k => hw (k + N) (Nat.le_add_left N k)
  have hσ' : Tendsto (fun k => σ k + N) atTop atTop :=
    (tendsto_add_atTop_nat N).comp hσ.tendsto_atTop
  have herr : Tendsto (fun k => L * ‖w (σ k + N) (Nat.le_add_left N _) - v‖) atTop (𝓝 0) := by
    simpa using ((hσv.sub_const v).norm.const_mul L)
  have hle : dist p₀ (P b v) ≤ d - η := by
    refine le_of_tendsto_of_tendsto ((hdist o b z₀ hz₀ v (hsP hv).2.1).comp hσ')
      (by simpa using herr.const_add (d - η)) ?_
    filter_upwards [hσ'.eventually hL] with k hk
    have h1 := hwd (σ k + N) (Nat.le_add_left N _)
    have h2 := hk _ (hsP (hw (σ k + N) (Nat.le_add_left N _))).1 v (hsP hv).1
    simp only [Function.comp_apply]
    linarith [dist_triangle (q (σ k + N) o z₀) (q (σ k + N) b (w (σ k + N) (Nat.le_add_left N _)))
      (q (σ k + N) b v)]
  have hge : d ≤ dist p₀ (P b v) := hyd ▸ infDist_le_dist_of_mem (hsP hv).2.2
  linarith

end LimitSpace
