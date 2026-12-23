/-
Discs about the moving points of a smooth family of pointed curves.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Plumbed.CoordInv
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Transport.SmoothFamily

/-!
# Discs about moving points

In a smooth family of pointed curves the complement of the moving points is open, and near each
parameter discs of one radius in the coordinates are punctured neighbourhoods of the points free
of points.

## Main results

* `FarTopology.ConformalBlocks.PointedCurve.IsSmoothFamily.isOpen_compl_points`: the complement.
* `FarTopology.ConformalBlocks.PointedCurve.IsSmoothFamily.exists_punctured_discs`: the discs.
-/

noncomputable section

open BordismB Filter Set Metric
open scoped Manifold ContDiff Topology

namespace FarTopology.ConformalBlocks.PointedCurve

variable {S : MarkedSurface} {m : ℕ} {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] {c : P → PointedCurve S m}

/-- The parameters and points off the moving points form an open set. -/
theorem IsSmoothFamily.isOpen_compl_points (hc : IsSmoothFamily c) {U : Set P} (hU : IsOpen U) :
    IsOpen {q : P × S.surface.carrier | q.1 ∈ U ∧ q.2 ∉ range (c q.1).point} := by
  refine (hU.preimage continuous_fst).inter ?_
  have h : {q : P × S.surface.carrier | q.2 ∉ range (c q.1).point} =
      ⋂ i, {q | (c q.1).point i ≠ q.2} := by
    ext q
    simp
  show IsOpen {q : P × S.surface.carrier | q.2 ∉ range (c q.1).point}
  rw [h]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_ne_fun ((hc.contMDiff_point i).continuous.comp continuous_fst) continuous_snd

/-- **Discs about the points**: for the nearby parameters one radius serves the inverse of the
coordinate at every point, which meets no point off the centre. -/
theorem IsSmoothFamily.exists_punctured_discs (hc : IsSmoothFamily c) (p₀ : P) :
    ∃ V : Set P, IsOpen V ∧ p₀ ∈ V ∧ ∃ r > (0 : ℝ), ∀ p ∈ V, ∀ i, ∀ s ∈ ball (0 : ℂ) r,
      s ∈ ((c p).insertion.coord i).target ∧
      ContMDiffAt 𝓘(ℝ, P × ℂ) (𝓡 2) ∞ (fun b : P × ℂ => (c b.1).coordInv i b.2) (p, s) ∧
      (s ≠ 0 → (c p).coordInv i s ∉ range (c p).point) := by
  have h : ∀ i j, ∀ᶠ b in 𝓝 (p₀, (0 : ℂ)), b.2 ∈ ((c b.1).insertion.coord i).target ∧
      ContMDiffAt 𝓘(ℝ, P × ℂ) (𝓡 2) ∞ (fun b : P × ℂ => (c b.1).coordInv i b.2) b ∧
      (b.2 ≠ 0 → (c b.1).coordInv i b.2 ≠ (c b.1).point j) := fun i j => by
    by_cases hij : i = j
    · subst hij
      filter_upwards [hc.eventually_coordInv p₀ i] with b hb
      refine ⟨hb.1, hb.2, fun hb0 heq => hb0 ?_⟩
      rw [← ((c b.1).insertion.coord i).right_inv hb.1,
        show ((c b.1).insertion.coord i).symm b.2 = (c b.1).point i from heq]
      exact ((c b.1).insertion.2 i).2.2
    · have hne : (c p₀).coordInv i 0 ≠ (c p₀).point j := by
        rw [coordInv_zero]
        exact fun e => hij ((c p₀).insertion.point_injective e)
      have hci : ContinuousAt (fun b : P × ℂ => (c b.1).coordInv i b.2) (p₀, 0) :=
        (hc.eventually_coordInv p₀ i).self_of_nhds.2.continuousAt
      have hcj : ContinuousAt (fun b : P × ℂ => (c b.1).point j) (p₀, 0) :=
        ((hc.contMDiff_point j).continuous.comp continuous_fst).continuousAt
      filter_upwards [hc.eventually_coordInv p₀ i,
        (hci.prodMk hcj).preimage_mem_nhds (isClosed_diagonal.isOpen_compl.mem_nhds hne)]
        with b hb hb'
      exact ⟨hb.1, hb.2, fun _ => hb'⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
    (eventually_all.2 fun i => eventually_all.2 (h i))
  refine ⟨ball p₀ ε, isOpen_ball, mem_ball_self hε, ε, hε, fun p hp i s hs => ?_⟩
  have hb := hball (show (p, s) ∈ ball (p₀, (0 : ℂ)) ε by
    rw [mem_ball, Prod.dist_eq]; exact max_lt (mem_ball.1 hp) (mem_ball.1 hs)) i
  refine ⟨(hb i).1, (hb i).2.1, fun hs0 hmem => ?_⟩
  obtain ⟨j, hj⟩ := hmem
  exact (hb j).2.2 hs0 hj.symm

end FarTopology.ConformalBlocks.PointedCurve

end
