/-
Bounds off small discs from bounds on their circles.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Sewing.MarkedFunctions
import Mathlib.Geometry.Manifold.Complex

/-!
# Bounds on the exterior of the discs

When every component holds a marked point, a function with poles at the marked points only is
bounded off the discs by its values on their circles, hence by the geometric bound of the
coefficients of its expansions.

## Main results

* `FarTopology.ConformalBlocks.norm_le_discExterior_of_spheres`: the maximum principle.
* `FarTopology.ConformalBlocks.norm_le_discExterior_of_coeff`: from the coefficients.
-/

open Set Filter Metric CFT CFT.Propagation
open scoped Manifold ContDiff Topology

noncomputable section

namespace FarTopology.ConformalBlocks

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  {κ : Type*} [Finite κ] {P : InsertionData X κ} {r : ℝ}

/-- **The maximum principle off the discs.** -/
theorem norm_le_discExterior_of_spheres (hr : IsDiscRadius P r)
    (hx : ∀ y : X, ∃ i, P.point i ∈ connectedComponent y) (f : markedFunctions P) {B : ℝ}
    (hB : ∀ j, ∀ w : ℂ, ‖w‖ = r → ‖f.1 ((P.coord j).symm w)‖ ≤ B) {y : X}
    (hy : y ∈ discExterior P r) : ‖f.1 y‖ ≤ B := by
  have : LocallyConnectedSpace X := ChartedSpace.locallyConnectedSpace ℂ X
  have h2 : closedBall (0 : ℂ) r ⊆ closedBall 0 (2 * r) :=
    closedBall_subset_closedBall (by linarith [hr.pos])
  set C : Set X := ⋃ j, (P.coord j).symm '' closedBall 0 r
  have hC : IsClosed C := isClosed_iUnion_of_finite fun j =>
    ((isCompact_closedBall 0 r).image_of_continuousOn
      ((P.coord j).continuousOn_symm.mono (h2.trans (hr.subset_target j)))).isClosed
  have hpoint : ∀ i, P.point i ∈ C := fun i =>
    mem_iUnion.2 ⟨i, 0, mem_closedBall_self hr.pos.le, coord_symm_zero P i⟩
  have hsub : Cᶜ ⊆ discExterior P r :=
    compl_subset_compl.2 (iUnion_mono fun j => image_mono ball_subset_closedBall)
  have hmd : ∀ z ∈ discExterior P r, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f.1 z := fun z hz =>
    f.2.1 z fun ⟨i, hi⟩ => point_notMem_discExterior hr i (hi ▸ hz)
  have hcont : ContinuousOn f.1 (discExterior P r) := fun z hz =>
    (hmd z hz).continuousAt.continuousWithinAt
  obtain ⟨z₀, hz₀, hmax⟩ := (isCompact_discExterior hr).exists_isMaxOn ⟨y, hy⟩ hcont.norm
  refine (hmax hy).trans (show ‖f.1 z₀‖ ≤ B from ?_)
  -- it is enough that the maximum is attained on a circle
  suffices ∃ z ∈ discExterior P r ∩ C, ‖f.1 z‖ = ‖f.1 z₀‖ by
    obtain ⟨z, ⟨hzK, hzC⟩, hz⟩ := this
    obtain ⟨j, w, hw, rfl⟩ := mem_iUnion.1 hzC
    rw [← hz]
    refine hB j w (le_antisymm (mem_closedBall_zero_iff.1 hw) (le_of_not_gt fun h => hzK ?_))
    exact mem_iUnion.2 ⟨j, w, mem_ball_zero_iff.2 h, rfl⟩
  by_cases hz₀C : z₀ ∈ C
  · exact ⟨z₀, ⟨hz₀, hz₀C⟩, rfl⟩
  set V := connectedComponentIn Cᶜ z₀
  have hVsub : V ⊆ Cᶜ := connectedComponentIn_subset _ _
  have hVo : IsOpen V := hC.isOpen_compl.connectedComponentIn
  have heq := MDifferentiableOn.norm_eqOn_of_isPreconnected_of_isMaxOn (I := 𝓘(ℂ))
    (fun z hz => (hmd z (hsub (hVsub hz))).mdifferentiableWithinAt)
    isPreconnected_connectedComponentIn hVo (mem_connectedComponentIn hz₀C)
    (hmax.on_subset fun z hz => hsub (hVsub hz))
  obtain ⟨z, hzV, hzC⟩ : ∃ z ∈ closure V, z ∈ C := by
    by_contra hne
    simp only [not_exists, not_and] at hne
    have hclosed : IsClosed V := closure_subset_iff_isClosed.1 fun z hz => by
      have hconn : IsPreconnected (closure V) := isPreconnected_connectedComponentIn.closure
      exact hconn.subset_connectedComponentIn (subset_closure (mem_connectedComponentIn hz₀C))
        (fun x hx => hne x hx) hz
    obtain ⟨i, hi⟩ := hx z₀
    exact hVsub ((IsClopen.connectedComponent_subset ⟨hclosed, hVo⟩
      (mem_connectedComponentIn hz₀C)) hi) (hpoint i)
  have hK : IsClosed (discExterior P r) := (isCompact_discExterior hr).isClosed
  have hcl : closure V ⊆ discExterior P r := closure_minimal (hVsub.trans hsub) hK
  refine ⟨z, ⟨hcl hzV, hzC⟩, ?_⟩
  have := EqOn.of_subset_closure heq (hcont.norm.mono hcl) continuousOn_const subset_closure
    subset_rfl hzV
  simpa using this

/-- **From the coefficients**: with poles of order at most `n` and coefficients bounded by
`B ρ ^ (-k)`, `r < ρ`, the values are bounded on the exterior. -/
theorem norm_le_discExterior_of_coeff (hr : IsDiscRadius P r)
    (hx : ∀ y : X, ∃ i, P.point i ∈ connectedComponent y) (f : markedFunctions P) {n : ℕ}
    {B ρ : ℝ} (hρ : r < ρ)
    (hpole : ∀ j, ∀ k < -(n : ℤ), (expansionHom P f j).coeff k = 0)
    (hB : ∀ j (k : ℤ), ‖(expansionHom P f j).coeff k‖ ≤ B * ρ ^ (-k)) {y : X}
    (hy : y ∈ discExterior P r) : ‖f.1 y‖ ≤ B * (ρ / r) ^ n / (1 - r / ρ) := by
  refine norm_le_discExterior_of_spheres hr hx f (fun j w hw => ?_) hy
  have hρ0 : 0 < ρ := hr.pos.trans hρ
  have hq : r / ρ < 1 := (div_lt_one hρ0).2 hρ
  have hs := hasSum_expansionHom hr f j (w := w) (mem_ball_zero_iff.2 (by linarith [hr.pos]))
    (norm_pos_iff.1 (by linarith [hr.pos]))
  have hinj : Function.Injective fun i : ℕ => (i : ℤ) - n := fun a b h => by
    simpa using h
  rw [← hinj.hasSum_iff] at hs
  · refine hs.norm_le_of_bounded ((hasSum_geometric_of_lt_one
      (div_nonneg hr.pos.le hρ0.le) hq).mul_left (B * (ρ / r) ^ n)) fun i => ?_
    simp only [Function.comp_apply, norm_mul, norm_zpow, hw]
    refine (mul_le_mul_of_nonneg_right (hB j _) (zpow_nonneg hr.pos.le _)).trans_eq ?_
    rw [mul_assoc, mul_assoc, zpow_neg, ← div_eq_inv_mul, ← div_zpow, zpow_sub₀
      (div_ne_zero hr.pos.ne' hρ0.ne'), zpow_natCast, zpow_natCast, div_eq_mul_inv _ ((r / ρ) ^ n),
      ← inv_pow, inv_div, mul_comm ((r / ρ) ^ i)]
  · intro k hk
    rw [hpole j k (not_le.1 fun h => hk ⟨(k + n).toNat, by simp only; omega⟩), zero_mul]

end FarTopology.ConformalBlocks

end
