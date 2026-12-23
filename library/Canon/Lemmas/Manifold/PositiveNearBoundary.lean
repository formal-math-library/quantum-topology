/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Manifold.BoundaryTangentFlow
import Canon.Lemmas.Manifold.OutwardHalfSpace

/-!
# Functions near the boundary

A function that vanishes on the boundary of a manifold and decreases in an outward direction is
positive at the interior points near by.

## Main results

* `Manifold.eventually_pos_of_isOutwardPointing`.
-/

open Filter Set Topology
open scoped ContDiff Manifold

namespace Manifold

variable {n : ℕ} [NeZero n]

/-- Near a point of the boundary of a half-space a function is positive in the interior, if it
vanishes on the boundary and decreases in an outward direction. -/
private theorem eventually_pos_halfSpace {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : S = {x | 0 ≤ x 0}) {a u : EuclideanSpace ℝ (Fin n)}
    (ha : a 0 = 0) (hg : ContDiffWithinAt ℝ 1 g S a) (h0 : ∀ᶠ x in 𝓝 a, x 0 = 0 → g x = 0)
    (hu : u 0 < 0) (hd : fderivWithin ℝ g S a u < 0) : ∀ᶠ x in 𝓝 a, 0 < x 0 → 0 < g x := by
  have haS : a ∈ S := hS ▸ ha.ge
  have hSc : Convex ℝ S := by
    rw [hS]
    exact convex_halfSpace_ge (f := fun x : EuclideanSpace ℝ (Fin n) => x 0)
      (EuclideanSpace.proj (𝕜 := ℝ) 0).toLinearMap.isLinear 0
  have hSu : UniqueDiffOn ℝ S := by
    rw [hS, ← range_modelWithCornersEuclideanHalfSpace]
    exact (𝓡∂ n).uniqueDiffOn
  let D := fderivWithin ℝ g S a
  obtain ⟨ε, hε, hεu⟩ : ∃ ε > 0, ε * ‖u‖ < -D u :=
    ⟨-D u / (‖u‖ + 1), div_pos (neg_pos.2 hd) (by positivity), by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      exact mul_lt_mul_of_pos_left (lt_add_one _) (neg_pos.2 hd)⟩
  obtain ⟨r, hr, hrS⟩ : ∃ r > 0, ∀ x ∈ Metric.ball a r ∩ S, DifferentiableWithinAt ℝ g S x ∧
      ‖fderivWithin ℝ g S x - D‖ ≤ ε := by
    have h1 : ∀ᶠ x in 𝓝[S] a, DifferentiableWithinAt ℝ g S x := by
      have := hg.eventually (by simp)
      rw [insert_eq_of_mem haS] at this
      exact this.mono fun x hx => hx.differentiableWithinAt one_ne_zero
    have h2 : ∀ᶠ x in 𝓝[S] a, ‖fderivWithin ℝ g S x - D‖ ≤ ε := by
      have h := (hg.fderivWithin_right (m := 0) hSu (by simp) haS).continuousWithinAt
      filter_upwards [h.eventually (Metric.closedBall_mem_nhds _ hε)] with x hx
      exact (dist_eq_norm _ _).symm.trans_le hx
    obtain ⟨r, hr, h⟩ := Metric.mem_nhdsWithin_iff.1 (h1.and h2)
    exact ⟨r, hr, h⟩
  -- the projection to the boundary along the vector
  let π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x => x - (x 0 / u 0) • u
  have hπ0 (x) : π x 0 = 0 := by simp [π, div_mul_cancel₀ _ hu.ne]
  have hπ : Tendsto π (𝓝 a) (𝓝 a) := by
    have h : Continuous π := by fun_prop
    have h1 := h.tendsto a
    rwa [show π a = a by simp [π, ha]] at h1
  filter_upwards [Metric.ball_mem_nhds a hr, hπ.eventually (Metric.ball_mem_nhds a hr),
    hπ.eventually h0] with x hx hx' hx0 hx1
  have key := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le' (𝕜 := ℝ) (φ := D)
    (fun y hy => ((hrS y hy).1.hasFDerivWithinAt).mono inter_subset_right)
    (fun y hy => (hrS y hy).2) ((convex_ball a r).inter hSc) ⟨hx', hS ▸ (hπ0 x).ge⟩
    ⟨hx, hS ▸ hx1.le⟩
  have h1 : x - π x = (x 0 / u 0) • u := sub_sub_cancel _ _
  have h2 : x 0 / u 0 < 0 := div_neg_of_pos_of_neg hx1 hu
  rw [hx0 (hπ0 x), sub_zero, h1, map_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_neg h2, smul_eq_mul, abs_le] at key
  nlinarith [key.1, mul_pos_of_neg_of_neg h2 (sub_neg.2 hεu)]

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace n) W]
  [IsManifold (𝓡∂ n) ∞ W]

/-- **Near the boundary** a function is positive in the interior, if it vanishes on the boundary and
decreases in an outward direction. -/
theorem eventually_pos_of_isOutwardPointing {f : W → ℝ} {p : W}
    (hf : ContMDiffAt (𝓡∂ n) 𝓘(ℝ, ℝ) 1 f p)
    (h0 : ∀ᶠ w in 𝓝 p, (𝓡∂ n).IsBoundaryPoint w → f w = 0) {ν : TangentSpace (𝓡∂ n) p}
    (hν : IsOutwardPointing (𝓡∂ n) p ν) (hd : @id ℝ (mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) f p ν) < 0) :
    ∀ᶠ w in 𝓝 p, (𝓡∂ n).IsInteriorPoint w → 0 < f w := by
  obtain ⟨hp, hν0⟩ := (isOutwardPointing_iff_apply_zero_neg p ν).1 hν
  let φ := extChartAt (𝓡∂ n) p
  have hS := range_modelWithCornersEuclideanHalfSpace n
  have hb {w : W} (hw : w ∈ φ.source) : (𝓡∂ n).IsBoundaryPoint w ↔ φ w 0 = 0 :=
    isBoundaryPoint_iff_extChartAt_apply_zero hw
  have h0' : ∀ᶠ x in 𝓝 (φ p), x 0 = 0 → (f ∘ φ.symm) x = 0 := by
    have h := (continuousAt_extChartAt_symm (I := 𝓡∂ n) p).eventually
      ((extChartAt_to_inv (I := 𝓡∂ n) p).symm ▸ h0)
    filter_upwards [h, mem_nhdsWithin_iff_eventually.1 (extChartAt_target_mem_nhdsWithin p)]
      with x hx hxt hx0
    have hx1 : x ∈ φ.target := hxt (hS ▸ hx0.ge)
    exact hx ((hb (φ.map_target hx1)).2
      ((congrArg (fun y : EuclideanSpace ℝ (Fin n) => y 0) (φ.right_inv hx1)).trans hx0))
  have h := eventually_pos_halfSpace hS ((hb (mem_extChartAt_source p)).1 hp)
    (contMDiffAt_iff.1 hf).2 h0' hν0
    ((congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ => L ν)
      (hf.mdifferentiableAt one_ne_zero).mfderiv).symm.trans_lt hd)
  filter_upwards [(continuousAt_extChartAt p).eventually h,
    extChartAt_source_mem_nhds (I := 𝓡∂ n) p] with w hw hws hwi
  have h1 : φ w ∈ range (𝓡∂ n) := extChartAt_target_subset_range p (φ.map_source hws)
  refine (hw (lt_of_le_of_ne (hS.le h1) fun h => ?_)).trans_eq (congrArg f (φ.left_inv hws))
  exact (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint w).1 hwi ((hb hws).2 h.symm)

end Manifold
