import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.Connected.Clopen

/-!
# Pieces of the open unit disc

The open unit disc of `ℂ` without its centre is connected.  Without its real points it falls
into the two open half discs, above and below the real axis, and these are its connected
components.

## Main statements

* `Set.prod_eq_sep_fst`: for `A ⊆ s` the product `A × t` consists of the points of `s × t`
  whose first coordinate is in `A`.
* `Complex.isPreconnected_ball_diff_zero`: the punctured open unit disc is connected.
* `Complex.connectedComponentIn_ball_im_ne_zero_of_pos`,
  `Complex.connectedComponentIn_ball_im_ne_zero_of_neg`: the connected component of a point of
  the open unit disc without its real points is the open half disc on the side of the point.
-/

open Set

/-- For `A ⊆ s` the product `A × t` consists of the points of `s × t` whose first coordinate is
in `A`. -/
theorem Set.prod_eq_sep_fst {α β : Type*} {A s : Set α} (t : Set β) (h : A ⊆ s) :
    A ×ˢ t = {x ∈ s ×ˢ t | x.1 ∈ A} := by
  ext x
  exact ⟨fun hx => ⟨⟨h hx.1, hx.2⟩, hx.1⟩, fun hx => ⟨hx.2, hx.1.2⟩⟩

namespace Complex

/-- The open unit disc without its centre is connected. -/
theorem isPreconnected_ball_diff_zero : IsPreconnected (Metric.ball (0 : ℂ) 1 \ {0}) := by
  have himage : Metric.ball (0 : ℂ) 1 \ {0} =
      (fun x : ℝ × ℝ => (x.1 : ℂ) * exp (x.2 * I)) '' (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) := by
    ext z
    simp only [mem_sdiff, Metric.mem_ball, dist_zero_right, mem_singleton_iff, mem_image, mem_prod,
      mem_Ioo, mem_univ, and_true, Prod.exists]
    constructor
    · rintro ⟨hz, hz0⟩
      exact ⟨‖z‖, arg z, ⟨norm_pos_iff.2 hz0, hz⟩, norm_mul_exp_arg_mul_I z⟩
    · rintro ⟨r, θ, ⟨hr0, hr1⟩, rfl⟩
      refine ⟨?_, mul_ne_zero (ofReal_ne_zero.2 hr0.ne') (exp_ne_zero _)⟩
      rwa [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg hr0.le]
  rw [himage]
  exact (isPreconnected_Ioo.prod isPreconnected_univ).image _ (by fun_prop)

/-- The open half disc above the real axis is connected. -/
theorem isPreconnected_ball_im_pos : IsPreconnected {z : ℂ | ‖z‖ < 1 ∧ 0 < z.im} := by
  have h : {z : ℂ | ‖z‖ < 1 ∧ 0 < z.im} = Metric.ball (0 : ℂ) 1 ∩ {z | 0 < z.im} := by
    ext z
    simp
  rw [h]
  exact ((convex_ball (0 : ℂ) 1).inter (convex_halfSpace_im_gt 0)).isPreconnected

/-- The open half disc below the real axis is connected. -/
theorem isPreconnected_ball_im_neg : IsPreconnected {z : ℂ | ‖z‖ < 1 ∧ z.im < 0} := by
  have h : {z : ℂ | ‖z‖ < 1 ∧ z.im < 0} = Metric.ball (0 : ℂ) 1 ∩ {z | z.im < 0} := by
    ext z
    simp
  rw [h]
  exact ((convex_ball (0 : ℂ) 1).inter (convex_halfSpace_im_lt 0)).isPreconnected

/-- In the open unit disc without its real points, the connected component of a point above the
real axis is the open half disc above the real axis. -/
theorem connectedComponentIn_ball_im_ne_zero_of_pos {z : ℂ} (hz : ‖z‖ < 1) (him : 0 < z.im) :
    connectedComponentIn {w : ℂ | ‖w‖ < 1 ∧ w.im ≠ 0} z = {w : ℂ | ‖w‖ < 1 ∧ 0 < w.im} := by
  apply Subset.antisymm
  · intro w hw
    have hwS := connectedComponentIn_subset _ _ hw
    refine ⟨hwS.1, lt_of_not_ge fun hle => ?_⟩
    have hzC : z ∈ connectedComponentIn {w : ℂ | ‖w‖ < 1 ∧ w.im ≠ 0} z :=
      mem_connectedComponentIn ⟨hz, him.ne'⟩
    obtain ⟨c, hc, hc0⟩ := isPreconnected_connectedComponentIn.intermediate_value hw hzC
      continuous_im.continuousOn ⟨hle, him.le⟩
    exact (connectedComponentIn_subset _ _ hc).2 hc0
  · exact isPreconnected_ball_im_pos.subset_connectedComponentIn ⟨hz, him⟩
      fun w hw => ⟨hw.1, hw.2.ne'⟩

/-- In the open unit disc without its real points, the connected component of a point below the
real axis is the open half disc below the real axis. -/
theorem connectedComponentIn_ball_im_ne_zero_of_neg {z : ℂ} (hz : ‖z‖ < 1) (him : z.im < 0) :
    connectedComponentIn {w : ℂ | ‖w‖ < 1 ∧ w.im ≠ 0} z = {w : ℂ | ‖w‖ < 1 ∧ w.im < 0} := by
  apply Subset.antisymm
  · intro w hw
    have hwS := connectedComponentIn_subset _ _ hw
    refine ⟨hwS.1, lt_of_not_ge fun hle => ?_⟩
    have hzC : z ∈ connectedComponentIn {w : ℂ | ‖w‖ < 1 ∧ w.im ≠ 0} z :=
      mem_connectedComponentIn ⟨hz, him.ne⟩
    obtain ⟨c, hc, hc0⟩ := isPreconnected_connectedComponentIn.intermediate_value hzC hw
      continuous_im.continuousOn ⟨him.le, hle⟩
    exact (connectedComponentIn_subset _ _ hc).2 hc0
  · exact isPreconnected_ball_im_neg.subset_connectedComponentIn ⟨hz, him⟩
      fun w hw => ⟨hw.1, hw.2.ne⟩

end Complex
