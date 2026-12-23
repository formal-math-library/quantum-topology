/-
The Wirtinger derivative `∂̄` is onto on smooth functions of the plane.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Plane
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# The operator `∂̄` on the plane

Every smooth function on the plane is `∂̄u` for a smooth function `u`, whatever its growth.  The
function is cut into pieces with compact support.  The solutions for the pieces are holomorphic on
large discs, and after subtracting polynomials their sum converges.

## Main result

* `SeibergWitten.PlaneVortex.exists_contDiff_wirtingerBar_eq`: the solution.
-/

open Complex Set Filter Metric StableMappingClass.Moduli
open scoped ContDiff Topology NNReal

noncomputable section

namespace SeibergWitten.PlaneVortex

/-- A holomorphic function on a disc is approximated by entire functions on smaller discs. -/
private theorem exists_differentiable_norm_sub_le {f : ℂ → ℂ} {r R ε : ℝ}
    (hf : DifferentiableOn ℂ f (ball 0 R)) (hr : r < R) (hε : 0 < ε) :
    ∃ p : ℂ → ℂ, Differentiable ℂ p ∧ ∀ z, ‖z‖ < r → ‖f z - p z‖ ≤ ε := by
  rcases le_or_gt r 0 with h0 | h0
  · exact ⟨0, differentiable_const 0, fun z hz => absurd (norm_nonneg z) (hz.trans_le h0).not_ge⟩
  obtain ⟨s, hrs, hsR⟩ := exists_between hr
  lift r to ℝ≥0 using h0.le
  lift s to ℝ≥0 using h0.le.trans hrs.le
  have h1 := (hf.mono (closedBall_subset_ball hsR)).hasFPowerSeriesOnBall (NNReal.coe_pos.1
    (h0.trans hrs))
  obtain ⟨n, hn⟩ := (Metric.tendstoUniformlyOn_iff.1 (h1.tendstoUniformlyOn'
    (ENNReal.coe_lt_coe.2 (NNReal.coe_lt_coe.1 hrs))) ε hε).exists
  refine ⟨fun z => (cauchyPowerSeries f 0 s).partialSum n (z - 0), ?_, fun z hz => ?_⟩
  · simp only [FormalMultilinearSeries.partialSum, FormalMultilinearSeries.apply_eq_pow_smul_coeff]
    fun_prop
  · exact (dist_eq_norm (f z) _).symm.trans_le (hn z (mem_ball_zero_iff.2 hz)).le

/-- **Every smooth function on the plane is `∂̄u`** for a smooth function `u`. -/
theorem exists_contDiff_wirtingerBar_eq {σ : ℂ → ℂ} (hσ : ContDiff ℝ ∞ σ) :
    ∃ u : ℂ → ℂ, ContDiff ℝ ∞ u ∧ ∀ z, wirtingerBar u z = σ z := by
  let χ (n : ℕ) : ContDiffBump (0 : ℂ) := ⟨n + 1, n + 2, by positivity, by linarith⟩
  choose u hu hu' _ using fun n : ℕ => exists_wirtingerBar_eq (σ := fun z => (χ n z : ℂ) * σ z)
    ((ofRealCLM.contDiff.comp (χ n).contDiff).mul hσ)
    ((χ n).hasCompactSupport.comp_left (g := ((↑) : ℝ → ℂ)) ofReal_zero).mul_right
  have h1 (n : ℕ) {z : ℂ} (hz : ‖z‖ < n + 1) : wirtingerBar (u n) z = σ z := by
    rw [hu', (χ n).one_of_mem_closedBall (mem_closedBall_zero_iff.2 hz.le), ofReal_one, one_mul]
  have h2 (n : ℕ) : DifferentiableOn ℂ (fun z => u (n + 1) z - u n z) (ball 0 (n + 1)) := by
    intro z hz
    have h3 (m : ℕ) : DifferentiableAt ℝ (u m) z := (hu m).differentiable (by simp) z
    have h4 : ‖z‖ < n + 1 := mem_ball_zero_iff.1 hz
    refine (differentiableAt_of_wirtingerBar_eq_zero ((h3 _).sub (h3 _)) ?_).differentiableWithinAt
    have h5 : u (n + 1) - u n = fun z => u (n + 1) z + -1 * u n z :=
      funext fun z => by rw [Pi.sub_apply, neg_one_mul, sub_eq_add_neg]
    rw [h5, (wirtinger_add (h3 _) ((h3 n).const_mul (-1))).2, (wirtinger_const_mul (-1) (h3 n)).2,
      h1 n h4, h1 (n + 1) (h4.trans (by push_cast; linarith))]
    ring
  choose p hp hp' using fun n : ℕ => exists_differentiable_norm_sub_le (h2 n)
    (lt_add_one (n : ℝ)) (show (0 : ℝ) < (1 / 2) ^ n by positivity)
  let v (n : ℕ) (z : ℂ) : ℂ := u (n + 1) z - u n z - p n z
  have hv (N : ℕ) : DifferentiableOn ℂ (fun z => ∑' n, v (n + N) z) (ball 0 N) := by
    refine differentiableOn_tsum_of_summable_norm (u := fun n => (1 / 2) ^ (n + N)) ?_ (fun n => ?_)
      isOpen_ball fun n z hz => hp' (n + N) z ?_
    · exact (summable_nat_add_iff N).2 summable_geometric_two
    · refine ((h2 (n + N)).mono (ball_subset_ball ?_)).sub (hp _).differentiableOn
      push_cast
      linarith [n.cast_nonneg (α := ℝ)]
    · exact (mem_ball_zero_iff.1 hz).trans_le (by push_cast; linarith [n.cast_nonneg (α := ℝ)])
  have hsum (N : ℕ) {z : ℂ} (hz : ‖z‖ < N) : u 0 z + ∑' n, v n z =
      u N z + ((∑' n, v (n + N) z) - ∑ n ∈ Finset.range N, p n z) := by
    have h3 : Summable fun n => v n z := by
      refine (summable_nat_add_iff N).1 (Summable.of_norm_bounded (g := fun n => (1 / 2) ^ (n + N))
        ((summable_nat_add_iff N).2 summable_geometric_two) fun n => hp' (n + N) z ?_)
      exact hz.trans_le (by push_cast; linarith [n.cast_nonneg (α := ℝ)])
    rw [← h3.sum_add_tsum_nat_add N, Finset.sum_sub_distrib, Finset.sum_range_sub fun n => u n z]
    ring
  have key (z : ℂ) : ∃ N : ℕ, ‖z‖ < N ∧ ∃ g : ℂ → ℂ, DifferentiableAt ℂ g z ∧ ContDiffAt ℝ ∞ g z ∧
      (fun z => u 0 z + ∑' n, v n z) =ᶠ[𝓝 z] fun z => u N z + g z := by
    obtain ⟨N, hN⟩ := exists_nat_gt ‖z‖
    have h3 : DifferentiableOn ℂ (fun z => (∑' n, v (n + N) z) - ∑ n ∈ Finset.range N, p n z)
        (ball 0 N) := (hv N).sub (DifferentiableOn.fun_sum fun n _ => (hp n).differentiableOn)
    have h4 : ball (0 : ℂ) N ∈ 𝓝 z := isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hN)
    exact ⟨N, hN, _, h3.differentiableAt h4,
      ((h3.contDiffOn isOpen_ball).restrict_scalars ℝ).contDiffAt h4,
      eventually_of_mem h4 fun w hw => hsum N (mem_ball_zero_iff.1 hw)⟩
  refine ⟨fun z => u 0 z + ∑' n, v n z, contDiff_iff_contDiffAt.2 fun z => ?_, fun z => ?_⟩
  · obtain ⟨N, -, g, -, hg, h⟩ := key z
    exact ((hu N).contDiffAt.add hg).congr_of_eventuallyEq h
  · obtain ⟨N, hN, g, hg, -, h⟩ := key z
    rw [(wirtinger_congr h).2, (wirtinger_add ((hu N).differentiable (by simp) z)
      (hg.restrictScalars ℝ)).2, (wirtinger_of_differentiableAt hg).2, add_zero,
      h1 N (hN.trans (lt_add_one _))]

end SeibergWitten.PlaneVortex
