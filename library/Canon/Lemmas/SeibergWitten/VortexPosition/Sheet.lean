/-
The positions of the zeros of solutions near a simple holomorphic curve.
-/
import Canon.Lemmas.SeibergWitten.VortexPosition.MomentLimit
import Canon.Lemmas.SeibergWitten.VortexPosition.ScaledLimit

/-!
# The positions of the zeros near a simple sheet

The zeros of solutions of the vortex equations near a simple holomorphic curve tend to the curve.
Divided by their largest distance from it, their positions tend to a solution of the linearised
equation.

## Main result

* `SeibergWitten.VortexPosition.exists_subseq_tendsto_zeros`
-/

open Complex EmbeddedContact Filter Metric Set
open StableMappingClass.Moduli (wirtingerBar)
open scoped ContDiff Topology

noncomputable section

namespace SeibergWitten.VortexPosition

variable {K κ : ℝ} {J : ℕ → ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {L : ℕ → ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ}
  {ρ δ : ℕ → ℝ} {w : ℕ → ℂ × ℂ → ℂ} {A : ℕ → ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} (hκ : 0 < κ)
  (hρ : Tendsto ρ atTop atTop) (hJ : ∀ n, IsAlongAxis (J n) K)
  (hL : ∀ n ζ x, ‖ζ‖ < 2 → L n (ζ, 0) (I • x) = I • L n (ζ, 0) x)
  (h : ∀ n, IsNearAxis (J n) K (2 * κ * ρ n ^ 2) (δ n) (w n) (A n))
  (ht : ∀ n, HasVortexTrace (L n) K (2 * κ * ρ n ^ 2) (ball 0 2) (w n) (A n))
  (hδ : Tendsto δ atTop (𝓝 0)) (hδρ : ∀ n, 1 ≤ K * δ n * ρ n)

include hκ hρ hJ hL h ht hδ hδρ

/-- **The positions of the zeros** near a simple sheet, divided by their largest distance from it,
tend to a solution of the linearised equation. -/
theorem exists_subseq_tendsto_zeros {N : ℂ → ℂ →L[ℝ] ℂ} (hN : ContDiffOn ℝ ∞ N (ball 0 1))
    (hJN : ∀ s < 1, TendstoUniformlyOn
      (fun n (x : ℂ × ℂ) => I / 2 * (fderiv ℝ (J n) (x.1, 0) (0, x.2) (1, 0)).2)
      (fun x => N x.1 x.2) atTop (closedBall 0 s ×ˢ closedBall 0 1)) :
    ∃ (φ : ℕ → ℕ) (g : ℂ → ℂ), StrictMono φ ∧ ContDiffOn ℝ ∞ g (ball 0 1) ∧
      (∀ ζ ∈ ball (0 : ℂ) 1, ‖g ζ‖ ≤ 1 ∧ wirtingerBar g ζ = N ζ (g ζ)) ∧
      ∀ s < 1, ∀ η > 0, ∀ᶠ n in atTop, ∀ ζ ∈ closedBall (0 : ℂ) s,
        (∃ z ∈ ball (0 : ℂ) 1, w (φ n) (ζ, z) = 0) ∧ ∀ z ∈ ball (0 : ℂ) 1, w (φ n) (ζ, z) = 0 →
          ‖z - δ (φ n) * g ζ‖ ≤ η * δ (φ n) := by
  obtain ⟨φ, g, hφ, hg, hgN, hφg⟩ := exists_subseq_tendsto_zeroMoment hκ hρ hJ h hδ hδρ hN hJN
  obtain ⟨C, hC, h1⟩ := exists_exists_eq_zero K
  obtain ⟨c, hc, h2⟩ := exists_eventually_isNearAxis hκ hρ h hδρ
  have hr : Tendsto (fun n => 2 * κ * ρ n ^ 2) atTop atTop :=
    ((tendsto_pow_atTop two_ne_zero).comp hρ).const_mul_atTop (by positivity)
  have hδC : Tendsto (fun n => C * δ n) atTop (𝓝 0) := by simpa using hδ.const_mul C
  have h3 : ∀ s < 1, ∀ η > 0, ∀ᶠ n in atTop, ∀ ζ ∈ closedBall (0 : ℂ) s,
      (∃ z ∈ ball (0 : ℂ) 1, w (φ n) (ζ, z) = 0) ∧ ∀ z ∈ ball (0 : ℂ) 1, w (φ n) (ζ, z) = 0 →
        ‖z - δ (φ n) * g ζ‖ ≤ η * δ (φ n) := by
    intro s hs η hη
    have h4 := eventually_norm_sub_zeroMoment_le hκ hρ hJ hL h ht hδ hδρ hs
      (show 0 < η / (2 * (|K| + 1)) by positivity)
    filter_upwards [hφ.tendsto_atTop.eventually h4, hφ.tendsto_atTop.eventually h2,
      hφ.tendsto_atTop.eventually (hr.eventually_ge_atTop C),
      hφ.tendsto_atTop.eventually (hδC.eventually_le_const one_pos),
      Metric.tendstoUniformlyOn_iff.1 (hφg s hs) (η / 2) (by positivity)]
      with n h4 ⟨hn, hδn, _, _⟩ h6 h7 h8 ζ hζ
    refine ⟨h1 _ _ _ _ _ h6 h7 (hJ _) (h _) ζ (closedBall_subset_ball hs hζ), fun z hz hz0 => ?_⟩
    have h9 := h4 ζ hζ z hz hz0
    have h10 := h8 ζ hζ
    have h11 : ‖zeroMoment (w (φ n)) (A (φ n)) ζ - δ (φ n) * g ζ‖ ≤ η / 2 * δ (φ n) := by
      have h12 : zeroMoment (w (φ n)) (A (φ n)) ζ - δ (φ n) * g ζ =
          δ (φ n) • ((δ (φ n))⁻¹ • zeroMoment (w (φ n)) (A (φ n)) ζ - g ζ) := by
        rw [smul_sub, smul_inv_smul₀ hδn.ne', real_smul]
      rw [h12, norm_smul, Real.norm_of_nonneg hδn.le, mul_comm, ← dist_eq_norm, dist_comm]
      exact mul_le_mul_of_nonneg_right h10.le hδn.le
    have h12 : ‖z - zeroMoment (w (φ n)) (A (φ n)) ζ‖ ≤ η / 2 * δ (φ n) := by
      have h13 : 1 ≤ (|K| + 1) * δ (φ n) * ρ (φ n) := by
        refine (hδρ (φ n)).trans ?_
        gcongr
        linarith [le_abs_self K]
      rw [le_div_iff₀ (by positivity)] at h9
      have h14 := mul_le_mul_of_nonneg_left h9 hδn.le
      have h15 := le_mul_of_one_le_left (norm_nonneg (z - zeroMoment (w (φ n)) (A (φ n)) ζ)) h13
      linarith
    have h13 := norm_sub_le_norm_sub_add_norm_sub z (zeroMoment (w (φ n)) (A (φ n)) ζ)
      (δ (φ n) * g ζ)
    linarith
  refine ⟨φ, g, hφ, hg, fun ζ hζ => ⟨le_of_forall_pos_le_add fun η hη => ?_, hgN ζ hζ⟩, h3⟩
  obtain ⟨n, h4, -, hδn, -⟩ := ((h3 ‖ζ‖ (mem_ball_zero_iff.1 hζ) η hη).and
    (hφ.tendsto_atTop.eventually h2)).exists
  obtain ⟨⟨z, hz, hz0⟩, h5⟩ := h4 ζ (mem_closedBall_zero_iff.2 le_rfl)
  have h6 := (h (φ n)).norm_le (ζ, z) (mem_ball_zero_iff.2 (max_lt
    ((mem_ball_zero_iff.1 hζ).trans one_lt_two) ((mem_ball_zero_iff.1 hz).trans one_lt_two)))
    (by norm_num [hz0])
  have h7 := norm_sub_norm_le (δ (φ n) * g ζ) z
  rw [norm_sub_rev, norm_mul, norm_real, Real.norm_of_nonneg hδn.le] at h7
  have h8 := h5 z hz hz0
  refine le_of_mul_le_mul_left ?_ hδn
  linarith

end SeibergWitten.VortexPosition
