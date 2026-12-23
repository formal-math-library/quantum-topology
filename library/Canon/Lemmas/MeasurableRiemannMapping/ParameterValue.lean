/-
Holomorphic dependence of the values of continuous solutions on the parameter.
-/
import Canon.Lemmas.MeasurableRiemannMapping.ParameterLimit
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# From averages to values

If continuous functions `u t` are locally bounded, uniformly in the parameter, and their integrals
against bounded functions of compact support are holomorphic in `t`, then their values are.
An open map takes its largest modulus on a closed disc at the boundary circle; this bounds a
solution everywhere by its values far out.

## Main results

* `MeasurableRiemann.norm_le_of_isOpenMap`.
* `MeasurableRiemann.differentiableOn_value_of_integral`.
* `MeasurableRiemann.differentiableOn_normalised`: the normalised solutions of a smooth family.
-/

open Complex ContinuousLinearMap Filter MeasureTheory Metric Set Topology
open scoped Convolution

noncomputable section

namespace MeasurableRiemann

/-- **The maximum principle for open maps**: on a closed disc the modulus of a continuous open map
is bounded by its bound on the boundary circle. -/
theorem norm_le_of_isOpenMap {F : ℂ → ℂ} (hF : Continuous F) (ho : IsOpenMap F) {r C : ℝ}
    (hC : ∀ z, ‖z‖ = r → ‖F z‖ ≤ C) {z : ℂ} (hz : ‖z‖ ≤ r) : ‖F z‖ ≤ C := by
  have hr : 0 ≤ r := (norm_nonneg z).trans hz
  obtain ⟨p, hp, hmax⟩ := (isCompact_closedBall (0 : ℂ) r).exists_isMaxOn
    ⟨z, mem_closedBall_zero_iff.2 hz⟩ hF.norm.continuousOn
  rw [mem_closedBall_zero_iff] at hp
  refine (hmax (mem_closedBall_zero_iff.2 hz)).trans ?_
  rcases hp.lt_or_eq with hlt | heq
  · show ‖F p‖ ≤ C
    by_contra hne
    push Not at hne
    have hpos : 0 < ‖F p‖ := by
      obtain ⟨q, hq⟩ : ∃ q : ℂ, ‖q‖ = r := ⟨r, by simp [abs_of_nonneg hr]⟩
      exact lt_of_le_of_lt ((norm_nonneg _).trans (hC q hq)) hne
    have himg : F '' ball (0 : ℂ) r ∈ 𝓝 (F p) :=
      (ho _ isOpen_ball).mem_nhds ⟨p, mem_ball_zero_iff.2 hlt, rfl⟩
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.1 himg
    set d : ℝ := ε / (2 * ‖F p‖)
    have hd : 0 < d := by positivity
    obtain ⟨q, hq, hFq⟩ := hsub (show F p + (d : ℂ) * F p ∈ ball (F p) ε from by
      rw [mem_ball, dist_self_add_left, norm_mul, norm_real, Real.norm_of_nonneg hd.le]
      simp only [d]
      field_simp
      linarith)
    have h1 : ‖F q‖ ≤ ‖F p‖ := hmax (ball_subset_closedBall hq)
    rw [hFq, show F p + (d : ℂ) * F p = ((1 + d : ℝ) : ℂ) * F p by push_cast; ring, norm_mul,
      norm_real, Real.norm_of_nonneg (by positivity)] at h1
    nlinarith
  · exact hC p heq

/-- **Values from averages.** If the `u t` are continuous and locally bounded uniformly in `t`,
and their integrals against bounded measurable functions of compact support depend holomorphically
on `t`, then so does each value `u t z`. -/
theorem differentiableOn_value_of_integral {U : Set ℂ} (hU : IsOpen U) {u : ℂ → ℂ → ℂ}
    (hcont : ∀ t ∈ U, Continuous (u t))
    (hb : ∀ t ∈ U, ∃ δ > 0, ∃ M : ℝ, ∀ s ∈ ball t δ ∩ U, ∀ x, ‖u s x‖ ≤ M)
    (hint : ∀ h : ℂ → ℂ, Measurable h → (∃ c : ℝ, ∀ x, ‖h x‖ ≤ c) → HasCompactSupport h →
      DifferentiableOn ℂ (fun t => ∫ x, h x * u t x) U)
    (z : ℂ) : DifferentiableOn ℂ (fun t => u t z) U := by
  let φ : ℕ → ContDiffBump (0 : ℂ) := fun n =>
    { rIn := 1 / (2 * ((n : ℝ) + 1))
      rOut := 1 / ((n : ℝ) + 1)
      rIn_pos := by positivity
      rIn_lt_rOut := one_div_lt_one_div_of_lt (by positivity)
        (by linarith [n.cast_nonneg (α := ℝ)]) }
  let h : ℕ → ℂ → ℂ := fun n x => (((φ n).normed volume (z - x) : ℝ) : ℂ)
  have hhc : ∀ n, Continuous (h n) := fun n =>
    continuous_ofReal.comp ((φ n).continuous_normed.comp (continuous_const.sub continuous_id))
  have hhs : ∀ n, HasCompactSupport (h n) := fun n =>
    ((φ n).hasCompactSupport_normed.comp_homeomorph (Homeomorph.subLeft z)).comp_left
      (g := ((↑) : ℝ → ℂ)) ofReal_zero
  have heq : ∀ n t, ∫ x, h n x * u t x =
      ((φ n).normed volume ⋆[lsmul ℝ ℝ, volume] u t) z := fun n t => by
    rw [convolution_eq_swap]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp [h, real_smul]
  refine differentiableOn_of_tendsto_of_locally_bounded hU
    (F := fun n t => ((φ n).normed volume ⋆[lsmul ℝ ℝ, volume] u t) z) (fun n => ?_) ?_
    fun t ht => ContDiffBump.convolution_tendsto_right_of_continuous
      (tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop
        (𝓝 0)) (hcont t ht) z
  · simp only [← heq]
    obtain ⟨c, hc⟩ := (hhc n).bounded_above_of_compact_support (hhs n)
    exact hint (h n) (hhc n).measurable ⟨c, hc⟩ (hhs n)
  · intro t ht
    obtain ⟨δ, hδ, M, hM⟩ := hb t ht
    refine ⟨δ, hδ, M, fun n s hs => ?_⟩
    rw [convolution_def]
    refine (norm_integral_le_of_norm_le (((φ n).integrable_normed (μ := volume)).mul_const M)
      (ae_of_all _ fun x => ?_)).trans_eq (by
        rw [integral_mul_const, (φ n).integral_normed, one_mul])
    rw [lsmul_apply, norm_smul, Real.norm_of_nonneg ((φ n).nonneg_normed x)]
    exact mul_le_mul_of_nonneg_left (hM s hs _) ((φ n).nonneg_normed x)

/-- **Holomorphic dependence of normalised smooth solutions.** Let `F t` be injective continuous
open maps of the plane, at locally uniformly bounded distance from the identity far out, equal
almost everywhere to `z + u t z`. If the integrals of `u t` against bounded measurable functions of
compact support are holomorphic in `t`, then so are the values of `F t` normalised at `0` and
`1`. -/
theorem differentiableOn_normalised {U : Set ℂ} (hU : IsOpen U) {F u : ℂ → ℂ → ℂ}
    (hcont : ∀ t ∈ U, Continuous (F t)) (hopen : ∀ t ∈ U, IsOpenMap (F t))
    (hinj : ∀ t ∈ U, Function.Injective (F t))
    (hae : ∀ t ∈ U, ∀ᵐ z, F t z - z = u t z)
    (hfar : ∀ t ∈ U, ∃ δ > 0, ∃ R C : ℝ, 0 ≤ R ∧
      ∀ s ∈ ball t δ ∩ U, ∀ z : ℂ, R ≤ ‖z‖ → ‖F s z - z‖ ≤ C)
    (hint : ∀ h : ℂ → ℂ, Measurable h → (∃ c : ℝ, ∀ x, ‖h x‖ ≤ c) → HasCompactSupport h →
      DifferentiableOn ℂ (fun t => ∫ x, h x * u t x) U)
    (z : ℂ) : DifferentiableOn ℂ (fun t => (F t z - F t 0) / (F t 1 - F t 0)) U := by
  have hd : ∀ w : ℂ, DifferentiableOn ℂ (fun t => F t w - w) U := by
    refine differentiableOn_value_of_integral hU (u := fun t x => F t x - x)
      (fun t ht => (hcont t ht).sub continuous_id) (fun t ht => ?_) fun h hm hb hc => ?_
    · obtain ⟨δ, hδ, R, C, hR, hC⟩ := hfar t ht
      refine ⟨δ, hδ, R + C + R, fun s hs x => ?_⟩
      have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC s hs R (by simp [abs_of_nonneg hR]))
      rcases le_total R ‖x‖ with h | h
      · exact (hC s hs x h).trans (by linarith)
      · have h1 : ‖F s x‖ ≤ R + C := norm_le_of_isOpenMap (hcont s hs.2) (hopen s hs.2)
          (fun w hw => (norm_le_norm_add_norm_sub' _ w).trans
            (add_le_add hw.le (hC s hs w hw.ge))) h
        exact (norm_sub_le _ _).trans (add_le_add h1 h)
    · refine (hint h hm hb hc).congr fun t ht => integral_congr_ae ?_
      filter_upwards [hae t ht] with x hx
      rw [hx]
  have hF : ∀ w : ℂ, DifferentiableOn ℂ (fun t => F t w) U := fun w =>
    ((hd w).add_const w).congr fun t _ => (sub_add_cancel _ _).symm
  exact ((hF z).sub (hF 0)).div ((hF 1).sub (hF 0)) fun t ht =>
    sub_ne_zero.2 fun h => one_ne_zero (hinj t ht h)

end MeasurableRiemann
