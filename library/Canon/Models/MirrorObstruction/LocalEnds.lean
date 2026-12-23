import Canon.Models.MirrorObstruction.OppositeEnds
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Canon.Topology.Knot.ColoredJones.KauffmanBracket

noncomputable section

namespace KauffmanBracketSanity

open Set Function unitInterval Topology Filter Metric
open scoped ContDiff

namespace Degree3

/-- A point of `ℝ × ℝ × ℝ` of sup norm at most `1` lies in the cube `[-1,1]³`. -/
lemma mem_cube_of_norm_le {v : ℝ × ℝ × ℝ} (h : ‖v‖ ≤ 1) : v ∈ Icc (-1 : ℝ × ℝ × ℝ) 1 := by
  have h1 := (norm_fst_le v).trans h
  have h2 := (norm_fst_le v.2).trans ((norm_snd_le v).trans h)
  have h3 := (norm_snd_le v.2).trans ((norm_snd_le v).trans h)
  rw [Real.norm_eq_abs, abs_le] at h1 h2 h3
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    simp only [Prod.fst_neg, Prod.snd_neg, Prod.fst_one, Prod.snd_one] <;> linarith

/-- A map of `ℝ × ℝ × ℝ` that is `C²` on an open set containing the cube agrees, near every
point of the cube, with a `C²` map of the whole space (the map times a smooth cut-off). -/
theorem exists_contDiff_eventuallyEq {W : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {U : Set (ℝ × ℝ × ℝ)}
    (hU : IsOpen U) (hcU : Icc (-1 : ℝ × ℝ × ℝ) 1 ⊆ U) (hW : ContDiffOn ℝ 2 W U) :
    ∃ W' : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, ContDiff ℝ 2 W' ∧
      ∀ x ∈ Icc (-1 : ℝ × ℝ × ℝ) 1, W' =ᶠ[𝓝 x] W := by
  obtain ⟨ε, hε, hεU⟩ := (isCompact_closedBall (0 : ℝ × ℝ × ℝ) 1).exists_thickening_subset_open
    hU (fun v hv => hcU (mem_cube_of_norm_le (mem_closedBall_zero_iff.1 hv)))
  rw [thickening_closedBall hε zero_le_one] at hεU
  let c : ContDiffBump (0 : ℝ × ℝ × ℝ) :=
    { rIn := 1 + ε / 4, rOut := 1 + ε / 2, rIn_pos := by positivity,
      rIn_lt_rOut := by linarith }
  refine ⟨fun x => c x • W x, ?_, fun x hx => ?_⟩
  · refine contDiff_iff_contDiffAt.2 fun x => ?_
    by_cases hx : ‖x‖ < ε + 1
    · have hxU : U ∈ 𝓝 x := hU.mem_nhds (hεU (mem_ball_zero_iff.2 hx))
      exact (c.contDiffAt (n := 2)).smul (hW.contDiffAt hxU)
    · have ho : IsOpen {y : ℝ × ℝ × ℝ | 1 + ε / 2 < ‖y‖} :=
        isOpen_lt continuous_const continuous_norm
      have hz : (fun y => c y • W y) =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [ho.mem_nhds (show 1 + ε / 2 < ‖x‖ by linarith [not_lt.1 hx])] with y hy
        have : c y = 0 := by
          rw [← Function.notMem_support, c.support_eq, mem_ball_zero_iff]
          exact not_lt.2 (le_of_lt hy)
        simp [this]
      exact contDiffAt_const.congr_of_eventuallyEq hz
  · have hb : ball (0 : ℝ × ℝ × ℝ) (1 + ε / 4) ∈ 𝓝 x :=
      isOpen_ball.mem_nhds (mem_ball_zero_iff.2
        (by linarith [SkeinCube.norm_le_one_of_mem_cube x hx]))
    filter_upwards [hb] with y hy
    rw [c.one_of_mem_closedBall (ball_subset_closedBall hy), one_smul]

/-- No continuous family of injective maps of the cube into `ℝ × ℝ × ℝ` joins two maps that are
`C²` on open sets containing the cube and whose Jacobian determinants at the centre have
opposite signs (in either order). -/
theorem not_injective_of_opposite_jacobians_on
    (H : C(unitInterval × Icc (-1 : ℝ × ℝ × ℝ) 1, ℝ × ℝ × ℝ)) {W₀ W₁ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    {U₀ U₁ : Set (ℝ × ℝ × ℝ)} (hU₀ : IsOpen U₀) (hU₁ : IsOpen U₁)
    (hc₀ : Icc (-1 : ℝ × ℝ × ℝ) 1 ⊆ U₀) (hc₁ : Icc (-1 : ℝ × ℝ × ℝ) 1 ⊆ U₁)
    (hW₀ : ContDiffOn ℝ 2 W₀ U₀) (hW₁ : ContDiffOn ℝ 2 W₁ U₁)
    (h0 : ∀ x, H (0, x) = W₀ x.1) (h1 : ∀ x, H (1, x) = W₁ x.1)
    (hd : LinearMap.det (fderiv ℝ W₀ 0 : (ℝ × ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ × ℝ)) *
      LinearMap.det (fderiv ℝ W₁ 0 : (ℝ × ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ × ℝ)) < 0) :
    ∃ t, ¬ Function.Injective fun x => H (t, x) := by
  obtain ⟨V₀, hV₀, hV₀e⟩ := exists_contDiff_eventuallyEq hU₀ hc₀ hW₀
  obtain ⟨V₁, hV₁, hV₁e⟩ := exists_contDiff_eventuallyEq hU₁ hc₁ hW₁
  have h0mem : (0 : ℝ × ℝ × ℝ) ∈ Icc (-1 : ℝ × ℝ × ℝ) 1 :=
    ⟨⟨by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num⟩⟩
  have h0' : ∀ x, H (0, x) = V₀ x.1 := fun x => (h0 x).trans (hV₀e x.1 x.2).self_of_nhds.symm
  have h1' : ∀ x, H (1, x) = V₁ x.1 := fun x => (h1 x).trans (hV₁e x.1 x.2).self_of_nhds.symm
  rw [← (hV₀e 0 h0mem).fderiv_eq, ← (hV₁e 0 h0mem).fderiv_eq] at hd
  rcases mul_neg_iff.1 hd with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact not_injective_of_opposite_jacobians H hV₀ hV₁ h0' h1' ha hb
  · let K : C(unitInterval × Icc (-1 : ℝ × ℝ × ℝ) 1, ℝ × ℝ × ℝ) :=
      ⟨fun q => H (σ q.1, q.2),
        H.continuous.comp ((continuous_symm.comp continuous_fst).prodMk continuous_snd)⟩
    obtain ⟨t, ht⟩ := not_injective_of_opposite_jacobians K hV₁ hV₀
      (fun x => by
        change H (σ 0, x) = V₁ x.1
        rw [unitInterval.symm_zero]
        exact h1' x)
      (fun x => by
        change H (σ 1, x) = V₀ x.1
        rw [unitInterval.symm_one]
        exact h0' x) hb ha
    exact ⟨σ t, ht⟩

end Degree3

end KauffmanBracketSanity

end
