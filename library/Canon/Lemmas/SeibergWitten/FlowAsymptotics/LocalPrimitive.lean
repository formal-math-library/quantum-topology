/-
Primitives of one-forms with bounded curl on small balls of a chart.
-/
import Canon.Lemmas.Manifold.ChartPrimitive

/-!
# Primitives on small balls

On a ball of radius `t` of a chart a one-form with curl at most `m` is within a multiple of `t m` of
an exact form.  The multiple depends on the chart and the frame only.

## Main result

* `Manifold.exists_chartPatch_primitive_le`.
-/

open scoped Manifold ContDiff
open Set MeasureTheory

noncomputable section

namespace Manifold

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [T2Space M] {e : Fin 3 → (x : M) → TangentSpace I x}

omit [BoundarylessManifold I M] [T2Space M] [FiniteDimensional ℝ E] in
/-- The exterior derivative of a one-form in terms of its curl. -/
theorem abs_frameDeriv_sub_le (he : IsLocalFrameOn I E ∞ e univ) {a : Fin 3 → M → ℝ} {m : ℝ}
    {x : M} (h : ∀ k, |frameCurl he a k x| ≤ m) (i j : Fin 3) :
    |frameDeriv e i (a j) x - frameDeriv e j (a i) x - ∑ k, structureFunction he i j k x * a k x| ≤
      m := by
  have hsw (i j : Fin 3) : frameDeriv e i (a j) x - frameDeriv e j (a i) x -
      ∑ k, structureFunction he i j k x * a k x =
        -(frameDeriv e j (a i) x - frameDeriv e i (a j) x -
          ∑ k, structureFunction he j i k x * a k x) := by
    simp only [structureFunction_swap he i j, neg_mul, Finset.sum_neg_distrib]
    ring
  have hm : 0 ≤ m := (abs_nonneg _).trans (h 0)
  have hd (i : Fin 3) : |frameDeriv e i (a i) x - frameDeriv e i (a i) x -
      ∑ k, structureFunction he i i k x * a k x| ≤ m := by
    have := hsw i i
    rwa [show frameDeriv e i (a i) x - frameDeriv e i (a i) x -
      ∑ k, structureFunction he i i k x * a k x = 0 by linarith, abs_zero]
  fin_cases i <;> fin_cases j
  · exact hd 0
  · exact h 2
  · exact (hsw 0 2 ▸ (abs_neg _).trans_le (h 1))
  · exact (hsw 1 0 ▸ (abs_neg _).trans_le (h 2))
  · exact hd 1
  · exact h 0
  · exact h 1
  · exact (hsw 2 1 ▸ (abs_neg _).trans_le (h 0))
  · exact hd 2

/-- **Primitives on small balls** of one-forms with bounded curl. -/
theorem exists_chartPatch_primitive_le (he : IsLocalFrameOn I E ∞ e univ) (x₀ : M) {p : E} {s : ℝ}
    (hs : 0 < s) (hs3 : Metric.closedBall p (3 * s) ⊆ (extChartAt I x₀).target) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : Fin 3 → M → ℝ, (∀ k, ContMDiff I 𝓘(ℝ) ∞ (a k)) → ∀ m : ℝ,
      (∀ k x, |frameCurl he a k x| ≤ m) → ∀ q ∈ Metric.closedBall p (s / 2), ∀ t ≤ s,
        ∃ θ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ θ ∧
          ∀ x ∈ chartPatch I x₀ q t, ∀ i, |a i x - frameDeriv e i θ x| ≤ C * t * m := by
  have h2 : Metric.closedBall p (2 * s) ⊆ (extChartAt I x₀).target :=
    (Metric.closedBall_subset_closedBall (by linarith)).trans hs3
  obtain ⟨C, hC, hC'⟩ := exists_chartForm he x₀ (isCompact_closedBall p (2 * s)) h2
  refine ⟨C * C, by positivity, fun a ha m hm q hq t hts => ?_⟩
  have ha' : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ fun x i => a i x := contMDiff_pi_space.2 ha
  obtain ⟨P, hP, hPX, hX, hB⟩ := hC' _ ha'
  obtain ⟨κ, -, hκ, -, hκR, hκr, -, -, -⟩ := exists_chartMaps (I := I) x₀ (r := 2 * s)
    (by positivity) (by linarith : 2 * s < 5 / 2 * s)
    ((Metric.closedBall_subset_closedBall (by linarith)).trans hs3)
  have hqV : q ∈ Metric.ball p (3 * s) :=
    Metric.closedBall_subset_ball (by linarith) hq
  have hPV := hP.mono (Metric.ball_subset_closedBall.trans hs3)
  have hγ := AveragedPoincare.contDiffOn_conePrimitive Metric.isOpen_ball (convex_ball p (3 * s))
    hPV hqV
  have hθ : ContMDiff I 𝓘(ℝ) ∞ fun x => AveragedPoincare.conePrimitive P q (κ x) := fun x =>
    (hγ.contDiffAt (Metric.isOpen_ball.mem_nhds
      (Metric.closedBall_subset_ball (by linarith) (hκR x)))).comp_contMDiffAt (hκ x)
  refine ⟨_, hθ, fun x hx i => ?_⟩
  set y := extChartAt I x₀ x
  have hxy : (extChartAt I x₀).symm y = x := (extChartAt I x₀).left_inv hx.1
  have hyq : ‖y - q‖ < t := mem_ball_iff_norm.1 hx.2
  have hqp : ‖q - p‖ ≤ s / 2 := mem_closedBall_iff_norm.1 hq
  have hseg (σ : ℝ) (hσ : σ ∈ Icc (0 : ℝ) 1) : q + σ • (y - q) ∈ Metric.ball p (2 * s) := by
    rw [mem_ball_iff_norm, show q + σ • (y - q) - p = (q - p) + σ • (y - q) by abel]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_smul, Real.norm_of_nonneg hσ.1]
    nlinarith [mul_le_of_le_one_left (norm_nonneg (y - q)) hσ.2]
  have hyp : y ∈ Metric.ball p (2 * s) := by simpa using hseg 1 ⟨zero_le_one, le_rfl⟩
  have hyT := h2 (Metric.ball_subset_closedBall hyp)
  have hd : frameDeriv e i (fun x => AveragedPoincare.conePrimitive P q (κ x)) x =
      fderiv ℝ (AveragedPoincare.conePrimitive P q) y (chartVectorField (e i) x₀ y) := by
    have h := fderiv_comp_extChartAt_symm_chartVectorField (e i) x₀ hyT
      ((hθ _).mdifferentiableAt (by simp))
    have hev : ((fun x => AveragedPoincare.conePrimitive P q (κ x)) ∘ (extChartAt I x₀).symm)
        =ᶠ[nhds y] AveragedPoincare.conePrimitive P q := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hyp] with z hz
      have hzT := h2 (Metric.ball_subset_closedBall hz)
      rw [Function.comp_apply, hκr _ ⟨(extChartAt I x₀).map_target hzT,
        by rw [mem_preimage, (extChartAt I x₀).right_inv hzT]; exact hz⟩,
        (extChartAt I x₀).right_inv hzT]
    rw [hev.fderiv_eq, hxy] at h
    exact h.symm
  rw [hd, show a i x = P y (chartVectorField (e i) x₀ y) by rw [hPX y hyT, hxy], abs_sub_comm,
    AveragedPoincare.fderiv_conePrimitive_sub Metric.isOpen_ball (convex_ball p (3 * s)) hPV hqV
      (Metric.ball_subset_ball (by linarith) hyp), ← Real.norm_eq_abs]
  have hm0 : 0 ≤ m := (abs_nonneg _).trans (hm 0 x)
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := C * C * t * m)
    fun σ hσ => ?_).trans_eq (by simp)
  rw [uIoc_of_le zero_le_one] at hσ
  have hσ' : σ ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hσ
  have hcurl : ‖AveragedPoincare.curl P (q + σ • (y - q))‖ ≤ C * m := by
    refine hB _ (Metric.ball_subset_closedBall (hseg σ hσ')) _ hm0 fun i j => ?_
    rw [curl_chartForm he (r := 2 * s) (by positivity) (by linarith : 2 * s < 3 * s) hs3 ha' hP
      hPX (hseg σ hσ') i j]
    exact abs_frameDeriv_sub_le he (fun k => hm k _) i j
  rw [norm_smul, Real.norm_of_nonneg hσ'.1]
  refine (mul_le_of_le_one_left (norm_nonneg _) hσ'.2).trans
    ((ContinuousLinearMap.le_opNorm₂ _ _ _).trans ?_)
  calc ‖AveragedPoincare.curl P (q + σ • (y - q))‖ * ‖chartVectorField (E := E) (e i) x₀ y‖ *
        ‖y - q‖ ≤ (C * m) * C * t := by
        gcongr
        exact hX y (Metric.ball_subset_closedBall hyp) i
    _ = C * C * t * m := by ring

end Manifold
