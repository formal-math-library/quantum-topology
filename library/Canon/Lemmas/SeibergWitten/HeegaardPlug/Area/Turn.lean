/-
One-forms of the plane that are invariant under rotations.
-/
import Canon.Lemmas.FloerAnalysis.CPT.SquarePrimitive

/-!
# One-forms invariant under rotations

* `SeibergWitten.HeegaardPlug.turnForm`: the one-forms `g(|w|²) (y dx - x dy)`.
* `SeibergWitten.HeegaardPlug.exists_cutoff`: one of compact support that is the primitive of the
  area form near the base point and has a nonnegative differential outside the unit disc.
-/

open Filter Set Topology FloerAnalysis.CPT Complex
open scoped ContDiff

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The one-form `g(|w|²) (y dx - x dy)` of the plane. -/
def turnForm (g : ℝ → ℝ) (w : ℂ) : ℂ →L[ℝ] ℝ :=
  (g (normSq w) * w.im) • reCLM + -(g (normSq w) * w.re) • imCLM

/-- The square of the absolute value is smooth. -/
theorem contDiff_normSq : ContDiff ℝ ∞ normSq := by
  have h : (normSq : ℂ → ℝ) = fun w => reCLM w * reCLM w + imCLM w * imCLM w :=
    funext fun w => normSq_apply w
  rw [h]
  fun_prop

/-- These one-forms are smooth. -/
theorem contDiff_turnForm {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (turnForm g) := by
  have h := hg.comp contDiff_normSq
  exact ((h.mul imCLM.contDiff).smul contDiff_const).add
    ((h.mul reCLM.contDiff).neg.smul contDiff_const)

/-- Their exterior derivatives. -/
theorem planarCurl_turnForm {g : ℝ → ℝ} {g' : ℝ} {w : ℂ} (hg : HasDerivAt g g' (normSq w)) :
    planarCurl (turnForm g) w = -2 * (g (normSq w) + normSq w * g') := by
  have h0 : HasFDerivAt normSq (2 • (w.re • reCLM + w.im • imCLM)) w := by
    have h : (normSq : ℂ → ℝ) = fun w => reCLM w * reCLM w + imCLM w * imCLM w :=
      funext fun w => normSq_apply w
    rw [h]
    refine ((reCLM.hasFDerivAt.mul reCLM.hasFDerivAt).add
      (imCLM.hasFDerivAt.mul imCLM.hasFDerivAt)).congr_fderiv ?_
    ext
    simp
    ring
  have h1 := hg.comp_hasFDerivAt w h0
  have hA := h1.mul (imCLM.hasFDerivAt (x := w))
  have hB := (h1.mul (reCLM.hasFDerivAt (x := w))).neg
  refine (planarCurl_reIm hA.differentiableAt hB.differentiableAt).trans ?_
  rw [hA.fderiv, hB.fderiv]
  simp [normSq_apply]
  ring

/-- The value of the primitive of the area form near the base point. -/
theorem turnForm_apply {g : ℝ → ℝ} {w : ℂ} (hg : g (normSq w) = 1 / (2 * normSq w ^ 2)) (v : ℂ) :
    turnForm g w v = -(v / w).im / (2 * ‖w‖ ^ 2) := by
  rw [turnForm, hg, div_im, ← normSq_eq_norm_sq]
  simp
  ring

/-- A function that cuts off the primitive of the area form near the base point. -/
theorem exists_cutoff {T : ℝ} (hT : 4 < T) : ∃ g g' : ℝ → ℝ, ContDiff ℝ ∞ g ∧
    (∀ s, HasDerivAt g (g' s) s) ∧ (∀ s, 1 ≤ s → s ≤ 4 → g s = 1 / (2 * s ^ 2)) ∧
    (∀ s, T ≤ s → g s = 0) ∧ (∀ s, 1 < s → g s + s * g' s ≤ 0) ∧
    ∀ s, 1 < s → s < T → g s + s * g' s < 0 := by
  set χ : ℝ → ℝ := fun s => Real.smoothTransition ((T - s) / (T - 4)) with hχ
  have hT4 : 0 < T - 4 := sub_pos.2 hT
  have hχs : ContDiff ℝ ∞ χ :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)
  have hχd : ∀ s, HasDerivAt χ (deriv χ s) s := fun s =>
    (hχs.differentiable (by simp) s).hasDerivAt
  have hχm : Antitone χ := fun s t hst => Real.smoothTransition.monotone (by gcongr)
  set g : ℝ → ℝ := fun s => Real.smoothTransition (2 * s - 1) * (χ s / (2 * s ^ 2)) with hg
  have hgs : ContDiff ℝ ∞ g := by
    refine contDiff_iff_contDiffAt.2 fun s => ?_
    rcases lt_or_ge s (1 / 2) with hs | hs
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds hs] with t ht
      have ht' : t < 1 / 2 := ht
      simp only [hg, Real.smoothTransition.zero_of_nonpos (show 2 * t - 1 ≤ 0 by linarith),
        zero_mul]
    · exact (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub
        contDiff_const)).contDiffAt.mul (hχs.contDiffAt.div
          (contDiff_const.mul (contDiff_id.pow 2)).contDiffAt (by positivity))
  have hg1 : ∀ s, 1 ≤ s → g s = χ s / (2 * s ^ 2) := fun s hs => by
    simp only [hg, Real.smoothTransition.one_of_one_le (show 1 ≤ 2 * s - 1 by linarith), one_mul]
  have key : ∀ s, 1 < s → g s + s * deriv g s = deriv χ s / (2 * s) - χ s / (2 * s ^ 2) := by
    intro s hs
    have h0 : HasDerivAt (fun s : ℝ => 2 * s ^ 2) (2 * (2 * s)) s := by
      simpa using (hasDerivAt_pow 2 s).const_mul 2
    have h1 := ((hχd s).div h0 (by positivity)).congr_of_eventuallyEq (f₁ := g) (by
      filter_upwards [Ioi_mem_nhds hs] with t ht using hg1 t (le_of_lt ht))
    rw [h1.deriv, hg1 s hs.le]
    field_simp
    ring
  refine ⟨g, deriv g, hgs, fun s => (hgs.differentiable (by simp) s).hasDerivAt, fun s hs hs' => ?_,
    fun s hs => ?_, fun s hs => ?_, fun s hs hs' => ?_⟩
  · rw [hg1 s hs, hχ]
    congr 1
    exact Real.smoothTransition.one_of_one_le ((one_le_div hT4).2 (by linarith))
  · rw [hg1 s (by linarith), hχ]
    simp [Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hs) hT4.le)]
  · rw [key s hs]
    have h1 : deriv χ s / (2 * s) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hχm.deriv_nonpos (by positivity)
    have h2 : 0 ≤ χ s / (2 * s ^ 2) :=
      div_nonneg (Real.smoothTransition.nonneg _) (by positivity)
    linarith
  · rw [key s hs]
    have h1 : deriv χ s / (2 * s) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hχm.deriv_nonpos (by positivity)
    have h2 : 0 < χ s / (2 * s ^ 2) :=
      div_pos (Real.smoothTransition.pos_of_pos (div_pos (sub_pos.2 hs') hT4)) (by positivity)
    linarith

end SeibergWitten.HeegaardPlug
