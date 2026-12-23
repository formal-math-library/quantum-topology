/-
Other frames for the values of the linearised equation of a holomorphic curve.
-/
import Canon.Lemmas.SeibergWitten.DiscSurface.Slices
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveChart

/-!
# Frames of the values of the linearised equation

In coordinates on a holomorphic curve the linearised equation is an operator on complex functions.
It may be divided by a complex function if the frame of its values is changed.

## Main result

* `SeibergWitten.VortexSurface.IsCurveChart.comp_mul`
-/

open MeasureTheory SeibergWitten.DiscSurface Set
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} [MeasurableSpace Y]
  [BorelSpace Y] {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {σ P B : ℝ → Y → ℍ[ℝ]} {d : ℝ}
  {foot : ℝ × Y → ℝ × Y} {K : ℝ} {U : Set ℂ} {F : ℂ → ℝ × Y} {k k' : ℂ → ℂ →L[ℝ] ℍ[ℝ]}
  {A A' C : ℂ → ℂ →L[ℝ] ℂ}

/-- Smooth multiples of smooth functions with compact support. -/
private theorem isPlaneTest_mul (hU : IsOpen U) {m f : ℂ → ℂ} (hm : ContDiffOn ℝ ∞ m U)
    (hf : IsPlaneTest U f) : IsPlaneTest U fun z => m z * f z :=
  ⟨hf.contDiff_clm_apply hU (S := fun z => .mul ℝ ℂ (m z))
    ((ContinuousLinearMap.mul ℝ ℂ).contDiff.comp_contDiffOn hm), hf.hasCompactSupport.mul_left,
      (tsupport_mul_subset_right).trans hf.tsupport_subset⟩

/-- Integrals with a weight that is bounded from both sides. -/
private theorem setIntegral_mul_le (hU : MeasurableSet U) {p f : ℂ → ℝ} {c : ℝ}
    (hp : ContinuousOn p U) (hpc : ∀ z ∈ U, 0 < p z ∧ 1 ≤ c * p z ∧ p z ≤ c) (hf : ∀ z, 0 ≤ f z) :
    ∫ z in U, p z * f z ≤ c * ∫ z in U, f z := by
  by_cases h1 : IntegrableOn f U
  · rw [← integral_const_mul]
    exact integral_mono_of_nonneg (ae_restrict_of_forall_mem hU fun z hz =>
      mul_nonneg (hpc z hz).1.le (hf z)) (h1.const_mul c) (ae_restrict_of_forall_mem hU fun z hz =>
        mul_le_mul_of_nonneg_right (hpc z hz).2.2 (hf z))
  · have h2 : ¬ IntegrableOn (fun z => p z * f z) U := fun h2 => h1 <| by
      refine (h2.const_mul c).mono' ((((hp.inv₀ fun z hz =>
        (hpc z hz).1.ne').aestronglyMeasurable hU).mul h2.aestronglyMeasurable).congr
          (ae_restrict_of_forall_mem hU fun z hz => inv_mul_cancel_left₀ (hpc z hz).1.ne' _))
          (ae_restrict_of_forall_mem hU fun z hz => ?_)
      rw [Real.norm_of_nonneg (hf z), ← mul_assoc]
      exact le_mul_of_one_le_left (hf z) (hpc z hz).2.1
    rw [integral_undef h1, integral_undef h2, mul_zero]

/-- **Another frame of the values**: the linearised equation in a chart is divided by a function
`m` that is bounded from both sides. -/
theorem IsCurveChart.comp_mul (hF : IsCurveChart he u v σ P B d foot K U F k k' A A' C)
    (hK : 0 ≤ K) (hU : IsOpen U) {m : ℂ → ℂ} (hm : ContDiffOn ℝ ∞ m U) {a : ℝ}
    (ha : 1 ≤ a) (hma : ∀ z ∈ U, 1 ≤ a * ‖m z‖ ∧ ‖m z‖ ≤ a) {D D' Q : ℂ → ℂ →L[ℝ] ℂ}
    (hD : ∀ z ∈ U, ∀ b, A z b = m z * D z b ∧ A' z b = m z * D' z b ∧ C z b = m z * Q z b) :
    IsCurveChart he u v σ P B d foot (a ^ 2 * K) U F k (fun z => (k' z).comp (.mul ℝ ℂ (m z)))
      D D' Q := by
  have hP (g : ℂ → ℂ) (z : ℂ) (hz : z ∈ U) :
      planeOperator A A' C g z = m z * planeOperator D D' Q g z := by
    simp only [planeOperator, (hD z hz _).1, (hD z hz _).2.1, (hD z hz _).2.2, mul_add]
  have hm0 (z : ℂ) (hz : z ∈ U) : m z ≠ 0 := fun h => by
    have h1 := (hma z hz).1
    rw [h, norm_zero, mul_zero] at h1
    linarith
  refine ⟨fun g hg => ?_, fun η hη hηs hηv g z hz hg h => ?_, fun w hw hc X hX hXU h => ?_,
    fun f hf => ?_, fun φ hφ X hX hXU h g hg => ?_⟩
  · obtain ⟨η, w, h1, h2, h3, h4, h5, h6, h7⟩ := hF.exists_field g hg
    exact ⟨η, w, h1, h2, h3, h4, fun z hz => ⟨(h5 z hz).1, by
      rw [(h5 z hz).2, hP g z hz]; rfl⟩, h6, h7⟩
  · rw [hF.curveOperator_eq η hη hηs hηv g z hz hg h, hP g z hz]
    rfl
  · obtain ⟨f, hf, h1⟩ := hF.exists_function w hw hc X hX hXU h
    refine ⟨_, isPlaneTest_mul hU (hm.inv hm0) hf, fun z hz => ?_⟩
    rw [h1 z hz]
    exact congrArg (k' z) (mul_inv_cancel_left₀ (hm0 z hz) _).symm
  · obtain ⟨w, h1, h2, h3, h4⟩ := hF.exists_conormal _ (isPlaneTest_mul hU hm hf)
    exact ⟨w, h1, h2, h3, fun t y h0 h => h4 t y h0 fun h5 =>
      h (image_mono tsupport_mul_subset_right h5)⟩
  · rcases hg with hg | hg
    · obtain ⟨h1, h2⟩ := hF.curveIntegral_le φ hφ X hX hXU h g (.inl hg)
      have h0 : 0 ≤ ∫ z in U, ‖g z‖ ^ 2 := integral_nonneg fun z => sq_nonneg _
      rw [mul_assoc, mul_assoc]
      exact ⟨h1.trans (le_mul_of_one_le_left (mul_nonneg hK h0) (one_le_pow₀ ha)),
        h2.trans (le_mul_of_one_le_left (h0.trans h2) (one_le_pow₀ ha))⟩
    · obtain ⟨h1, h2⟩ := hF.curveIntegral_le φ hφ X hX hXU h (fun z => m z * g z) (.inr hg)
      simp only [norm_mul, mul_pow] at h1 h2
      have h3 (z : ℂ) (hz : z ∈ U) : 0 < ‖m z‖ ^ 2 ∧ 1 ≤ a ^ 2 * ‖m z‖ ^ 2 ∧ ‖m z‖ ^ 2 ≤ a ^ 2 :=
        ⟨by have := hm0 z hz; positivity, by
          rw [← mul_pow]
          exact one_le_pow₀ (hma z hz).1, pow_le_pow_left₀ (norm_nonneg _) (hma z hz).2 2⟩
      have h5 := setIntegral_mul_le hU.measurableSet (p := fun z => ‖m z‖ ^ 2)
        (f := fun z => ‖g z‖ ^ 2) (c := a ^ 2) (hm.continuousOn.norm.pow 2) h3 fun z => sq_nonneg _
      have h6 := setIntegral_mul_le hU.measurableSet (p := fun z => (‖m z‖ ^ 2)⁻¹)
        (f := fun z => ‖m z‖ ^ 2 * ‖g z‖ ^ 2) (c := a ^ 2)
        ((hm.continuousOn.norm.pow 2).inv₀ fun z hz => (h3 z hz).1.ne')
        (fun z hz => ⟨inv_pos.2 (h3 z hz).1, ?_, ?_⟩) fun z => by positivity
      · rw [setIntegral_congr_fun hU.measurableSet fun z hz =>
          inv_mul_cancel_left₀ (h3 z hz).1.ne' (‖g z‖ ^ 2)] at h6
        refine ⟨h1.trans ((mul_le_mul_of_nonneg_left h5 hK).trans_eq (by ring)),
          h6.trans ((mul_le_mul_of_nonneg_left h2 (sq_nonneg a)).trans_eq (by ring))⟩
      · rw [← div_eq_mul_inv, one_le_div (h3 z hz).1]
        exact (h3 z hz).2.2
      · rw [inv_le_iff_one_le_mul₀ (h3 z hz).1]
        exact (h3 z hz).2.1

end SeibergWitten.VortexSurface
