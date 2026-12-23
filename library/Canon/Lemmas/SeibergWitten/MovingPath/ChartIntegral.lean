/-
Integrals over the image of a chart, and the mass of the zeros of a section.
-/
import Canon.Lemmas.EmbeddedContact.ThickCurve.FromSection
import Canon.Lemmas.SeibergWitten.MovingPath.Basic
import Canon.Lemmas.SeibergWitten.VortexSurface.ChartVector

/-!
# Integrals in charts

The volume of the product of the line with a three-manifold is bounded below in coordinates with
bounded derivatives. So integrals in coordinates are bounded by integrals over the product, and the
constant does not depend on the coordinates. The two-form of the zeros of a section is bounded by
the defect of the section.

## Main results

* `SeibergWitten.MovingPath.exists_setIntegral_chart_le`: integrals in coordinates.
* `EmbeddedContact.IsVortexSection.norm_windingForm_le_mul`: the mass of the zeros.
-/

open EmbeddedContact Manifold MeasureTheory FurtherProofs.MonopoleKnot Set
open SeibergWitten.LargeField SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.MovingPath

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {v : ℝ → Y → Fin 3 → ℝ} {K : ℝ}
  {V : Set (ℂ × ℂ)} {Φ : ℂ × ℂ → ℝ × Y} {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {p : ℂ × ℂ}

theorem chartVector_eq_boxQuaternion (x : ℂ × ℂ) :
    chartVector he Φ p x = boxQuaternion he Φ p x := by
  have h (k : Fin 3) : VortexSurface.unit k.succ = pathUnit (some k) := by
    fin_cases k <;> ext <;>
      simp [VortexSurface.unit, pathUnit, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  simp only [chartVector, boxQuaternion, Fin.sum_univ_succ (n := 3), Fintype.sum_option, h]
  simp [boxForms, VortexSurface.unit, pathUnit]

/-- The differential of bounded coordinates has a bounded inverse. -/
theorem IsFieldChart.exists_rightInverse (h : IsFieldChart he v K V Φ J) (hp : p ∈ V) :
    ∃ L : ℍ[ℝ] → ℂ × ℂ, ∀ ξ, ‖L ξ‖ ≤ K * ‖ξ‖ ∧ boxQuaternion he Φ p (L ξ) = ξ := by
  have h1 : Function.Injective (boxQuaternion he Φ p) := by
    refine (injective_iff_map_eq_zero _).2 fun x hx => norm_le_zero_iff.1 ?_
    simpa [hx] using h.norm_le p hp x
  have h2 : Function.Surjective (boxQuaternion he Φ p).toLinearMap :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by simp [Quaternion.finrank_eq_four])).1 h1
  choose L hL using h2
  exact ⟨L, fun ξ => ⟨(h.norm_le p hp _).trans_eq (congrArg (K * ‖·‖) (hL ξ)), hL ξ⟩⟩

/-- **Integrals in coordinates** are bounded by integrals over the product. -/
theorem exists_setIntegral_chart_le [T2Space Y] [SigmaCompactSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (K : ℝ) :
    ∃ C, 0 < C ∧ ∀ v V Φ J, IsOpen V → IsFieldChart he v K V Φ J →
      ∀ g : ℝ × Y → ℝ, (∀ x, 0 ≤ g x) →
        IntegrableOn g (Φ '' V) (volume.prod (frameVolume e)) →
        ∫ p in V, g (Φ p) ≤ C * ∫ x in Φ '' V, g x ∂(volume.prod (frameVolume e)) := by
  obtain ⟨C, hC, h0⟩ := exists_det_boxMatrix_bounds K
  refine ⟨C, hC, fun v V Φ J hV h g hg hi => ?_⟩
  have h1 (p) (hp : p ∈ V) : 1 ≤ C * |(boxMatrix he Φ p).det| := by
    obtain ⟨L, hL⟩ := h.exists_rightInverse hp
    refine (h0 he L (fun a => ?_) fun ξ => ?_).2
    · rw [chartVector_eq_boxQuaternion]
      refine ((boxQuaternion he Φ p).le_opNorm a).trans ?_
      gcongr
      simpa using h.norm_iteratedFDeriv_le p hp 0 (by simp)
    · rw [chartVector_eq_boxQuaternion]
      exact hL ξ
  have h2 (p) (hp : p ∈ V) : Function.Injective (boxDeriv Φ p) :=
    injective_boxDeriv_of_det_ne_zero he fun h3 => by
      have h4 := h1 p hp
      rw [h3, abs_zero, mul_zero] at h4
      linarith
  have h3 := (integrableOn_image_iff he hV h.contMDiffOn hV.measurableSet subset_rfl h.injOn h2
    hi.aestronglyMeasurable).1 hi
  rw [setIntegral_image_eq he hV h.contMDiffOn hV.measurableSet subset_rfl h.injOn h2
    hi.aestronglyMeasurable, ← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun p => hg _) (h3.const_mul C)
    (ae_restrict_of_forall_mem hV.measurableSet fun p hp => ?_)
  change g (Φ p) ≤ C * (|(boxMatrix he Φ p).det| * g (Φ p))
  rw [← mul_assoc]
  exact le_mul_of_one_le_left (hg _) (h1 p hp)

end SeibergWitten.MovingPath

namespace EmbeddedContact

/-- **The mass of the zeros** is bounded by the defect of the section. -/
theorem IsVortexSection.norm_windingForm_le_mul {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {K r : ℝ}
    {U : Set (ℂ × ℂ)} {w : ℂ × ℂ → ℂ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} (h : IsVortexSection J K r U w A)
    (hU : IsOpen U) (hr : 0 < r) {p : ℂ × ℂ} (hp : p ∈ U) :
    ‖windingForm w A p‖ ≤ 4 * (32 * K ^ 2 + K) * (r * |1 - ‖w p‖ ^ 2|) := by
  have hK := h.nonneg hr hp
  rcases le_or_gt (3 / 4) (‖w p‖ ^ 2) with h1 | h1
  · rw [windingForm_eq_zero hU h.contDiffOn h.contDiffOn_form hp h1, norm_zero]
    positivity
  · refine (h.norm_windingForm_le hU hr hp).trans ?_
    rw [mul_comm 4, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    nlinarith [le_abs_self (1 - ‖w p‖ ^ 2)]

end EmbeddedContact

end
