/-
Variations of the mean of the curvature.
-/
import Canon.Lemmas.Manifold.FrameHodge.Primitive
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Neck.Flux
import Canon.Lemmas.SeibergWitten.VortexSurface.MovingLine

/-!
# Variations of the clock

The mean of the curvature of a path of pairs is an affine function of the path.  Its derivative is
the product with a fixed section.

## Main result

* `SeibergWitten.VortexSurface.curvatureMean_sub`
-/

open Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  {u : (y : Y) → TangentSpace (𝓡 3) y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
include hu hu0

omit [T2Space Y] in
/-- The mean of the curvature over a slice is continuous in the time. -/
private theorem continuous_integral_starCurvature {η : Y → Fin 3 → ℝ}
    (hη : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ η) {z : ℝ → MonopoleFloer.Field Y}
    (hz : IsSmoothFamily z) :
    (Continuous fun p : ℝ × Y => η p.2 ⬝ᵥ starCurvature he u (z p.1).1 p.2) ∧
      Continuous fun t => ∫ y, η y ⬝ᵥ starCurvature he u (z t).1 y ∂frameVolume e := by
  have := isFiniteMeasure_frameVolume he
  have h1 : Continuous fun p : ℝ × Y => η p.2 ⬝ᵥ starCurvature he u (z p.1).1 p.2 :=
    (hη.continuous.comp continuous_snd).dotProduct (continuous_pi fun k =>
      (contMDiff_starCurvature_family he (contMDiff_direction he u hu hu0) hz k).continuous)
  refine ⟨h1, ?_⟩
  simpa using continuous_parametric_integral_of_continuous (μ := frameVolume e)
    (f := fun t y => η y ⬝ᵥ starCurvature he u (z t).1 y) h1 isCompact_univ

/-- **The clock is affine**: its variation is the product with the field of the clock. -/
theorem curvatureMean_sub {b : ℝ → ℝ} (hb : Continuous b) (hbc : HasCompactSupport b)
    {η : Y → Fin 3 → ℝ} (hη : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ η)
    {z z' : ℝ → MonopoleFloer.Field Y} (hz : IsSmoothFamily z) (hz' : IsSmoothFamily z')
    {V : ℝ → Y → SpinorPair}
    (hV : ∀ t y, (z' t).1 y - (z t).1 y = (2 : ℝ) • imPart (V t y).fst) :
    curvatureMean he u b η z' - curvatureMean he u b η z =
      ∫ p : ℝ × Y, ⟪clockField he b η p.1 p.2, V p.1 p.2⟫ ∂(volume.prod (frameVolume e)) := by
  have := isFiniteMeasure_frameVolume he
  obtain ⟨h1, h2⟩ := continuous_integral_starCurvature he hu hu0 hη hz
  obtain ⟨h1', h2'⟩ := continuous_integral_starCurvature he hu hu0 hη hz'
  have h3 {g : ℝ → ℝ} (hg : Continuous g) : Integrable fun t => b t * g t :=
    (hb.mul hg).integrable_of_hasCompactSupport hbc.mul_right
  have h4 (t : ℝ) (y : Y) : ⟪clockField he b η t y, V t y⟫ =
      b t * ∑ k, ((z' t).1 y k - (z t).1 y k) * frameCurl he (fun i y => η y i) k y := by
    have h5 (k : Fin 3) : (z' t).1 y k - (z t).1 y k = 2 * imPart (V t y).fst k :=
      congrFun (hV t y) k
    simp only [h5, clockField, WithLp.prod_inner_apply, inner_zero_left, add_zero,
      real_inner_smul_left, Fin.sum_univ_three, Quaternion.inner_def, imPart]
    simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    ring
  have h5 : Continuous fun p : ℝ × Y => ∑ k, ((z' p.1).1 p.2 k - (z p.1).1 p.2 k) *
      frameCurl he (fun i y => η y i) k p.2 := by
    have h6 := (Manifold.FrameHodge.contMDiff_frameCurl_pi he hη).continuous.comp
      (continuous_snd (X := ℝ))
    have h7 := hz'.1.continuous.sub hz.1.continuous
    exact continuous_finsetSum _ fun k _ =>
      ((continuous_apply k).comp h7).mul ((continuous_apply k).comp h6)
  have h6 : Integrable (fun p : ℝ × Y => b p.1 * ∑ k, ((z' p.1).1 p.2 k - (z p.1).1 p.2 k) *
      frameCurl he (fun i y => η y i) k p.2) (volume.prod (frameVolume e)) := by
    refine ((hb.comp continuous_fst).mul h5).integrable_of_hasCompactSupport ?_
    refine .intro (hbc.isCompact.prod isCompact_univ) fun p hp => ?_
    have h7 : b p.1 = 0 := image_eq_zero_of_notMem_tsupport fun h => hp ⟨h, mem_univ _⟩
    exact (congrArg (· * _) h7).trans (zero_mul _)
  simp only [h4]
  rw [curvatureMean, curvatureMean, ← integral_sub (h3 h2') (h3 h2), integral_prod _ h6]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  have h7 {x : Y → Fin 3 → ℝ} (hx : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ x) :
      Integrable (fun y => ∑ k, η y k * frameCurl he (fun i y => x y i) k y) (frameVolume e) ∧
        Integrable (fun y => ∑ k, x y k * frameCurl he (fun i y => η y i) k y) (frameVolume e) :=
    ⟨(hη.continuous.dotProduct (Manifold.FrameHodge.contMDiff_frameCurl_pi he hx).continuous
      :).integrable_of_hasCompactSupport (.of_compactSpace _), (hx.continuous.dotProduct
        (Manifold.FrameHodge.contMDiff_frameCurl_pi he hη).continuous
          :).integrable_of_hasCompactSupport (.of_compactSpace _)⟩
  have h8 := isSmoothField_slice hz t
  have h9 := isSmoothField_slice hz' t
  have h10 {w : ℝ → MonopoleFloer.Field Y} (hw : Continuous fun p : ℝ × Y =>
      η p.2 ⬝ᵥ starCurvature he u (w p.1).1 p.2) :
      Integrable (fun y => η y ⬝ᵥ starCurvature he u (w t).1 y) (frameVolume e) :=
    (hw.comp (Continuous.prodMk_right t)).integrable_of_hasCompactSupport (.of_compactSpace _)
  simp only [integral_const_mul]
  rw [← mul_sub, ← integral_sub (h10 h1') (h10 h1)]
  refine congrArg (b t * ·) (Eq.trans (integral_congr_ae (ae_of_all _ fun y => ?_))
    ((integral_sub (h7 h9.1).1 (h7 h8.1).1).trans ((congrArg₂ (· - ·)
      (Manifold.FrameHodge.integral_sum_mul_frameCurl_comm he hη h9.1)
      (Manifold.FrameHodge.integral_sum_mul_frameCurl_comm he hη h8.1)).trans
        ((integral_sub (h7 h9.1).2 (h7 h8.1).2).symm.trans
          (integral_congr_ae (ae_of_all _ fun y => ?_))))))
  · simp only [dotProduct, ← Finset.sum_sub_distrib, ← mul_sub, starCurvature_eq_frameCurl_sub,
      sub_sub_sub_cancel_right]
  · simp only [← Finset.sum_sub_distrib, ← sub_mul]

end SeibergWitten.VortexSurface
