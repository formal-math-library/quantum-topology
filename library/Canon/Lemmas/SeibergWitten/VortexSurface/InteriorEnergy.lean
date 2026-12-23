/-
The energy of a connection inside the product of the line with a closed three-manifold.
-/
import Canon.Lemmas.Manifold.FrameHodge.Primitive
import Canon.Lemmas.SeibergWitten.LargeField.FormLaplacian
import Canon.Lemmas.SeibergWitten.VortexSurface.ClockShift
import Canon.Lemmas.SeibergWitten.VortexSurface.FieldBounds

/-!
# The curvature and its self-dual part

The square of the curvature of a connection on a line bundle is the derivative of a three-form. So
inside the product of the line with a closed three-manifold the curvature is bounded in mean square
by its self-dual part and the connection.

## Main definition

* `SeibergWitten.VortexSurface.timeCurvature`: the curvature on the time and the frame.

## Main results

* `SeibergWitten.VortexSurface.integral_timeCurvature_mul`: the square of the curvature.
* `SeibergWitten.VortexSurface.exists_integral_timeCurvature_sq_le`: the bound.
-/

open Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

/-- The inequality at a point: `e`, `s` are the components of the curvature and of its self-dual
part, times the cut-off, and `w`, `x` contain the connection and the derivatives of the cut-off. -/
private theorem sq_le {M N L e s w x f : ℝ} (hs : |s| ≤ M * N) (hw : |w| ≤ 2 * M * L)
    (hx : |x| ≤ 2 * M * L) (hf : |f| ≤ M ^ 2) :
    e ^ 2 ≤ -(2 * w * (s - e) + e * (2 * x + 2 * (s - e) + f)) +
      (2 * M ^ 2 + 1) ^ 2 * 60 * (N ^ 2 + L ^ 2 + 1) := by
  have h1 : 2 * e * (s + x + f / 2 - w) ≤ e ^ 2 + (s + x + f / 2 - w) ^ 2 := by
    nlinarith [sq_nonneg (e - (s + x + f / 2 - w))]
  have h2 : (s + x + f / 2 - w) ^ 2 ≤ 4 * (s ^ 2 + x ^ 2 + (f / 2) ^ 2 + w ^ 2) := by
    nlinarith [sq_nonneg (s - x), sq_nonneg (s - f / 2), sq_nonneg (s + w), sq_nonneg (x - f / 2),
      sq_nonneg (x + w), sq_nonneg (f / 2 + w)]
  have h3 : 2 * w * s ≤ w ^ 2 + s ^ 2 := by nlinarith [sq_nonneg (w - s)]
  have h4 := sq_le_sq' (abs_le.1 hs).1 (abs_le.1 hs).2
  have h5 := sq_le_sq' (abs_le.1 hw).1 (abs_le.1 hw).2
  have h6 := sq_le_sq' (abs_le.1 hx).1 (abs_le.1 hx).2
  have h7 := sq_le_sq' (abs_le.1 hf).1 (abs_le.1 hf).2
  have h8 : 5 * (M * N) ^ 2 + 9 * (2 * M * L) ^ 2 + (M ^ 2) ^ 2 ≤
      (2 * M ^ 2 + 1) ^ 2 * 60 * (N ^ 2 + L ^ 2 + 1) := by
    nlinarith [sq_nonneg (M * N), sq_nonneg (M * L), sq_nonneg (M ^ 2), sq_nonneg N, sq_nonneg L,
      sq_nonneg (M ^ 2 * N), sq_nonneg (M ^ 2 * L), sq_nonneg M]
  nlinarith

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- The curvature of the connection with the one-form `A` on the time and the frame. -/
def timeCurvature (e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y) (A : ℝ → Y → ℍ[ℝ]) (t : ℝ) (y : Y)
    (k : Fin 3) : ℝ :=
  deriv (fun s => imPart (A s y) k) t - frameDeriv e k (fun z => (A t z).re) y

variable {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {A : ℝ → Y → ℍ[ℝ]}

omit [IsManifold (𝓡 3) ∞ Y] in
private theorem smooth_apply {f : ℝ → Y → Fin 3 → ℝ} (hf : IsSmoothFunctionFamily f) (k : Fin 3) :
    IsSmoothFunctionFamily fun t y => f t y k :=
  hf.clm_comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k)

omit [IsManifold (𝓡 3) ∞ Y] in
private theorem smooth_mul {f g : ℝ → Y → ℝ} (hf : IsSmoothFunctionFamily f)
    (hg : IsSmoothFunctionFamily g) : IsSmoothFunctionFamily fun t y => f t y * g t y :=
  hf.smul hg

section Smooth

variable (hA : IsSmoothFunctionFamily A)
include hA

omit [IsManifold (𝓡 3) ∞ Y] in
/-- The components of a smooth one-form. -/
private theorem smooth_imPart : IsSmoothFunctionFamily fun t y => imPart (A t y) :=
  hA.clm_comp imVecCLM

omit [IsManifold (𝓡 3) ∞ Y] in
private theorem smooth_re : IsSmoothFunctionFamily fun t y => (A t y).re := by
  simpa [Quaternion.inner_def] using hA.clm_comp (innerSL ℝ (1 : ℍ[ℝ]))

include he in
/-- The curvature on the time and the frame is smooth. -/
theorem isSmoothFunctionFamily_timeCurvature :
    IsSmoothFunctionFamily (timeCurvature e A) :=
  contMDiff_pi_space.2 fun k => (smooth_apply (smooth_imPart hA) k).deriv.sub
    ((smooth_re hA).frameDeriv he k)

/-- The derivative of the curvature of the slices in the time. -/
theorem deriv_starCurvature_imPart (k : Fin 3) (t : ℝ) (y : Y) :
    deriv (fun s => starCurvature he u (fun z => imPart (A s z)) y k) t =
      frameCurl he (fun i y => timeCurvature e A t y i) k y := by
  have h1 := frameCurl_add_mul (he := he)
    (IsSmoothFunctionFamily.contMDiff (isSmoothFunctionFamily_timeCurvature (he := he) hA) t)
    (d := fun y i => frameDeriv e i (fun z => (A t z).re) y) (contMDiff_pi_space.2 fun i =>
      ((smooth_re hA).frameDeriv he i).contMDiff t) 1 k y
  have h2 : frameCurl he (fun i y => frameDeriv e i (fun z => (A t z).re) y) k y = 0 :=
    frameCurl_frameDeriv he ((smooth_re hA).contMDiff t) k y
  simp only [h2, one_mul, add_zero, timeCurvature, sub_add_cancel] at h1
  exact (deriv_starCurvature (smooth_imPart hA) k t y).trans h1

end Smooth

variable [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

include he in
omit [T2Space Y] in
/-- A function with compact support whose integrals over the slices vanish. -/
private theorem integral_eq_zero {Q : ℝ → Y → ℝ} (hQ : IsTestField Set.univ Q)
    (h : ∀ t, ∫ y, Q t y ∂frameVolume e = 0) :
    ∫ p : ℝ × Y, Q p.1 p.2 ∂(volume.prod (frameVolume e)) = 0 := by
  have := isFiniteMeasure_frameVolume he
  rw [integral_prod _ (hQ.integrable he)]
  simp only [h, integral_zero]

include he in
omit [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- Functions that vanish where a test field and its derivatives do. -/
private theorem isTestField_of_eq_zero {ψ F : ℝ → Y → ℝ} (hψ : IsTestField Set.univ ψ)
    (hF : IsSmoothFunctionFamily F)
    (h : ∀ t y, ψ t y = 0 → (∀ k, frameDeriv e k (ψ t) y = 0) → F t y = 0) :
    IsTestField Set.univ F := by
  have h1 (k : Fin 4) := IsTestField.pathDeriv he (Ω := tsupport fun p : ℝ × Y => ψ p.1 p.2)
    ⟨hψ.1, hψ.2.1, subset_rfl⟩ (unit k)
  refine ⟨hF, hψ.2.1.mono' fun p hp => ?_, Set.subset_univ _⟩
  by_contra h2
  refine hp (h p.1 p.2 (image_eq_zero_of_notMem_tsupport (f := fun p : ℝ × Y => ψ p.1 p.2) h2)
    fun k => ?_)
  rw [← pathDeriv_unit_succ]
  by_contra h3
  exact h2 ((h1 k.succ).2.2 (subset_tsupport _ h3))

include he in
/-- **The curvature on the time and a vector field**, against a function with compact support. -/
theorem exists_abs_integral_timeCurvature_add_le {v : Y → Fin 3 → ℝ}
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) : ∃ C, 0 ≤ C ∧ ∀ (A : ℝ → Y → ℍ[ℝ]) (f : ℝ → Y → ℝ),
      IsSmoothFunctionFamily A → IsTestField Set.univ f →
        |∫ p : ℝ × Y, ∑ k, v p.2 k * (f p.1 p.2 * timeCurvature e A p.1 p.2 k +
          (deriv (fun s => f s p.2) p.1 * imPart (A p.1 p.2) k -
            frameDeriv e k (f p.1) p.2 * (A p.1 p.2).re)) ∂(volume.prod (frameVolume e))| ≤
              C * ∫ p : ℝ × Y, |f p.1 p.2| * ‖A p.1 p.2‖ ∂(volume.prod (frameVolume e)) := by
  obtain ⟨C, hC0, hC⟩ := exists_abs_integral_pathDeriv_le he
  have hM₁ (k : Fin 3) := isCompact_univ.exists_bound_of_continuousOn
    (contMDiff_pi_space.1 hv k).continuous.continuousOn
  have hM₂ (k : Fin 3) := isCompact_univ.exists_bound_of_continuousOn
    (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he k)
      (contMDiff_pi_space.1 hv k)).continuous.continuousOn
  choose M₁ hM₁ using hM₁
  choose M₂ hM₂ using hM₂
  refine ⟨∑ k, (2 * C * |M₁ k| + |M₂ k|), by positivity, fun A f hA hf => ?_⟩
  have hf' : IsSmoothFunctionFamily f := hf.1
  have ha := smooth_apply (smooth_imPart hA)
  have h0 := smooth_re hA
  have hvk (k : Fin 3) : IsSmoothFunctionFamily fun (_ : ℝ) y => v y k :=
    LargeField.isSmoothFunctionFamily_const (contMDiff_pi_space.1 hv k)
  have hT {g : ℝ → Y → ℝ} (hg : IsSmoothFunctionFamily g) :
      IsTestField Set.univ fun t y => f t y * g t y := hf.bilin (.mul ℝ ℝ) hg
  have t1 (k : Fin 3) := hT (smooth_mul (hvk k) (ha k))
  have t2 (k : Fin 3) := hT (smooth_mul (hvk k) h0)
  have t3 (k : Fin 3) := hT (smooth_mul ((hvk k).frameDeriv he k) h0)
  have h1 (t : ℝ) (y : Y) (k : Fin 3) : v y k * (f t y * timeCurvature e A t y k +
      (deriv (fun s => f s y) t * imPart (A t y) k - frameDeriv e k (f t) y * (A t y).re)) =
      pathDeriv e (fun t y => f t y * (v y k * imPart (A t y) k)) t y (unit 0) -
        pathDeriv e (fun t y => f t y * (v y k * (A t y).re)) t y (unit k.succ) +
          f t y * (frameDeriv e k (fun y => v y k) y * (A t y).re) := by
    have h2 := (hf'.differentiableAt y t).hasDerivAt.fun_mul
      (((ha k).differentiableAt y t).hasDerivAt.const_mul (v y k))
    have h3 := ((hvk k).contMDiff t).mdifferentiableAt (x := y) (by simp)
    have h4 := (h0.contMDiff t).mdifferentiableAt (x := y) (by simp)
    have h5 : frameDeriv e k (fun y => v y k * (A t y).re) y =
        v y k * frameDeriv e k (fun y => (A t y).re) y +
          frameDeriv e k (fun y => v y k) y * (A t y).re := frameDeriv_fun_mul e k h3 h4
    have h6 : frameDeriv e k (fun y => f t y * (v y k * (A t y).re)) y =
        f t y * frameDeriv e k (fun y => v y k * (A t y).re) y +
          frameDeriv e k (f t) y * (v y k * (A t y).re) :=
      frameDeriv_fun_mul e k ((hf'.contMDiff t).mdifferentiableAt (by simp)) (h3.mul h4)
    rw [pathDeriv_unit_zero, pathDeriv_unit_succ, h2.deriv, h6, h5, timeCurvature]
    ring
  set J := ∫ p : ℝ × Y, |f p.1 p.2| * ‖A p.1 p.2‖ ∂(volume.prod (frameVolume e))
  have := isFiniteMeasure_frameVolume he
  have hJ : Integrable (fun p : ℝ × Y => |f p.1 p.2| * ‖A p.1 p.2‖) (volume.prod (frameVolume e)) :=
    (hf.1.continuous.abs.mul hA.continuous.norm).integrable_of_hasCompactSupport
      (hf.2.1.norm.mul_right)
  have h2 {g : ℝ → Y → ℝ} {w : Y → ℝ} {M : ℝ} (hw : ∀ y, |w y| ≤ M)
      (hg : ∀ t y, |g t y| ≤ ‖A t y‖) : ∫ p : ℝ × Y, |f p.1 p.2 * (w p.2 * g p.1 p.2)|
        ∂(volume.prod (frameVolume e)) ≤ |M| * J := by
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) (hJ.const_mul _)
      (.of_forall fun p => ?_)
    simp only [abs_mul]
    rw [mul_left_comm |M|]
    exact mul_le_mul_of_nonneg_left (mul_le_mul ((hw _).trans (le_abs_self M)) (hg _ _)
      (abs_nonneg _) (abs_nonneg M)) (abs_nonneg _)
  have i1 (k : Fin 3) := ((t1 k).pathDeriv he (unit 0)).integrable he
  have i2 (k : Fin 3) := ((t2 k).pathDeriv he (unit k.succ)).integrable he
  have i3 (k : Fin 3) := (t3 k).integrable he
  simp only [h1]
  refine (congrArg abs (integral_finsetSum Finset.univ fun k _ =>
    ((i1 k).sub (i2 k)).add (i3 k))).trans_le ?_
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  have h3 := (integral_add ((i1 k).sub (i2 k)) (i3 k)).trans
    (congrArg (· + _) (integral_sub (i1 k) (i2 k)))
  refine (congrArg abs h3).trans_le ((abs_add_le _ _).trans ?_)
  have h4 := (hC _ 0 (t1 k)).trans (mul_le_mul_of_nonneg_left
    (h2 (hM₁ k · trivial) fun t y => (abs_imPart_le (A t y) k).1) hC0)
  have h5 := (hC _ k.succ (t2 k)).trans (mul_le_mul_of_nonneg_left
    (h2 (hM₁ k · trivial) fun t y => (abs_imPart_le (A t y) 0).2) hC0)
  have h6 := abs_integral_le_integral_abs.trans
    (h2 (g := fun t y => (A t y).re) (hM₂ k · trivial) fun t y => (abs_imPart_le (A t y) 0).2)
  refine (add_le_add ((abs_sub _ _).trans (add_le_add h4 h5)) h6).trans_eq ?_
  ring

variable (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
include hn hn1

/-- **The square of the curvature** is a derivative. -/
theorem integral_timeCurvature_mul (hA : IsSmoothFunctionFamily A) {ψ : ℝ → Y → ℝ}
    (hψ : IsTestField Set.univ ψ) :
    let f (p : ℝ × Y) : ℝ := ∑ k,
      ((deriv (fun s => ψ s p.2) p.1 * imPart (A p.1 p.2) k -
          frameDeriv e k (ψ p.1) p.2 * (A p.1 p.2).re) *
            starCurvature he u (fun z => imPart (A p.1 z)) p.2 k +
        timeCurvature e A p.1 p.2 k * (frameDeriv e (k + 1) (ψ p.1) p.2 *
          imPart (A p.1 p.2) (k + 2) - frameDeriv e (k + 2) (ψ p.1) p.2 *
            imPart (A p.1 p.2) (k + 1) + ψ p.1 p.2 *
              (2 * starCurvature he u (fun z => imPart (A p.1 z)) p.2 k +
                areaComponent e (direction he u) (k + 1) (k + 2) p.2)))
    Integrable f (volume.prod (frameVolume e)) ∧ ∫ p, f p ∂(volume.prod (frameVolume e)) = 0 := by
  intro f
  have hψ' : IsSmoothFunctionFamily ψ := hψ.1
  have ha := smooth_apply (smooth_imPart hA)
  have h0 := smooth_re hA
  have hE := isSmoothFunctionFamily_timeCurvature (he := he) hA
  set B : ℝ → Y → Fin 3 → ℝ := fun t => starCurvature he u fun z => imPart (A t z) with hBd
  have hB (k : Fin 3) : IsSmoothFunctionFamily fun t y => B t y k :=
    isSmoothFunctionFamily_starCurvature hn (smooth_imPart hA) k
  -- a product with `ψ` is a test field
  have hT {f : ℝ → Y → ℝ} (hf : IsSmoothFunctionFamily f) :
      IsTestField Set.univ fun t y => ψ t y * f t y := hψ.bilin (.mul ℝ ℝ) hf
  -- the derivative in the time
  have hF : IsSmoothFunctionFamily fun t y => ∑ k, imPart (A t y) k * B t y k :=
    .sum fun k => smooth_mul (ha k) (hB k)
  have h1 : ∫ p : ℝ × Y, deriv (fun s => ψ s p.2 * ∑ k, imPart (A s p.2) k * B s p.2 k) p.1
      ∂(volume.prod (frameVolume e)) = 0 := by
    have h2 := (hT hF).integral_deriv_mul he (ψ := fun _ _ => 1) contMDiff_const
    simpa using h2
  have h2 (t : ℝ) (y : Y) : deriv (fun s => ψ s y * ∑ k, imPart (A s y) k * B s y k) t =
      ∑ k, (deriv (fun s => ψ s y) t * (imPart (A t y) k * B t y k) +
        ψ t y * (deriv (fun s => imPart (A s y) k) t * B t y k + imPart (A t y) k *
          frameCurl he (fun i y => timeCurvature e A t y i) k y)) := by
    have h3 := (hψ'.differentiableAt y t).hasDerivAt.fun_mul
      (HasDerivAt.fun_sum (u := Finset.univ) fun k _ =>
        ((ha k).differentiableAt y t).hasDerivAt.fun_mul ((hB k).differentiableAt y t).hasDerivAt)
    rw [h3.deriv, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    simp only [hBd, deriv_starCurvature_imPart hA]
  -- the curl of the product
  have h3 (t : ℝ) (y : Y) (k : Fin 3) : frameCurl he (fun i y => ψ t y * imPart (A t y) i) k y =
      ψ t y * (B t y k + areaComponent e (direction he u) (k + 1) (k + 2) y) +
        (frameDeriv e (k + 1) (ψ t) y * imPart (A t y) (k + 2) -
          frameDeriv e (k + 2) (ψ t) y * imPart (A t y) (k + 1)) := by
    have h4 (i j : Fin 3) : frameDeriv e i (fun y => ψ t y * imPart (A t y) j) y =
        ψ t y * frameDeriv e i (fun y => imPart (A t y) j) y +
          frameDeriv e i (ψ t) y * imPart (A t y) j :=
      frameDeriv_fun_mul e i ((hψ'.contMDiff t).mdifferentiableAt (by simp))
        (((ha j).contMDiff t).mdifferentiableAt (by simp))
    have h5 : B t y k = frameCurl he (fun i y => imPart (A t y) i) k y -
        areaComponent e (direction he u) (k + 1) (k + 2) y := rfl
    rw [h5, sub_add_cancel]
    simp only [frameCurl, h4, mul_sub, Finset.mul_sum, mul_left_comm (ψ t y)]
    ring
  have h4 (t : ℝ) : ∫ y, (∑ k, ψ t y * imPart (A t y) k *
      frameCurl he (fun i y => timeCurvature e A t y i) k y - ∑ k, timeCurvature e A t y k *
        frameCurl he (fun i y => ψ t y * imPart (A t y) i) k y) ∂frameVolume e = 0 := by
    have hψa : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun y k => ψ t y * imPart (A t y) k :=
      contMDiff_pi_space.2 fun k => (smooth_mul hψ' (ha k)).contMDiff t
    have hi {f g : Y → Fin 3 → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ f)
        (hg : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ g) : Integrable
          (fun y => ∑ k, f y k * frameCurl he (fun i y => g y i) k y) (frameVolume e) :=
      integrable_frameVolume he (continuous_finsetSum _ fun k _ =>
        (contMDiff_pi_space.1 hf k).continuous.mul
          (contMDiff_pi_space.1 (FrameHodge.contMDiff_frameCurl_pi he hg) k).continuous)
    rw [integral_sub (hi hψa (hE.contMDiff t)) (hi (hE.contMDiff t) hψa), sub_eq_zero]
    exact FrameHodge.integral_sum_mul_frameCurl_comm he hψa (hE.contMDiff t)
  have h5 (t : ℝ) : ∫ y, ∑ k, frameDeriv e k (fun y => ψ t y * (A t y).re) y * B t y k
      ∂frameVolume e = 0 :=
    (integral_sum_frameDeriv_mul_eq_zero he ((smooth_mul hψ' h0).contMDiff t)
      (fun k => (hB k).contMDiff t)
      (sum_frameDeriv_starCurvature hn hn1 ((smooth_imPart hA).contMDiff t))).2
  have h8 (t : ℝ) (y : Y) (k : Fin 3) : frameDeriv e k (fun y => ψ t y * (A t y).re) y =
      ψ t y * frameDeriv e k (fun y => (A t y).re) y + frameDeriv e k (ψ t) y * (A t y).re :=
    frameDeriv_fun_mul e k ((hψ'.contMDiff t).mdifferentiableAt (by simp))
      ((h0.contMDiff t).mdifferentiableAt (by simp))
  have t1 : IsTestField Set.univ fun t y =>
      deriv (fun s => ψ s y * ∑ k, imPart (A s y) k * B s y k) t := by
    simpa only [pathDeriv_unit_zero] using (hT hF).pathDeriv he (unit 0)
  have t2 : IsTestField Set.univ fun t y => ∑ k, ψ t y * imPart (A t y) k *
      frameCurl he (fun i y => timeCurvature e A t y i) k y - ∑ k, timeCurvature e A t y k *
        frameCurl he (fun i y => ψ t y * imPart (A t y) i) k y := by
    simp only [h3, ← deriv_starCurvature_imPart (u := u) hA]
    refine isTestField_of_eq_zero (he := he) hψ ((IsSmoothFunctionFamily.sum fun k =>
      smooth_mul (smooth_mul hψ' (ha k)) (hB k).deriv).sub (.sum fun k =>
        smooth_mul (smooth_apply hE k) ((smooth_mul hψ' ((hB k).add
          (LargeField.isSmoothFunctionFamily_const (contMDiff_areaComponent he hn _ _)))).add
            ((smooth_mul (hψ'.frameDeriv he _) (ha _)).sub
              (smooth_mul (hψ'.frameDeriv he _) (ha _)))))) fun t y h6 h7 => ?_
    simp only [h6, h7]
    simp
  have t3 : IsTestField Set.univ fun t y =>
      ∑ k, frameDeriv e k (fun y => ψ t y * (A t y).re) y * B t y k := by
    refine isTestField_of_eq_zero (he := he) hψ
      (.sum fun k => smooth_mul ((smooth_mul hψ' h0).frameDeriv he k) (hB k)) fun t y h6 h7 => ?_
    simp only [h8, h6, h7]
    simp
  have h6 : f = fun p => deriv (fun s => ψ s p.2 * ∑ k, imPart (A s p.2) k * B s p.2 k) p.1 -
      (∑ k, ψ p.1 p.2 * imPart (A p.1 p.2) k *
        frameCurl he (fun i y => timeCurvature e A p.1 y i) k p.2 -
          ∑ k, timeCurvature e A p.1 p.2 k *
            frameCurl he (fun i y => ψ p.1 y * imPart (A p.1 y) i) k p.2) -
      ∑ k, frameDeriv e k (fun y => ψ p.1 y * (A p.1 y).re) p.2 * B p.1 p.2 k := by
    funext p
    simp only [f, h2, h3, h8, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [timeCurvature, hBd]
    ring
  have i1 := t1.integrable he
  have i2 := t2.integrable he
  have i3 := t3.integrable he
  rw [h6]
  refine ⟨(i1.sub i2).sub i3, (integral_sub (i1.sub i2) i3).trans ?_⟩
  rw [integral_eq_zero (he := he) t3 h5, sub_zero]
  refine (integral_sub i1 i2).trans ?_
  rw [h1, integral_eq_zero (he := he) t2 h4, sub_zero]

/-- **The curvature** is bounded in mean square by its self-dual part and the connection. -/
theorem exists_integral_timeCurvature_sq_le {χ : ℝ → Y → ℝ} (hχ : IsTestField Set.univ χ) :
    ∃ C, 0 ≤ C ∧ ∀ A : ℝ → Y → ℍ[ℝ], IsSmoothFunctionFamily A →
      ∫ p : ℝ × Y, ∑ k, (χ p.1 p.2 * timeCurvature e A p.1 p.2 k) ^ 2
        ∂(volume.prod (frameVolume e)) ≤
          C * ∫ p in tsupport fun p : ℝ × Y => χ p.1 p.2,
            (‖pathCurvature he u A p.1 p.2‖ ^ 2 + ‖A p.1 p.2‖ ^ 2 + 1)
              ∂(volume.prod (frameVolume e)) := by
  have := isFiniteMeasure_frameVolume he
  have hχ' : IsSmoothFunctionFamily χ := hχ.1
  obtain ⟨M₀, hM₀⟩ := hχ.2.1.exists_bound_of_continuous hχ.1.continuous
  have hM₁ (k : Fin 4) := (hχ.pathDeriv he (unit k)).2.1.exists_bound_of_continuous
    (hχ.pathDeriv he (unit k)).1.continuous
  have hM₂ (k : Fin 3) := isCompact_univ.exists_bound_of_continuousOn
    (contMDiff_areaComponent he hn (k + 1) (k + 2)).continuous.continuousOn
  choose M₁ hM₁ using hM₁
  choose M₂ hM₂ using hM₂
  obtain ⟨M, hM⟩ := Finset.exists_le (insert M₀ (Finset.univ.image M₁ ∪ Finset.univ.image M₂))
  simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
    forall_eq_or_imp] at hM
  have hM0 (p : ℝ × Y) : |χ p.1 p.2| ≤ M := (hM₀ p).trans hM.1
  have hMt (t : ℝ) (y : Y) : |deriv (fun s => χ s y) t| ≤ M := by
    rw [← pathDeriv_unit_zero (e := e)]
    exact (hM₁ 0 (t, y)).trans (hM.2 _ (.inl ⟨0, rfl⟩))
  have hMk (t : ℝ) (y : Y) (k : Fin 3) : |frameDeriv e k (χ t) y| ≤ M := by
    rw [← pathDeriv_unit_succ]
    exact (hM₁ k.succ (t, y)).trans (hM.2 _ (.inl ⟨_, rfl⟩))
  have hMa (y : Y) (k : Fin 3) : |areaComponent e (direction he u) (k + 1) (k + 2) y| ≤ M :=
    (hM₂ k y trivial).trans (hM.2 _ (.inr ⟨k, rfl⟩))
  refine ⟨3 * ((2 * M ^ 2 + 1) ^ 2 * 60), by positivity, fun A hA => ?_⟩
  have h0 := integral_timeCurvature_mul (he := he) hn hn1 hA (ψ := fun t y => χ t y * χ t y)
    (hχ.bilin (.mul ℝ ℝ) hχ.1)
  extract_lets f at h0
  obtain ⟨h1, h2⟩ := h0
  set K := tsupport fun p : ℝ × Y => χ p.1 p.2
  set g : ℝ × Y → ℝ := fun p => ‖pathCurvature he u A p.1 p.2‖ ^ 2 + ‖A p.1 p.2‖ ^ 2 + 1
  have hg : IntegrableOn g K (volume.prod (frameVolume e)) :=
    ((((contMDiff_pathCurvature hn hA).continuous.norm.pow 2).add
      (hA.continuous.norm.pow 2)).add continuous_const).continuousOn.integrableOn_compact hχ.2.1
  have hK : MeasurableSet K := (isClosed_tsupport _).measurableSet
  have h3 (p : ℝ × Y) : ∑ k, (χ p.1 p.2 * timeCurvature e A p.1 p.2 k) ^ 2 ≤
      -f p + K.indicator (fun p => 3 * ((2 * M ^ 2 + 1) ^ 2 * 60) * g p) p := by
    obtain ⟨t, y⟩ := p
    have d1 : deriv (fun s => χ s y * χ s y) t =
        deriv (fun s => χ s y) t * χ t y + χ t y * deriv (fun s => χ s y) t :=
      ((hχ'.differentiableAt y t).hasDerivAt.fun_mul (hχ'.differentiableAt y t).hasDerivAt).deriv
    have d2 (k : Fin 3) : frameDeriv e k (fun y => χ t y * χ t y) y =
        χ t y * frameDeriv e k (χ t) y + frameDeriv e k (χ t) y * χ t y :=
      frameDeriv_fun_mul e k ((hχ'.contMDiff t).mdifferentiableAt (by simp))
        ((hχ'.contMDiff t).mdifferentiableAt (by simp))
    by_cases hp : (t, y) ∈ K
    · have hS (k : Fin 3) : |timeCurvature e A t y k +
          starCurvature he u (fun z => imPart (A t z)) y k| ≤ ‖pathCurvature he u A t y‖ := by
        have h4 := (abs_imPart_le (pathCurvature he u A t y) k).1
        rwa [show imPart (pathCurvature he u A t y) k = timeCurvature e A t y k +
          starCurvature he u (fun z => imPart (A t z)) y k by
            fin_cases k <;> simp [pathCurvature, imPart, timeCurvature, imQ_imI, imQ_imJ, imQ_imK]]
          at h4
      have hM0' : 0 ≤ M := (abs_nonneg _).trans (hM0 (t, y))
      have hw {a b c d : ℝ} (ha : |a| ≤ M) (hb : |b| ≤ ‖A t y‖) (hc : |c| ≤ M)
          (hd : |d| ≤ ‖A t y‖) : |a * b - c * d| ≤ 2 * M * ‖A t y‖ := by
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_mul]
        linarith [mul_le_mul ha hb (abs_nonneg _) hM0', mul_le_mul hc hd (abs_nonneg _) hM0']
      have h4 (k : Fin 3) := sq_le (e := χ t y * timeCurvature e A t y k)
        (s := χ t y * (timeCurvature e A t y k + starCurvature he u (fun z => imPart (A t z)) y k))
        (f := χ t y * areaComponent e (direction he u) (k + 1) (k + 2) y)
        ((abs_mul _ _).trans_le (mul_le_mul (hM0 (t, y)) (hS k) (abs_nonneg _) hM0'))
        (hw (hMt t y) (abs_imPart_le _ k).1 (hMk t y k) (abs_imPart_le (A t y) k).2)
        (hw (hMk t y (k + 1)) (abs_imPart_le _ (k + 2)).1 (hMk t y (k + 2))
          (abs_imPart_le _ (k + 1)).1)
        ((abs_mul _ _).trans_le ((mul_le_mul (hM0 (t, y)) (hMa y k) (abs_nonneg _) hM0').trans_eq
          (sq M).symm))
      refine (Finset.sum_le_sum fun k _ => h4 k).trans_eq ?_
      rw [Set.indicator_of_mem hp, Finset.sum_add_distrib, Finset.sum_neg_distrib]
      simp only [f, g, d1, d2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      congr 1
      · rw [neg_inj]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
      · push_cast
        ring
    · have h4 : χ t y = 0 := image_eq_zero_of_notMem_tsupport (f := fun p : ℝ × Y => χ p.1 p.2) hp
      rw [Set.indicator_of_notMem hp]
      simp [f, d1, d2, h4]
  have h4 := (integrable_indicator_iff hK).2 (hg.const_mul (3 * ((2 * M ^ 2 + 1) ^ 2 * 60)))
  refine (integral_mono_of_nonneg (.of_forall fun p => by positivity) (h1.neg.add h4)
    (.of_forall h3)).trans_eq ?_
  refine (integral_add h1.neg h4).trans ?_
  simp only [Pi.neg_apply]
  rw [integral_neg, h2, neg_zero, zero_add, integral_indicator hK, integral_const_mul]

end SeibergWitten.VortexSurface
