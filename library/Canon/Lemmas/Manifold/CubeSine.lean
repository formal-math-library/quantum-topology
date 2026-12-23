/-
A bounded function on the flat cube which is square integrable but not of Sobolev class one.
-/
import Canon.Lemmas.Manifold.CubeFrame
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.L2Space

/-!
# A square integrable function outside `L²_1`

On the flat cube, the space `Fin 3 → ℝ` with the frame `(1 + (x i)²) ∂/∂(x i)` of finite volume
(`Manifold.cubeFrame`), the bounded smooth function `sin (x 0)` is square integrable.  Its
derivative along the first frame field is `(1 + (x 0)²) cos (x 0)`, and the integral of the
square of this function for the volume of the cube is infinite: in the flat coordinate
`θ = arctan (x 0)` the function is `sin (tan θ)`, which oscillates faster and faster near the
faces `θ = ± π / 2`.  Since weak derivatives are unique, the function has no square integrable
weak derivative: it is of class `L²` and not of class `L²_1`
(`Manifold.memLp_cubeFrame_sin`, `Manifold.not_memFrameL2Sobolev_one_cubeFrame_sin`).
-/

open scoped Manifold ContDiff
open MeasureTheory Set

noncomputable section

namespace Manifold

/-- The function `sin (x 0)` on the space of triples is smooth. -/
theorem contDiff_sin_apply_zero : ContDiff ℝ ∞ fun x : Fin 3 → ℝ => Real.sin (x 0) :=
  Real.contDiff_sin.comp (contDiff_apply ℝ ℝ 0)

/-- The derivative of `sin (x 0)` along the first field of the flat cube. -/
theorem frameDeriv_cubeFrame_sin (x : Fin 3 → ℝ) :
    frameDeriv cubeFrame 0 (fun x : Fin 3 → ℝ => Real.sin (x 0)) x =
      (1 + x 0 ^ 2) * Real.cos (x 0) := by
  rw [frameDeriv_cubeFrame]
  have h : HasFDerivAt (fun x : Fin 3 → ℝ => Real.sin (x 0))
      (Real.cos (x 0) • (ContinuousLinearMap.proj 0 : (Fin 3 → ℝ) →L[ℝ] ℝ)) x :=
    (hasFDerivAt_apply 0 x).sin
  rw [h.fderiv]
  simp

/-- The function `sin (x 0)` is square integrable on the flat cube, which has finite volume. -/
theorem memLp_cubeFrame_sin :
    MemLp (fun x : Fin 3 → ℝ => Real.sin (x 0)) 2 (frameVolume cubeFrame) :=
  MemLp.of_bound contDiff_sin_apply_zero.continuous.aestronglyMeasurable 1
    (ae_of_all _ fun x => by simpa using Real.abs_sin_le_one (x 0))

/-- The energy density of `sin (x 0)` on the flat cube is not integrable: its integral over the
slab `0 ≤ x 0 ≤ T` is at least `π ^ 2 * (T - 1) / 2`. -/
theorem not_integrable_cubeDensity_mul_sq :
    ¬ Integrable fun x : Fin 3 → ℝ => cubeDensity x * ((1 + x 0 ^ 2) * Real.cos (x 0)) ^ 2 := by
  intro hK
  set K : (Fin 3 → ℝ) → ℝ := fun x => cubeDensity x * ((1 + x 0 ^ 2) * Real.cos (x 0)) ^ 2
    with hKdef
  have hK0 : ∀ x, 0 ≤ K x := fun x => mul_nonneg (cubeDensity_pos x).le (sq_nonneg _)
  set C : ℝ := ∫ x, K x with hC
  set T : ℝ := 2 * C / Real.pi ^ 2 + 2 with hT
  have hC0 : 0 ≤ C := integral_nonneg hK0
  have hT0 : 0 ≤ T := by positivity
  -- the slab
  set S : Set (Fin 3 → ℝ) := {x | x 0 ∈ Icc 0 T} with hS
  have hSm : MeasurableSet S := measurableSet_Icc.preimage (measurable_pi_apply 0)
  have h1 : ∫ x in S, K x ≤ C := setIntegral_le_integral hK (ae_of_all _ hK0)
  -- the integral over the slab as a product
  set F : Fin 3 → ℝ → ℝ := fun i =>
    if i = 0 then (Icc 0 T).indicator fun t => (1 + t ^ 2) * Real.cos t ^ 2
    else fun t => (1 + t ^ 2)⁻¹ with hF
  have h2 : ∫ x in S, K x = ∫ x : Fin 3 → ℝ, ∏ i, F i (x i) := by
    rw [← integral_indicator hSm]
    congr 1
    funext x
    have h10 : (1 : Fin 3) ≠ 0 := by decide
    have h20 : (2 : Fin 3) ≠ 0 := by decide
    simp only [hF, hKdef, cubeDensity, Fin.prod_univ_three, h10, h20, ↓reduceIte]
    by_cases hx : x 0 ∈ Icc 0 T
    · rw [indicator_of_mem (show x ∈ S from hx), indicator_of_mem hx]
      have hpos : (1 + x 0 ^ 2) ≠ 0 := by positivity
      field_simp
    · rw [indicator_of_notMem (show x ∉ S from hx), indicator_of_notMem hx]
      ring
  have h3 : ∫ x : Fin 3 → ℝ, ∏ i, F i (x i) = ∏ i, ∫ t, F i t :=
    integral_fintype_prod_volume_eq_prod F
  have h4 : ∏ i, ∫ t, F i t =
      (∫ t in Icc 0 T, (1 + t ^ 2) * Real.cos t ^ 2) * Real.pi * Real.pi := by
    have h10 : (1 : Fin 3) ≠ 0 := by decide
    have h20 : (2 : Fin 3) ≠ 0 := by decide
    simp only [hF, Fin.prod_univ_three, h10, h20, ↓reduceIte]
    rw [integral_indicator measurableSet_Icc, integral_univ_inv_one_add_sq]
  have h5 : (T - 1) / 2 ≤ ∫ t in Icc 0 T, (1 + t ^ 2) * Real.cos t ^ 2 := by
    have hcos : ∫ t in Icc 0 T, Real.cos t ^ 2 = (Real.cos T * Real.sin T + T) / 2 := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT0, integral_cos_sq]
      simp
    have hmono : ∫ t in Icc 0 T, Real.cos t ^ 2 ≤
        ∫ t in Icc 0 T, (1 + t ^ 2) * Real.cos t ^ 2 := by
      refine setIntegral_mono_on ?_ ?_ measurableSet_Icc fun t _ => ?_
      · exact (by fun_prop : Continuous fun t : ℝ => Real.cos t ^ 2).integrableOn_Icc
      · exact (by fun_prop : Continuous fun t : ℝ => (1 + t ^ 2) * Real.cos t ^ 2).integrableOn_Icc
      · nlinarith [sq_nonneg t, sq_nonneg (Real.cos t)]
    have hsc : -1 ≤ Real.cos T * Real.sin T := by
      nlinarith [Real.sin_sq_add_cos_sq T, sq_nonneg (Real.cos T + Real.sin T)]
    linarith
  have hpi : 0 < Real.pi ^ 2 := by positivity
  have h6 : (T - 1) / 2 * Real.pi * Real.pi ≤ C := by
    calc (T - 1) / 2 * Real.pi * Real.pi
        ≤ (∫ t in Icc 0 T, (1 + t ^ 2) * Real.cos t ^ 2) * Real.pi * Real.pi := by
          gcongr
      _ = ∫ x in S, K x := by rw [h2, h3, h4]
      _ ≤ C := h1
  have h7 : (T - 1) / 2 * Real.pi * Real.pi = C + Real.pi ^ 2 / 2 := by
    rw [hT]
    field_simp
    ring
  linarith

/-- The derivative of `sin (x 0)` along the first field of the flat cube is not square
integrable for the volume of the cube. -/
theorem not_memLp_frameDeriv_cubeFrame_sin :
    ¬ MemLp (frameDeriv cubeFrame 0 fun x : Fin 3 → ℝ => Real.sin (x 0)) 2
      (frameVolume cubeFrame) := by
  intro h
  have h2 := (memLp_two_iff_integrable_sq_norm h.1).mp h
  rw [integrable_cubeFrame_iff] at h2
  refine not_integrable_cubeDensity_mul_sq (h2.congr (ae_of_all _ fun x => ?_))
  simp only [smul_eq_mul, frameDeriv_cubeFrame_sin, Real.norm_eq_abs, sq_abs]

/-- The bounded function `sin (x 0)` is not of Sobolev class `L²_1` on the flat cube: its weak
derivative along the first frame field is the classical one, which is not square integrable. -/
theorem not_memFrameL2Sobolev_one_cubeFrame_sin :
    ¬ MemFrameL2Sobolev isLocalFrameOn_cubeFrame 1 fun x : Fin 3 → ℝ => Real.sin (x 0) := by
  rintro ⟨-, g, hg⟩
  obtain ⟨hw, hL⟩ := hg 0
  have hcl := isWeakFrameDeriv_cubeFrame (contDiff_sin_apply_zero.of_le (by simp)) (0 : Fin 3)
  exact not_memLp_frameDeriv_cubeFrame_sin ((memLp_congr_ae (hw.ae_eq hcl)).mp hL.memLp)

end Manifold
