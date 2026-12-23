/-
The real part of the first correction of a vortex along a closed orbit vanishes.
-/
import Canon.Lemmas.SeibergWitten.PlaneVortex.Translations
import Canon.Lemmas.SeibergWitten.PlaneVortex.Uniqueness
import Canon.Lemmas.SeibergWitten.VortexLine.Approximate
import Canon.Lemmas.SeibergWitten.VortexLine.FormalSolution

/-!
# The real part of the correction

The first component of the correction of a vortex along a line solves an equation of second order,
whose right side is imaginary since the linear vector field has no divergence. So by the maximum
principle its real part, the multiplier of gauge fixing, vanishes.

## Main results

* `SeibergWitten.VortexLine.laplacian_correction`: the equation.
* `SeibergWitten.VortexLine.re_correction_eq_zero`: **the real part vanishes**.
* `SeibergWitten.VortexLine.IsFormalSolution.isCorrection`: the correction in the formal solution.
-/

open Complex Filter InnerProductSpace Laplacian SeibergWitten.PlaneVortex StableMappingClass.Moduli
open scoped ComplexConjugate ContDiff Manifold Topology

noncomputable section

namespace SeibergWitten.VortexLine

variable {κ ν : ℝ} {μ : ℂ} {q α : ℂ → ℂ} {y : ℂ → EuclideanSpace ℂ (Fin 2)}

private theorem wirtinger_flow (z : ℂ) :
    DifferentiableAt ℝ (flow ν μ) z ∧ wirtinger (flow ν μ) z = I * ν := by
  let L : ℂ →L[ℝ] ℂ := (I * ν : ℂ) • .id ℝ ℂ + μ • conjCLE.toContinuousLinearMap
  have hL : flow ν μ = L := rfl
  refine ⟨hL ▸ L.differentiableAt, (eq_wirtinger_of_fderiv_apply (b := μ) fun v => ?_).1⟩
  rw [hL, L.fderiv]
  rfl

/-- **The equation** of the first component of the correction of a vortex. -/
theorem laplacian_correction (hα : IsVortex κ q α) (hκ : 0 ≤ κ) (hy : ContDiff ℝ ∞ y)
    (h : ∀ z, adjointLinearised κ q α y z + I • flow ν μ z • translationMode κ q α z = 0) (z : ℂ) :
    Δ (fun w => y w 0) z = 2 * κ * ‖α z‖ ^ 2 * y z 0 - I * √(2 * κ) * ν * (1 - ‖α z‖ ^ 2) := by
  have hy' (i : Fin 2) : ContDiff ℝ ∞ fun w => y w i :=
    ((EuclideanSpace.proj i : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ).restrictScalars ℝ).contDiff.comp hy
  have hs : √(2 * κ) = 2 * √(κ / 2) := by
    rw [show 2 * κ = 2 ^ 2 * (κ / 2) by ring, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq zero_le_two]
  have hs' : (√(κ / 2) : ℂ) ^ 2 = κ / 2 := by
    exact_mod_cast Real.sq_sqrt (div_nonneg hκ zero_le_two)
  have h0 (w : ℂ) : -(2 * wirtingerBar (fun w => y w 0) w) +
      I * √(2 * κ) * conj (α w) * y w 1 +
        I * (flow ν μ w * (I * √(κ / 2) * (1 - ‖α w‖ ^ 2))) = 0 := congrArg (· 0) (h w)
  have h1 : -del q (fun w => y w 1) z - I * √(2 * κ) * α z * y z 0 +
      I * (flow ν μ z * (del q α z / 2)) = 0 := congrArg (· 1) (h z)
  have hα' := hα.contDiff_section.differentiable (by simp) z
  have hc : DifferentiableAt ℝ (fun w => conj (α w)) z := conjCLE.differentiableAt.comp z hα'
  have hy1 := (hy' 1).differentiable (by simp) z
  obtain ⟨hF, hF'⟩ := wirtinger_flow (ν := ν) (μ := μ) z
  have h2 : wirtingerBar (fun w => y w 0) = fun w => I * √(κ / 2) * (y w 1 * conj (α w)) +
      (-(√(κ / 2) / 2) * flow ν μ w + √(κ / 2) / 2 * (flow ν μ w * (α w * conj (α w)))) :=
    funext fun w => by
      have h3 := h0 w
      rw [hs] at h3
      push_cast at h3
      rw [mul_conj']
      linear_combination -h3 / 2 + flow ν μ w * √(κ / 2) * (1 - ‖α w‖ ^ 2) / 2 * I_mul_I
  have h3 := (wirtinger_mul_conj (q := q) hy1 hα').1
  have h4 := (wirtinger_mul_conj (q := q) hα' hα').1
  rw [hα.dbar_eq_zero, map_zero, mul_zero, add_zero] at h3 h4
  have hA : DifferentiableAt ℝ (fun w => y w 1 * conj (α w)) z := hy1.fun_mul hc
  have hB : DifferentiableAt ℝ (fun w => α w * conj (α w)) z := hα'.fun_mul hc
  rw [laplacian_eq_wirtinger (contDiff_infty.1 (hy' 0) 2).contDiffAt,
    ← LowDimensionalTopology.TwistedHodge.wirtinger_wirtingerBar_comm (contDiff_infty.1 (hy' 0) 2), h2,
    (wirtinger_add (hA.const_mul _) ((hF.const_mul _).fun_add ((hF.fun_mul hB).const_mul _))).1,
    (wirtinger_add (hF.const_mul _) ((hF.fun_mul hB).const_mul _)).1, (wirtinger_const_mul _ hA).1,
    (wirtinger_const_mul _ hF).1, (wirtinger_const_mul _ (hF.fun_mul hB)).1,
    (wirtinger_mul hF hB).1, hF', hs]
  rw [hs] at h1
  push_cast at h1 ⊢
  generalize (√(κ / 2) : ℂ) = r at *
  linear_combination 2 * I * r * h3 + r * flow ν μ z * h4 - 2 * I * r * conj (α z) * h1 +
    4 * (α z * conj (α z)) * y z 0 * hs' + (2 * κ * y z 0 + 2 * r * I * ν) * mul_conj' (α z) +
    (r * conj (α z) * flow ν μ z * del q α z - 4 * r ^ 2 * α z * conj (α z) * y z 0) * I_mul_I

/-- Decaying functions tend to zero at infinity. -/
theorem HasDecay.tendsto_cocompact {f : ℝ × ℂ → ℂ} (hf : HasDecay f) (t : ℝ) :
    Tendsto (fun z => f (t, z)) (cocompact ℂ) (𝓝 0) := by
  obtain ⟨c, hc, h⟩ := hf
  obtain ⟨C, hC⟩ := h.exists_le 0
  refine squeeze_zero_norm (fun z => by simpa using hC (t, z)) ?_
  have h1 := (tendsto_norm_cocompact_atTop (E := ℂ)).const_mul_atTop_of_neg (neg_neg_of_pos hc)
  simpa using (Real.tendsto_exp_atBot.comp h1).const_mul C

/-- **The real part vanishes**: the correction needs no multiplier of gauge fixing. -/
theorem re_correction_eq_zero (hα : IsVortex κ q α) (hκ : 0 ≤ κ) (hy : ContDiff ℝ ∞ y)
    (h0 : Tendsto (fun z => y z 0) (cocompact ℂ) (𝓝 0))
    (h : ∀ z, adjointLinearised κ q α y z + I • flow ν μ z • translationMode κ q α z = 0) (z : ℂ) :
    (y z 0).re = 0 := by
  have hf : ContDiff ℝ 2 fun w => y w 0 :=
    contDiff_infty.1 (((EuclideanSpace.proj 0 : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ).restrictScalars
      ℝ).contDiff.comp hy) 2
  have hu (w : ℂ) : Δ (fun w => (y w 0).re) w = 2 * κ * ‖α w‖ ^ 2 * (y w 0).re := by
    have h1 : Δ (fun w => (y w 0).re) w = (Δ (fun w => y w 0) w).re :=
      hf.contDiffAt.laplacian_CLM_comp_left (l := reCLM)
    have h2 : Δ (fun w => y w 0) w = (2 * κ * ‖α w‖ ^ 2 : ℝ) * y w 0 -
        (√(2 * κ) * ν * (1 - ‖α w‖ ^ 2) : ℝ) * I := by
      rw [laplacian_correction hα hκ hy h]
      push_cast
      ring
    rw [h1, h2, sub_re, re_ofReal_mul, re_ofReal_mul, I_re, mul_zero, sub_zero]
  have hr : ContDiff ℝ 2 fun w => (y w 0).re := reCLM.contDiff.comp hf
  have ht : Tendsto (fun w => (y w 0).re) (cocompact ℂ) (𝓝 0) := (continuous_re.tendsto 0).comp h0
  refine le_antisymm (nonpos_of_laplacian_nonneg hr ht (fun w hw => ?_) z)
    (neg_nonpos.1 (nonpos_of_laplacian_nonneg hr.neg (by simpa using ht.neg) (fun w hw => ?_) z))
  · rw [hu]
    positivity
  · rw [show (fun w => -(y w 0).re) = -fun w => (y w 0).re from rfl, laplacian_neg, Pi.neg_apply,
      hu, ← mul_neg]
    exact mul_nonneg (by positivity) hw.le

/-- The first coefficient of the formal solution is the correction of the vortex. -/
theorem IsFormalSolution.isCorrection {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    {T : LinearTube e} {x y : ℕ → ℝ → ℂ → EuclideanSpace ℂ (Fin 2)} (hα : IsVortex κ q α)
    (hκ : 0 ≤ κ) (h : IsFormalSolution κ q α T.period T.rotation T.shear x y) :
    IsCorrection T κ q α (y 1) := by
  have h1 (t : ℝ) (z : ℂ) : adjointLinearised κ q α (y 1 t) z +
      I • flow (T.rotation t) (T.shear t) z • translationMode κ q α z = 0 := by
    have h0 : !₂[(0 : ℂ), 0] = 0 := by
      ext i
      fin_cases i <;> rfl
    have h1 := h.first_eq 0 t z
    simpa [h.first_zero, h.first_one, h.second_zero, transport, bracketFirst, along, del, dbar,
      wirtinger, wirtingerBar, Finset.Nat.antidiagonal_succ, h0, add_comm] using h1
  exact ⟨(h.isDecaying 1).2, fun t => (h.periodic 1 t).2, fun t => re_correction_eq_zero hα hκ
    ((h.isDecaying 1).2.1.comp (contDiff_prodMk_right t))
      (((h.isDecaying 1).2.apply 0).tendsto_cocompact t) (h1 t), h1⟩

end SeibergWitten.VortexLine
