/-
The contact forms of ellipsoids on the three-sphere.
-/
import Canon.Lemmas.Manifold.DifferentialForm.FunctionWedge
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Ellipsoids

The unit sphere of `ℂ²` has the contact forms `(im (z̄ dz) + T im (w̄ dw)) / 2 π`. Their Reeb flows
are `(e ^ (2 π i t) z, e ^ (2 π i t / T) w)`, with closed orbits of the lengths `1` and `T`.

## Main definitions

* `SeibergWitten.HeegaardPlug.toricForm T`: the contact form.
* `SeibergWitten.HeegaardPlug.sphereLine T`: the lines of its Reeb flow.
-/

open Complex Manifold Metric
open scoped ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The contact form `(im (z̄ dz) + T im (w̄ dw)) / 2 π` on the unit sphere of `ℂ²`. -/
def toricForm (T : ℝ) :
    (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ :=
  let y (i : Fin 4) (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : ℝ := x.1 i
  let area (i j : Fin 4) (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    y i x • differential (𝓡 3) (y j) x - y j x • differential (𝓡 3) (y i) x
  fun x => (2 * π)⁻¹ • (area 0 1 x + T • area 2 3 x)

theorem isSmoothForm_toricForm (T : ℝ) : IsSmoothForm (𝓡 3) (toricForm T) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hy (i : Fin 4) : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞
      fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => x.1 i :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contMDiff.comp
      (contMDiff_coe_sphere (E := EuclideanSpace ℝ (Fin 4)) (n := 3))
  have h (i j : Fin 4) := ((isSmoothForm_differential (hy j)).fun_smul (hy i)).sub
    ((isSmoothForm_differential (hy i)).fun_smul (hy j))
  exact ((h 0 1).add ((h 2 3).const_smul T)).const_smul (2 * π)⁻¹

/-- The line of the point `q` of the disc of radius `2`, at the time `t`. At the time `0` it has the
coordinates `z = q / 2` and `w > 0`. -/
def sphereLine (T : ℝ) (p : ℂ × ℝ) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  let z : ℂ := exp (2 * π * p.2 * I) * (p.1 / max 2 ‖p.1‖)
  let w : ℂ := exp (2 * π * (p.2 / T) * I) * √(1 - ‖p.1‖ ^ 2 / 4)
  ⟨!₂[z.re, z.im, w.re, w.im], by
    have h1 : ‖z‖ = ‖p.1‖ / max 2 ‖p.1‖ := by
      have h := norm_exp_ofReal_mul_I (2 * π * p.2)
      push_cast at h
      rw [norm_mul, h, one_mul, norm_div, norm_real, Real.norm_of_nonneg (by positivity)]
    have h2 : ‖w‖ = √(1 - ‖p.1‖ ^ 2 / 4) := by
      have h := norm_exp_ofReal_mul_I (2 * π * (p.2 / T))
      push_cast at h
      rw [norm_mul, h, one_mul, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have h3 : ‖z‖ ^ 2 + ‖w‖ ^ 2 = 1 := by
      rw [h1, h2]
      rcases le_total ‖p.1‖ 2 with h | h
      · rw [max_eq_left h, Real.sq_sqrt (by nlinarith [norm_nonneg p.1])]
        ring
      · rw [max_eq_right h, Real.sqrt_eq_zero'.2 (by nlinarith), div_self (by linarith)]
        norm_num
    rw [Complex.sq_norm, Complex.sq_norm, normSq_apply, normSq_apply] at h3
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_four]
    simp only [Matrix.cons_val, Real.norm_eq_abs, sq_abs]
    linarith⟩

end SeibergWitten.HeegaardPlug
