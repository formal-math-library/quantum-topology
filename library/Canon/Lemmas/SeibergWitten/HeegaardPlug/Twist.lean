/-
A diffeomorphism of the plane that preserves the area and moves the origin.
-/
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The twist of the disc

The circles about the point `-1 / 5` are turned by angles that depend on the radius. Far from the
point the angle is zero.

## Main results

* `SeibergWitten.HeegaardPlug.exists_twist`: the map and its generating function.
-/

open Complex Manifold Set
open scoped ComplexConjugate ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- **The twist**: a diffeomorphism of the plane that preserves the area, moves `0` and is the
identity off a disc, with its generating function. -/
theorem exists_twist : ∃ (f : ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ) (τ : ℂ → ℝ), ContDiff ℝ ∞ τ ∧ f 0 ≠ 0 ∧
    (∀ q, 2 / 5 ≤ ‖q + 1 / 5‖ → f q = q ∧ τ q = 0) ∧ ∀ q v, fderiv ℝ τ q v =
      ((conj q * v).im - (conj (f q) * fderiv ℝ f q v).im) / (8 * π) := by
  let κ (y : ℝ) : ℝ := Real.smoothTransition (3 / 2 - 10 * y)
  have hκ : ContDiff ℝ ∞ κ := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hκ0 {y : ℝ} (hy : 3 / 20 ≤ y) : κ y = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  let y (q : ℂ) : ℝ := ‖q + 1 / 5‖ ^ 2
  have hy : ContDiff ℝ ∞ y := (contDiff_norm_sq ℝ).comp (by fun_prop)
  let u (s : ℝ) (q : ℂ) : ℂ := exp ((s * κ (y q) : ℝ) * I) * (q + 1 / 5)
  have hus s : ContDiff ℝ ∞ (u s) := by
    have h1 : ContDiff ℝ ∞ fun q => ((s * κ (y q) : ℝ) : ℂ) :=
      ofRealCLM.contDiff.comp (contDiff_const.mul (hκ.comp hy))
    exact (h1.mul contDiff_const).cexp.mul (by fun_prop)
  have hu1 s q : ‖u s q‖ = ‖q + 1 / 5‖ := by
    simp only [u]
    rw [norm_mul, norm_exp_ofReal_mul_I, one_mul]
  have hinv s q : u (-s) (u s q - 1 / 5) = q + 1 / 5 := by
    have h1 : y (u s q - 1 / 5) = y q := by
      simp only [y]
      rw [sub_add_cancel, hu1]
    simp only [u] at h1 ⊢
    rw [h1, sub_add_cancel, ← mul_assoc, ← Complex.exp_add]
    push_cast
    rw [neg_mul, neg_mul, neg_add_cancel, Complex.exp_zero, one_mul]
  let f : ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ :=
    { toFun := fun q => u 1 q - 1 / 5
      invFun := fun q => u (-1) q - 1 / 5
      left_inv := fun q => sub_eq_of_eq_add (hinv 1 q)
      right_inv := fun q => sub_eq_of_eq_add (by simpa only [neg_neg] using hinv (-1) q)
      contMDiff_toFun := ((hus 1).sub contDiff_const).contMDiff
      contMDiff_invFun := ((hus (-1)).sub contDiff_const).contMDiff }
  have hf q : f q = u 1 q - 1 / 5 := rfl
  let K (y : ℝ) : ℝ := ∫ s in (3 / 20)..y, κ s
  have hK' y : HasDerivAt K (κ y) y := (hκ.continuous.integral_hasStrictDerivAt _ y).hasDerivAt
  have hK : ContDiff ℝ ∞ K := contDiff_infty_iff_deriv.2
    ⟨fun y => (hK' y).differentiableAt, by rwa [funext fun y => (hK' y).deriv]⟩
  let τ (q : ℂ) : ℝ := (K (y q) - y q * κ (y q) + (u 1 q - q).im / 5) / (8 * π)
  have hτ : ContDiff ℝ ∞ τ :=
    (((hK.comp hy).sub (hy.mul (hκ.comp hy))).add
      ((imCLM.contDiff.comp ((hus 1).sub contDiff_id)).div_const 5)).div_const _
  refine ⟨f, τ, hτ, fun h0 => ?_, fun q hq => ?_, fun q v => ?_⟩
  · have h1 : κ (y 0) = 1 := by
      refine Real.smoothTransition.one_of_one_le ?_
      simp only [y]
      norm_num
    have h2 : exp I = 1 := by
      have h3 : exp ((1 * κ (y 0) : ℝ) * I) * (0 + 1 / 5) - 1 / 5 = 0 := h0
      rw [h1] at h3
      push_cast at h3
      rw [one_mul, one_mul, zero_add] at h3
      linear_combination 5 * h3
    have h3 := congrArg im h2
    rw [← one_mul I, ← ofReal_one, exp_ofReal_mul_I_im] at h3
    exact (Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])).ne' h3
  · have h1 : 3 / 20 ≤ y q := by
      simp only [y]
      nlinarith
    have h2 : u 1 q = q + 1 / 5 := by
      simp only [u]
      rw [hκ0 h1, mul_zero, ofReal_zero, zero_mul, Complex.exp_zero, one_mul]
    have h3 : K (y q) = 0 := by
      refine (intervalIntegral.integral_congr fun s hs => ?_).trans intervalIntegral.integral_zero
      rw [uIcc_of_le h1] at hs
      exact hκ0 hs.1
    refine ⟨by rw [hf, h2, add_sub_cancel_right], ?_⟩
    simp only [τ]
    rw [h3, hκ0 h1, h2, add_sub_cancel_left]
    norm_num
  · have hc : HasDerivAt (fun t : ℝ => q + t * v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const v).const_add q
    have hc0 : q = (fun t : ℝ => q + t * v) 0 := by simp
    have hy1 := ((hy.differentiable (by simp) q).hasFDerivAt).comp_hasDerivAt_of_eq 0 hc hc0
    have hκ1 := ((hκ.differentiable (by simp) (y q)).hasDerivAt).comp_of_eq 0 hy1 (by simp)
    have hK1 := (hK' (y q)).comp_of_eq 0 hy1 (by simp)
    have hu2 := (((hκ1.const_mul 1).ofReal_comp.mul_const I).cexp).mul (hc.add_const (1 / 5))
    have hτ1 := ((hK1.sub (hy1.mul hκ1)).add
      ((imCLM.hasFDerivAt.comp_hasDerivAt 0 (hu2.sub hc)).div_const 5)).div_const (8 * π)
    have hf1 := ((f.contMDiff.contDiff.differentiable (by simp) q).hasFDerivAt
      |>.comp_hasDerivAt_of_eq 0 hc hc0).unique (hu2.sub_const (1 / 5))
    have hτ2 := ((hτ.differentiable (by simp) q).hasFDerivAt
      |>.comp_hasDerivAt_of_eq 0 hc hc0).unique hτ1
    simp only [Function.comp_apply, ofReal_zero, zero_mul, add_zero, one_mul] at hf1 hτ2
    rw [hτ2, hf]
    congr 1
    rw [hf1]
    simp only [u, one_mul]
    set a := deriv κ (y q) * fderiv ℝ y q v
    set e := exp (κ (y q) * I)
    have he : conj e * e = 1 := by
      rw [← Complex.exp_conj, ← Complex.exp_add, map_mul, conj_ofReal, conj_I, mul_neg,
        neg_add_cancel, Complex.exp_zero]
    have hy2 : conj (q + 1 / 5) * (q + 1 / 5) = y q := by
      rw [conj_mul']
      exact (ofReal_pow _ _).symm
    have hfin : conj (e * (q + 1 / 5) - 1 / 5) * (e * (a * I) * (q + 1 / 5) + e * v) =
        (y q * a : ℝ) * I + conj q * v - (e * (a * I) * (q + 1 / 5) + e * v - v) / 5 := by
      simp only [map_add, map_sub, map_mul, map_div₀, map_one, map_ofNat] at hy2 ⊢
      push_cast
      linear_combination (conj q + 1 / 5) * (a * I * (q + 1 / 5) + v) * he + a * I * hy2
    have h5 (z : ℂ) : (z / 5).im = z.im / 5 := by simp
    rw [hfin, sub_im, add_im, im_ofReal_mul, I_im, h5, imCLM_apply]
    ring

end SeibergWitten.HeegaardPlug
