/-
A cigar with a cylindrical end, and the perturbation on the twisted solid torus.
-/
import Canon.Lemmas.SeibergWitten.SolidTorus.Frame
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# A cigar, and the perturbation

There is a smooth metric factor `q` on the plane of non-negative curvature which is `1 / σ` far
out, where `q |dw|²` is the cylinder `dt² + dθ²`, `t = log |w|`; and there is a two-form with any
given component on the plane of `e 1`, `e 2` and no other.

## Main results

* `SeibergWitten.SolidTorus.exists_cigar`: the cigar.
* `SeibergWitten.SolidTorus.exists_torusPerturbation`: the two-form.
-/

open scoped Manifold ContDiff
open Set Filter Topology MeasureTheory Manifold

noncomputable section

namespace SeibergWitten.SolidTorus

/-- **A cigar**: smooth, positive, bounded, of infinite area, of non-negative curvature and equal
to `1 / σ` from `σ = 2` on, where the curvature vanishes. -/
theorem exists_cigar : ∃ q : ℝ → ℝ, ContDiff ℝ ∞ q ∧ (∀ σ, 0 ≤ σ → 0 < q σ) ∧
    (∃ L, ∀ σ, 0 ≤ σ → q σ ≤ L) ∧ Tendsto (fun T => ∫ τ in (0 : ℝ)..T, q τ) atTop atTop ∧
    (∀ σ, 2 ≤ σ → q σ = σ⁻¹ ∧ gaussCurvature q σ = 0) ∧
    ∀ σ, 0 ≤ σ → 0 ≤ gaussCurvature q σ := by
  set ρ : ℝ → ℝ := fun t => Real.smoothTransition (t - 1)
  have hρs : ContDiff ℝ ∞ ρ := Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  set m : ℝ → ℝ := fun t => ρ t / t
  have hm : ContDiff ℝ ∞ m := contDiff_iff_contDiffAt.2 fun t => by
    rcases lt_or_ge t 1 with ht | ht
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds ht] with x hx
      simp [m, ρ,
        Real.smoothTransition.zero_of_nonpos (by linarith [show x < 1 from hx] : x - 1 ≤ 0)]
    · exact hρs.contDiffAt.div contDiffAt_id (by simp; linarith)
  have hm0 : ∀ t, 0 ≤ t → 0 ≤ m t := fun t ht =>
    div_nonneg (Real.smoothTransition.nonneg _) ht
  set G : ℝ → ℝ := fun σ => ∫ t in (2 : ℝ)..σ, m t
  have hGd : ∀ σ, HasDerivAt G (m σ) σ := fun σ =>
    (hm.continuous.integral_hasStrictDerivAt 2 σ).hasDerivAt
  have hG : ContDiff ℝ ∞ G := contDiff_infty_iff_deriv.2
    ⟨fun σ => (hGd σ).differentiableAt, by rwa [funext fun σ => (hGd σ).deriv]⟩
  set q : ℝ → ℝ := fun σ => Real.exp (-G σ - Real.log 2)
  have hq : ContDiff ℝ ∞ q := (hG.neg.sub contDiff_const).exp
  have hqd : ∀ σ, HasDerivAt q (-(m σ) * q σ) σ := fun σ =>
    ((hGd σ).neg.sub_const (Real.log 2)).exp.congr_deriv (by simp [q]; ring)
  -- the scale and its derivative
  have hR : radialScale q = fun σ => Real.exp ((G σ + Real.log 2) / 2) := funext fun σ => by
    rw [radialScale, Real.sqrt_eq_rpow, ← Real.exp_mul, ← Real.exp_neg]
    ring_nf
  have hRd : ∀ σ, HasDerivAt (radialScale q) (m σ / 2 * radialScale q σ) σ := fun σ => by
    rw [hR]
    exact (((hGd σ).add_const (Real.log 2)).div_const 2).exp.congr_deriv (by ring)
  have hK : ∀ σ, gaussCurvature q σ = 2 * radialScale q σ ^ 2 * deriv (fun t => t * m t) σ :=
      fun σ => by
    have hmd := (hm.differentiable (by simp) σ).hasDerivAt
    have hp : HasDerivAt (fun t => m t / 2 * radialScale q t) _ σ := (hmd.div_const 2).mul (hRd σ)
    rw [gaussCurvature, show deriv (radialScale q) = fun t => m t / 2 * radialScale q t from
      funext fun t => (hRd t).deriv, hp.deriv,
      show deriv (fun t => t * m t) σ = 1 * m σ + σ * deriv m σ from
        ((hasDerivAt_id σ).mul hmd).deriv]
    ring
  have hxm : (fun t => t * m t) = ρ := funext fun t => by
    rcases eq_or_ne t 0 with rfl | ht
    · simp [m, ρ, Real.smoothTransition.zero_of_nonpos]
    · simp [m]
      field_simp
  have hρ1 : ∀ σ, 2 ≤ σ → ρ σ = 1 := fun σ hσ =>
    Real.smoothTransition.one_of_one_le (by linarith)
  have hlog : ∀ σ, 2 ≤ σ → G σ = Real.log σ - Real.log 2 := fun σ hσ => by
    refine (intervalIntegral.integral_congr (g := fun t : ℝ => t⁻¹) fun t ht => ?_).trans ?_
    · rw [uIcc_of_le hσ] at ht
      simp [m, hρ1 t ht.1]
    · rw [integral_inv_of_pos two_pos (two_pos.trans_le hσ),
        Real.log_div (by linarith) two_ne_zero]
  have hfar : ∀ σ, 2 ≤ σ → q σ = σ⁻¹ := fun σ hσ => by
    rw [show q σ = Real.exp (-G σ - Real.log 2) from rfl, hlog σ hσ]
    ring_nf
    rw [Real.exp_neg, Real.exp_log (two_pos.trans_le hσ)]
  have hanti : AntitoneOn q (Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hq.continuous.continuousOn
      (fun x _ => (hqd x).hasDerivWithinAt) fun x hx => ?_
    rw [interior_Ici] at hx
    nlinarith [hm0 x (le_of_lt hx), Real.exp_pos (-G x - Real.log 2), show q x =
      Real.exp (-G x - Real.log 2) from rfl]
  refine ⟨q, hq, fun σ _ => Real.exp_pos _, ⟨q 0, fun σ hσ => hanti self_mem_Ici hσ hσ⟩, ?_,
    fun σ hσ => ⟨hfar σ hσ, ?_⟩, fun σ _ => ?_⟩
  · refine tendsto_atTop_mono' atTop ?_ (tendsto_atTop_add_const_left atTop
      ((∫ τ in (0 : ℝ)..2, q τ) - Real.log 2) Real.tendsto_log_atTop)
    filter_upwards [eventually_ge_atTop 2] with T hT
    rw [← intervalIntegral.integral_add_adjacent_intervals (hq.continuous.intervalIntegrable 0 2)
      (hq.continuous.intervalIntegrable 2 T),
      intervalIntegral.integral_congr (f := q) (g := fun t : ℝ => t⁻¹) (a := (2 : ℝ)) (b := T)
        (fun t ht => hfar t (by rw [uIcc_of_le hT] at ht; exact ht.1)),
      integral_inv_of_pos two_pos (two_pos.trans_le hT),
      Real.log_div (by linarith) two_ne_zero]
    linarith
  · rw [hK, hxm]
    have h0 : deriv ρ σ = 0 := by
      rcases hσ.lt_or_eq with h | rfl
      · refine ((hasDerivAt_const σ (1 : ℝ)).congr_of_eventuallyEq ?_).deriv
        filter_upwards [Ioi_mem_nhds h] with t ht using hρ1 t (le_of_lt ht)
      · refine IsLocalMax.deriv_eq_zero (Eventually.of_forall fun t => ?_)
        rw [hρ1 2 le_rfl]
        exact Real.smoothTransition.le_one _
    rw [h0, mul_zero]
  · rw [hK, hxm]
    exact mul_nonneg (by positivity) (Monotone.deriv_nonneg
      (Real.smoothTransition.monotone.comp fun x y h => sub_le_sub_right h 1))

/-- **The two-form of the perturbation.** -/
theorem exists_torusPerturbation {q : ℝ → ℝ} {s : ℝ} (hq : ∀ σ, 0 ≤ σ → 0 < q σ)
    (f : (Fin 3 → ℝ) → ℝ) :
    ∃ η : (x : Fin 3 → ℝ) → TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x [⋀^Fin 2]→L[ℝ] ℝ,
      ∀ y k, η y ![torusFrame q s (k + 1) y, torusFrame q s (k + 2) y] =
        f y * (Pi.single 0 1 : Fin 3 → ℝ) k := by
  let l₁ : (Fin 3 → ℝ) → (Fin 3 → ℝ) →L[ℝ] ℝ := fun y =>
    (scale q y)⁻¹ • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1 -
      (s * y 2) • ContinuousLinearMap.proj 0)
  let l₂ : (Fin 3 → ℝ) → (Fin 3 → ℝ) →L[ℝ] ℝ := fun y =>
    (scale q y)⁻¹ • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2 +
      (s * y 1) • ContinuousLinearMap.proj 0)
  let w : (y : Fin 3 → ℝ) → (Fin 3 → ℝ) [⋀^Fin 2]→L[ℝ] ℝ := fun y => f y •
    ((ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin 2) ℝ).compContinuousLinearMap
      ![l₁ y, l₂ y]).alternatization
  refine ⟨w, fun y k => ?_⟩
  have hg := (scale_pos hq y).ne'
  show w y ![frameField q s (k + 1) y, frameField q s (k + 2) y] = _
  fin_cases k <;>
    simp [w, l₁, l₂, frameField, ContinuousMultilinearMap.alternatization_apply_apply,
      show (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} by decide,
      Finset.sum_pair (show (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 by decide), hg]

end SeibergWitten.SolidTorus

end
