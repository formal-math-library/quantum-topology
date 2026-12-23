/-
Solutions with a large perturbation whose field has zeros.
-/
import Canon.Lemmas.SeibergWitten.LargeField.ZerosCurvature

/-!
# Solutions for a field with zeros

Let `(a, φ)` be a solution on a closed three-manifold with the perturbation `r v - b` for large `r`,
where the field `v` may vanish along curves.

## Main results

* `SeibergWitten.FlowAsymptotics.exists_norm_spinorVector_sub_le`: a bound of the field of the
  spinor.
* `SeibergWitten.FlowAsymptotics.exists_abs_integral_dotProduct_starCurvature_le`: the curvature
  against a form is bounded by the integral of `r |ξ - v|` for the field `ξ` of the spinor.
-/

open scoped ContDiff
open Set Manifold MeasureTheory MonopoleFloer SeibergWitten.LargeField

noncomputable section

namespace SeibergWitten.FlowAsymptotics

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {v b : Y → Fin 3 → ℝ} [CompactSpace Y] [T2Space Y]
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b)

omit [T2Space Y] in
include hdir hn hv hb in
/-- The field of the spinor of a solution is bounded. -/
theorem exists_norm_spinorVector_sub_le : ∃ K, 0 ≤ K ∧ ∀ r, 1 ≤ r → ∀ x,
    IsPath he u v b r (fun _ => x) → ∀ y, ‖spinorVector (direction he u y) (x.2 y) - v y‖ ≤ K := by
  obtain ⟨κ, hκ, h1⟩ := exists_norm_sq_spinor_le_sqrt hdir hn hv hb
  obtain ⟨V, hV, hvV⟩ := exists_norm_le_of_continuous (ι := Unit) fun _ => hv.continuous
  obtain ⟨V', hV', hvV'⟩ := exists_norm_le_of_continuous (ι := Unit) fun _ =>
    (hv.continuous.dotProduct hv.continuous).sqrt
  refine ⟨κ + V + V', by positivity, fun r hr x hx y => ?_⟩
  obtain ⟨M, -, hM⟩ := exists_norm_le_of_continuous (ι := Unit) fun _ =>
    (isPath_const_iff.1 hx).1.2.continuous
  have h2 := h1 r hr _ M hx (fun _ => hM ()) 0 y
  have h3 : ‖spinorVector (direction he u y) (x.2 y)‖ ≤ ‖x.2 y‖ ^ 2 :=
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => abs_spinorVector_le (hn y) _ k
  have h4 : κ * r ^ (-(1 / 3) : ℝ) ≤ κ :=
    mul_le_of_le_one_right hκ.le (Real.rpow_le_one_of_one_le_of_nonpos hr (by norm_num))
  have h5 := (le_abs_self _).trans (hvV' () y)
  linarith [norm_sub_le (spinorVector (direction he u y) (x.2 y)) (v y), hvV () y]

include hdir in
omit [CompactSpace Y] [T2Space Y] in
theorem continuous_spinorVector {x : MonopoleFloer.Field Y} (hx : IsSmoothField x) :
    Continuous fun y => spinorVector (direction he u y) (x.2 y) :=
  continuous_pi fun k => ((isSmoothFunctionFamily_spinorVector hdir
    (LargeField.isSmoothFunctionFamily_const hx.2) k).contMDiff 0).continuous

omit [T2Space Y] in
include hdir hv hb in
/-- The integral of the curvature of a solution against a form. -/
theorem integral_dotProduct_starCurvature_sub [MeasurableSpace Y] [BorelSpace Y]
    {l : Y → Fin 3 → ℝ} (hl : Continuous l) {r : ℝ} {x : MonopoleFloer.Field Y}
    (hx : IsPath he u v b r fun _ => x) :
    ∫ y, l y ⬝ᵥ (starCurvature he u x.1 y - starCurvature he u 0 y) ∂frameVolume e =
      ∫ y, r * (l y ⬝ᵥ (spinorVector (direction he u y) (x.2 y) - v y)) ∂frameVolume e +
        ∫ y, l y ⬝ᵥ (b y - starCurvature he u 0 y) ∂frameVolume e := by
  obtain ⟨hxs, hF, -⟩ := isPath_const_iff.1 hx
  have h0 : Continuous (starCurvature he u 0) := continuous_pi fun k =>
    ((isSmoothFunctionFamily_starCurvature hdir
      (LargeField.isSmoothFunctionFamily_const contMDiff_const) k).contMDiff 0).continuous
  have i1 : Integrable (fun y => r * (l y ⬝ᵥ (spinorVector (direction he u y) (x.2 y) - v y)))
      (frameVolume e) := integrable_frameVolume he
    ((hl.dotProduct ((continuous_spinorVector hdir hxs).sub hv.continuous)).const_mul r)
  have i2 : Integrable (fun y => l y ⬝ᵥ (b y - starCurvature he u 0 y)) (frameVolume e) :=
    integrable_frameVolume he (hl.dotProduct (hb.continuous.sub h0))
  rw [← integral_add i1 i2]
  refine integral_congr_ae (.of_forall fun y => ?_)
  have h1 : starCurvature he u x.1 y =
      r • (spinorVector (direction he u y) (x.2 y) - v y) + b y := funext (hF y)
  simp only [h1, add_sub_assoc, dotProduct_add, dotProduct_smul, smul_eq_mul]

omit [T2Space Y] in
include hdir hv hb in
/-- The integral of the curvature of a solution against a form is bounded by that of `r |ξ - v|`. -/
theorem exists_abs_integral_dotProduct_starCurvature_le [MeasurableSpace Y] [BorelSpace Y]
    {l : Y → Fin 3 → ℝ} (hl : Continuous l) : ∃ C, 0 ≤ C ∧ ∀ r, 0 ≤ r → ∀ x,
      IsPath he u v b r (fun _ => x) →
        |∫ y, l y ⬝ᵥ (starCurvature he u x.1 y - starCurvature he u 0 y) ∂frameVolume e| ≤
          C * (∫ y, r * ‖spinorVector (direction he u y) (x.2 y) - v y‖ ∂frameVolume e + 1) := by
  obtain ⟨L, hL, hlL⟩ := exists_norm_le_of_continuous (ι := Unit) fun _ => hl
  set B := ∫ y, l y ⬝ᵥ (b y - starCurvature he u 0 y) ∂frameVolume e
  refine ⟨3 * L + |B|, by positivity, fun r hr x hx => ?_⟩
  rw [integral_dotProduct_starCurvature_sub hdir hv hb hl hx]
  have hX : Continuous fun y => r * ‖spinorVector (direction he u y) (x.2 y) - v y‖ :=
    ((continuous_spinorVector hdir (isPath_const_iff.1 hx).1).sub hv.continuous).norm.const_mul r
  have h1 : |∫ y, r * (l y ⬝ᵥ (spinorVector (direction he u y) (x.2 y) - v y)) ∂frameVolume e| ≤
      3 * L * ∫ y, r * ‖spinorVector (direction he u y) (x.2 y) - v y‖ ∂frameVolume e := by
    rw [← integral_const_mul, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le ((integrable_frameVolume he hX).const_mul _)
      (.of_forall fun y => ?_)
    rw [norm_mul, Real.norm_of_nonneg hr, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ((abs_dotProduct_le _ _).trans ?_) hr
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hlL () y) (by norm_num))
      (norm_nonneg _)
  have h2 : 0 ≤ ∫ y, r * ‖spinorVector (direction he u y) (x.2 y) - v y‖ ∂frameVolume e :=
    integral_nonneg fun y => by positivity
  have h3 := mul_nonneg (abs_nonneg B) h2
  refine (abs_add_le _ _).trans ?_
  linarith

end SeibergWitten.FlowAsymptotics
