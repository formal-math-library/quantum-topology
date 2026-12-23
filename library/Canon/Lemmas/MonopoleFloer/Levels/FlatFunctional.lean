/-
The Chern-Simons functional at connections of bounded curvature.
-/
import Canon.Lemmas.MonopoleFloer.Levels.StationaryValue
import Canon.Lemmas.SeibergWitten.FlowAsymptotics.Helicity
import Canon.Lemmas.SeibergWitten.LargeField.CurvatureBounds
import Canon.Lemmas.SeibergWitten.LargeField.Divergence

/-!
# The functional of connections of bounded curvature

Let the class of the spin-c structure be torsion.  Then the Chern-Simons functional of a connection
is bounded by its curvature.  A solution of the monopole equations with a small spinor, for a large
perturbation with a primitive, is the sum of such a connection and a multiple of the primitive.

## Main results

* `SeibergWitten.chernSimonsDirac_add_smul`: the functional along a line of connections.
* `SeibergWitten.exists_abs_chernSimonsDirac_le`: it is bounded by the curvature.
* `SeibergWitten.exists_chernSimonsDirac_le`: solutions with small spinors.
-/

open scoped ContDiff Manifold Matrix Quaternion
open Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set

noncomputable section

namespace SeibergWitten

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) {a l : Y → Fin 3 → ℝ}

include hu in
/-- **The functional along a line of connections.** -/
theorem chernSimonsDirac_add_smul (ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a)
    (hl : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ l) (r : ℝ) :
    chernSimonsDirac he u (a + r • l, 0) = chernSimonsDirac he u (a, 0) +
      r / 4 * ∫ y, l y ⬝ᵥ starCurvature he u a y ∂frameVolume e +
        r ^ 2 / 8 * ∫ y, ∑ k, l y k * frameCurl he (fun k y => l y k) k y ∂frameVolume e := by
  have hF {a : Y → Fin 3 → ℝ} (ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a) :
      Continuous (starCurvature he u a) := continuous_pi fun k =>
    ((LargeField.isSmoothFunctionFamily_starCurvature hu
      (LargeField.isSmoothFunctionFamily_const ha) k).contMDiff 0).continuous
  have hc : Continuous fun y k => frameCurl he (fun k y => l y k) k y :=
    (FrameHodge.contMDiff_frameCurl_pi he hl).continuous
  have hal := ha.add ((r • ContinuousLinearMap.id ℝ (Fin 3 → ℝ)).contMDiff.comp hl)
  have hi {f : Y → ℝ} (hf : Continuous f) := integrable_frameVolume he hf
  have h0 := hF (a := 0) contMDiff_const
  rw [chernSimonsDirac_eq _ _ ⟨hal, contMDiff_const⟩, chernSimonsDirac_eq _ _ ⟨ha, contMDiff_const⟩]
  set F := starCurvature he u a
  set G : Y → Fin 3 → ℝ := fun y k => frameCurl he (fun k y => l y k) k y
  have h1 : ∫ y, a y ⬝ᵥ G y ∂frameVolume e =
      ∫ y, l y ⬝ᵥ (F y - starCurvature he u 0 y) ∂frameVolume e := by
    refine Eq.trans ?_ (integral_dotProduct_starCurvature_sub (u := u) (c := G) hl
      (fun _ _ => rfl) ha (b := 0) contMDiff_const).symm
    rw [sub_zero]
  have h2 (y : Y) : functionalDensity he u (a + r • l, 0) y = functionalDensity he u (a, 0) y +
      r / 8 * (a y ⬝ᵥ G y + l y ⬝ᵥ (F y + starCurvature he u 0 y)) + r ^ 2 / 8 * (l y ⬝ᵥ G y) := by
    simp only [functionalDensity, starCurvature_add_smul ha hl, dotProduct, Pi.zero_apply,
      inner_zero_left, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three, F, G]
    ring
  have i0 := integrable_functionalDensity he u hu (x := (a, 0)) ⟨ha, contMDiff_const⟩
  have i1 : Integrable (fun y => a y ⬝ᵥ G y) (frameVolume e) := hi (ha.continuous.dotProduct hc)
  have i2 : Integrable (fun y => l y ⬝ᵥ (F y + starCurvature he u 0 y)) (frameVolume e) :=
    hi (hl.continuous.dotProduct ((hF ha).add h0))
  have i3 : Integrable (fun y => l y ⬝ᵥ (F y - starCurvature he u 0 y)) (frameVolume e) :=
    hi (hl.continuous.dotProduct ((hF ha).sub h0))
  have i4 : Integrable (fun y => l y ⬝ᵥ G y) (frameVolume e) := hi (hl.continuous.dotProduct hc)
  have h3 : ∫ y, l y ⬝ᵥ (F y - starCurvature he u 0 y) ∂frameVolume e +
      ∫ y, l y ⬝ᵥ (F y + starCurvature he u 0 y) ∂frameVolume e =
        2 * ∫ y, l y ⬝ᵥ F y ∂frameVolume e := by
    rw [← integral_add i3 i2, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [dotProduct_sub, dotProduct_add]
    ring
  have i5 : Integrable (fun y => a y ⬝ᵥ G y + l y ⬝ᵥ (F y + starCurvature he u 0 y))
    (frameVolume e) := i1.add i2
  have i6 : Integrable (fun y => functionalDensity he u (a, 0) y + r / 8 *
    (a y ⬝ᵥ G y + l y ⬝ᵥ (F y + starCurvature he u 0 y))) (frameVolume e) := i0.add (i5.const_mul _)
  simp only [h2]
  rw [integral_add i6 (i4.const_mul _), integral_add i0 (i5.const_mul _), integral_const_mul,
    integral_const_mul, integral_add i1 i2, h1, h3]
  change _ = _ + _ + r ^ 2 / 8 * ∫ y, l y ⬝ᵥ G y ∂frameVolume e
  ring

include hu in
/-- **The functional is bounded by the curvature**, for a torsion class. -/
theorem exists_abs_chernSimonsDirac_le (hf : HasFlatConnection he u) (K : ℝ) :
    ∃ C, ∀ a : Y → Fin 3 → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a →
      (∀ y k, |starCurvature he u a y k| ≤ K) → |chernSimonsDirac he u (a, 0)| ≤ C := by
  obtain ⟨a₀, ha₀, h0⟩ := hf
  obtain ⟨C, hC⟩ := FlowAsymptotics.exists_abs_integral_mul_frameCurl_le he
  have := isFiniteMeasure_frameVolume he
  set V := (frameVolume e).real univ
  refine ⟨|chernSimonsDirac he u (a₀, 0)| + C * K ^ (2 / 3 : ℝ) * (V * (3 * K)) ^ (4 / 3 : ℝ),
    fun a ha hK => ?_⟩
  have hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (a - a₀) := ha.sub ha₀
  have h1 := chernSimonsDirac_add_smul hu ha₀ hb 1
  have h2 (k : Fin 3) (y : Y) : frameCurl he (fun k y => (a - a₀) y k) k y =
      starCurvature he u a y k := by
    rw [frameCurl_sub ha ha₀, h0]
    exact sub_zero _
  have h3 := hC (fun k y => (a - a₀) y k) (contMDiff_pi_space.1 hb) K (V * (3 * K))
    (fun k y => (h2 k y).symm ▸ hK y k) ?_
  · rw [one_smul, add_sub_cancel, h0] at h1
    simp only [Pi.zero_apply, dotProduct_zero, integral_zero, mul_zero, add_zero, one_pow] at h1
    rw [h1]
    refine (abs_add_le _ _).trans (add_le_add_right ?_ _)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by norm_num)).trans h3
  · simp only [h2]
    refine (integral_mono_of_nonneg (ae_of_all _ fun y => Finset.sum_nonneg fun k _ =>
      abs_nonneg _) (integrable_const (3 * K)) (ae_of_all _ fun y =>
        (Finset.sum_le_sum fun k _ => hK y k).trans (by simp))).trans_eq ?_
    rw [integral_const, smul_eq_mul]

include hu in
/-- **The functional at solutions with small spinors**, for a large perturbation with a
primitive. -/
theorem exists_chernSimonsDirac_le (hu1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    {v : Y → Fin 3 → ℝ} (hl : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ l)
    (hdl : ∀ k y, frameCurl he (fun k y => l y k) k y = v y k) {L : ℝ} (hL : ∀ y k, |l y k| ≤ L)
    {r : ℝ} (hr : 0 < r) {x : MonopoleFloer.Field Y}
    (hx : LargeField.IsPath he u v 0 r fun _ => (x.1, (√r)⁻¹ • x.2)) (hx1 : ∀ y, ‖x.2 y‖ ≤ 1) :
    ∃ a : Y → Fin 3 → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a ∧
      (∀ y k, |starCurvature he u a y k| ≤ 1) ∧
      chernSimonsDirac he u (x.1, 0) ≤ chernSimonsDirac he u (a, 0) +
        r / 4 * (3 * L * (frameVolume e).real univ) +
          r ^ 2 / 8 * ∫ y, l y ⬝ᵥ v y ∂frameVolume e := by
  have := isFiniteMeasure_frameVolume he
  obtain ⟨hxs, hxF, -⟩ := LargeField.isPath_const_iff.1 hx
  set a : Y → Fin 3 → ℝ := x.1 + r • l
  have ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a :=
    hxs.1.add ((r • ContinuousLinearMap.id ℝ (Fin 3 → ℝ)).contMDiff.comp hl)
  have hF1 (y : Y) (k : Fin 3) : |starCurvature he u a y k| ≤ 1 := by
    have h1 : starCurvature he u a y k = starCurvature he u x.1 y k +
      r * frameCurl he (fun k y => l y k) k y := starCurvature_add_smul hxs.1 hl r y k
    have h2 : starCurvature he u x.1 y k = r * (LargeField.spinorVector (direction he u y)
      ((√r)⁻¹ • x.2 y) k - v y k) + 0 := hxF y k
    rw [h1, hdl, h2, LargeField.spinorVector_smul, inv_pow, Real.sq_sqrt hr.le, add_zero, mul_sub,
      mul_inv_cancel_left₀ hr.ne', sub_add_cancel]
    exact (LargeField.abs_spinorVector_le (hu1 y) (x.2 y) k).trans
      (pow_le_one₀ (norm_nonneg _) (hx1 y))
  refine ⟨a, ha, hF1, ?_⟩
  have h1 := chernSimonsDirac_add_smul hu ha hl (-r)
  have h2 : a + -r • l = x.1 := by simp [a]
  have h3 : -∫ y, l y ⬝ᵥ starCurvature he u a y ∂frameVolume e ≤
      3 * L * (frameVolume e).real univ := by
    refine (neg_le_abs _).trans (norm_integral_le_of_norm_le_const (μ := frameVolume e)
      (f := fun y => l y ⬝ᵥ starCurvature he u a y) (ae_of_all _ fun y => ?_))
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ L fun k _ => ?_).trans_eq
      (by simp))
    rw [norm_mul]
    exact (mul_le_mul (hL y k) (hF1 y k) (abs_nonneg _) ((abs_nonneg _).trans (hL y k))).trans_eq
      (mul_one L)
  simp only [h2, hdl] at h1
  rw [h1, neg_sq, neg_div, neg_mul, ← mul_neg]
  exact add_le_add_left (add_le_add_right (mul_le_mul_of_nonneg_left h3 (by positivity)) _) _

end SeibergWitten
