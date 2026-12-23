/-
The mean over windows of time of the connection of a vortex along a holomorphic curve.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.FieldBounds
import Canon.Lemmas.SeibergWitten.VortexSurface.WindowMean

/-!
# The connection of a vortex in the mean

The connection of a vortex along a holomorphic curve is of the order of the inverse of the distance
from the curve. This is not bounded, but its mean over windows of time is.

## Main results

* `SeibergWitten.VortexSurface.norm_vortexForm_le`: the size of the connection.
* `SeibergWitten.VortexSurface.IsNormalSection.exists_setIntegral_div_le`: the mean of the inverse
  of the distance.
-/

open Manifold MeasureTheory Set SeibergWitten.LargeField SeibergWitten.VortexLine
open scoped ContDiff Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {Ω : Set (ℝ × Y)}
  {σ P B : ℝ → Y → ℍ[ℝ]}
  (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
  (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) (hσ : IsNormalSection he u v Ω σ P B)

include hn hn1 hv hv1 hσ

/-- **The size of the connection** of a vortex. -/
theorem IsNormalSection.norm_vortexForm_le {κ ρ C K δ : ℝ} {g : ℂ → ℝ} (hg : IsProfile κ g)
    (hρ : 0 < ρ) (hC : HasRadialBounds g C δ) (hK : HasFieldBounds he u v σ P B K) (t : ℝ) (y : Y) :
    ‖vortexForm he u v g ρ P σ t y‖ ≤ 11 * C * K * (1 + ρ / (1 + ρ * ‖σ t y‖)) := by
  set w := vortexForm he u v g ρ P σ t y
  have hr : 0 ≤ ρ * ‖σ t y‖ := by positivity
  have hC0 := hC.nonneg
  have hK0 : 0 ≤ K := zero_le_one.trans hK.one_le
  have h1 := abs_inner_vortexForm_add_le hg hρ hn hn1 hv hv1 hσ.contMDiff hσ.imQ_mul hC hK t y w
  have h2 : |⟪pathDeriv e σ t y w, σ t y * imQ (direction he u y)⟫| ≤ K * ‖w‖ * ‖σ t y‖ := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [norm_mul, norm_imQ (hn1 y), mul_one]
    exact mul_le_mul_of_nonneg_right (hK.norm_deriv_le t y w) (norm_nonneg _)
  have h3 : ρ * ‖σ t y‖ * |slope g (ρ * ‖σ t y‖)| ≤ C / (1 + ρ * ‖σ t y‖) := by
    rw [le_div_iff₀ (by positivity)]
    refine le_trans ?_ (hC.mul_slope_le _ hr)
    nlinarith [abs_nonneg (slope g (ρ * ‖σ t y‖))]
  have h4 : |2 * ρ ^ 2 * slope g (ρ * ‖σ t y‖) *
      ⟪pathDeriv e σ t y w, σ t y * imQ (direction he u y)⟫| ≤
        2 * C * K * (ρ / (1 + ρ * ‖σ t y‖)) * ‖w‖ := by
    rw [abs_mul, abs_mul, abs_of_nonneg (a := 2 * ρ ^ 2) (by positivity)]
    calc _ ≤ 2 * ρ ^ 2 * |slope g (ρ * ‖σ t y‖)| * (K * ‖w‖ * ‖σ t y‖) := by gcongr
      _ = 2 * K * ρ * ‖w‖ * (ρ * ‖σ t y‖ * |slope g (ρ * ‖σ t y‖)|) := by ring
      _ ≤ 2 * K * ρ * ‖w‖ * (C / (1 + ρ * ‖σ t y‖)) := by gcongr
      _ = _ := by ring
  have h5 := abs_sub_abs_le_abs_add ⟪w, w⟫
    (2 * ρ ^ 2 * slope g (ρ * ‖σ t y‖) * ⟪pathDeriv e σ t y w, σ t y * imQ (direction he u y)⟫)
  rw [real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _)] at h5
  rw [real_inner_self_eq_norm_sq] at h1
  have h6 : 0 ≤ ρ / (1 + ρ * ‖σ t y‖) := by positivity
  rcases (norm_nonneg w).eq_or_lt with h7 | h7
  · rw [← h7]
    positivity
  · refine le_of_mul_le_mul_right ?_ h7
    have h8 : 0 ≤ C * K * (ρ / (1 + ρ * ‖σ t y‖)) * ‖w‖ := by positivity
    linarith

/-- **The inverse of the distance** from the curve is bounded in the mean over windows of time. -/
theorem IsNormalSection.exists_setIntegral_div_le [T2Space Y] [CompactSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] (hvl : ∀ l : List (Fin 4), ∃ C, ∀ t y, ‖pathDerivs e v l t y‖ ≤ C) {d : ℝ}
    {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]} (hd : IsRetraction e σ d foot R)
    (hr : ∀ p : ℝ × Y, σ p.1 p.2 = 0 → p ∈ regularSet e σ) {χ : ℝ → Y → ℝ}
    (hχ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => χ p.1 p.2)
    (hχl : ∃ K, ∀ t y h, |pathDeriv e χ t y h| ≤ K * ‖h‖)
    (hχΩ : ∀ p : ℝ × Y, 0 < χ p.1 p.2 → p ∈ Ω) : ∃ C : ℝ, ∀ ρ s : ℝ, 0 < ρ →
      ∫ p in {p : ℝ × Y | p.1 ∈ Icc s (s + 1) ∧ 1 ≤ χ p.1 p.2}, ρ / (1 + ρ * ‖σ p.1 p.2‖)
        ∂(volume.prod (frameVolume e)) ≤ C := by
  have := isLocallyFiniteMeasure_frameVolume he
  obtain ⟨C, hC0, hC⟩ := hσ.exists_measureReal_le hn hn1 hv hvl hv1 hd hr hχ hχl hχΩ
  set V : ℝ := (frameVolume e).real univ
  refine ⟨(V + C) * (Real.pi / 2), fun ρ s hρ => ?_⟩
  set A : Set (ℝ × Y) := {p : ℝ × Y | p.1 ∈ Icc s (s + 1) ∧ 1 ≤ χ p.1 p.2}
  have hI : IsCompact (Icc s (s + 1) ×ˢ (univ : Set Y)) := isCompact_Icc.prod isCompact_univ
  have hA : IsCompact A := hI.of_isClosed_subset ((isClosed_Icc.preimage continuous_fst).inter
    (isClosed_le continuous_const hχ.continuous)) fun p hp => ⟨hp.1, mem_univ _⟩
  have hσc := hσ.contMDiff.continuous
  have hf : Continuous fun p : ℝ × Y => ρ / (1 + ρ * ‖σ p.1 p.2‖) :=
    continuous_const.div (by fun_prop) fun p => by positivity
  have hfA := hf.continuousOn.integrableOn_compact (μ := volume.prod (frameVolume e)) hA
  rw [hfA.integral_eq_integral_meas_lt (.of_forall fun p => by positivity)]
  have h1 (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) : ((volume.prod (frameVolume e)).restrict A).real
      {p | t < ρ / (1 + ρ * ‖σ p.1 p.2‖)} ≤ (V + C) * (1 + t ^ 2)⁻¹ := by
    have ht0 : 0 < t := ht
    rw [measureReal_restrict_apply (isOpen_lt continuous_const hf).measurableSet,
      ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_add, mul_one]
    refine add_le_add ?_ ?_
    · have h2 : A ⊆ Icc s (s + 1) ×ˢ univ := fun p hp => ⟨hp.1, mem_univ _⟩
      refine (measureReal_mono (inter_subset_right.trans h2) hI.measure_lt_top.ne).trans_eq ?_
      rw [measureReal_prod_prod, Real.volume_real_Icc_of_le (by linarith), add_sub_cancel_left,
        one_mul]
    · rw [← le_div_iff₀ (by positivity), div_eq_mul_inv, ← inv_pow]
      refine hC s t⁻¹ _ (inv_pos.2 ht0) fun p hp => ⟨hp.2.1, hp.2.2, ?_⟩
      have h2 : t < ρ / (1 + ρ * ‖σ p.1 p.2‖) := hp.1
      rw [lt_div_iff₀ (by positivity)] at h2
      rw [← one_div, le_div_iff₀ ht0]
      refine le_of_mul_le_mul_left ?_ hρ
      linarith
  refine (integral_mono_of_nonneg (.of_forall fun t => measureReal_nonneg)
    (integrable_inv_one_add_sq.integrableOn.const_mul (V + C))
    (ae_restrict_of_forall_mem measurableSet_Ioi h1)).trans_eq ?_
  rw [integral_const_mul, integral_Ioi_inv_one_add_sq, Real.arctan_zero, sub_zero]

end SeibergWitten.VortexSurface
