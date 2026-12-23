/-
Integrals over the normal discs of a holomorphic curve.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.GradientAt
import Canon.Lemmas.SeibergWitten.VortexSurface.DiscDivergence
import Mathlib.Geometry.Manifold.SmoothApprox
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Densities that are constant on normal discs

The divergence theorem for the radial vector field holds for densities that are constant on the
normal discs of a holomorphic curve, and continuous along the curve.

## Main results

* `SeibergWitten.VortexSurface.isDiscMeasure_withDensity`: these densities.
-/

open AngularForm Filter Manifold MeasureTheory Module MonopoleFloer Set
open FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace Topology

noncomputable section

namespace SeibergWitten.VortexSurface

/-- A function that is continuous on an open set and vanishes outside of a compact subset. -/
theorem continuous_of_continuousOn_of_compl {X Z : Type*} [TopologicalSpace X] [T2Space X]
    [TopologicalSpace Z] [Zero Z] {F : X → Z} {U S : Set X} (hU : IsOpen U) (hS : IsCompact S)
    (hSU : S ⊆ U) (hF : ContinuousOn F U) (h0 : ∀ x ∉ S, F x = 0) : Continuous F := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : x ∈ S
  · exact hF.continuousAt (hU.mem_nhds (hSU hx))
  · refine (continuousAt_const (y := (0 : Z))).congr ?_
    filter_upwards [hS.isClosed.isOpen_compl.mem_nhds hx] with y hy
    exact (h0 y hy).symm

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {d : ℝ}
  {σ : ℝ → Y → ℍ[ℝ]} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
  (hσ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => σ p.1 p.2)
  (hσm : ∀ t y, imQ (v t y) * σ t y = σ t y * imQ (direction he u y))
  (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) (hd : IsRetraction e σ d foot R) {C : ℝ}
  (hC : ∀ p : ℝ × Y, ‖σ p.1 p.2‖ < d → ∀ h, ‖h‖ ≤ C * ‖discMap he u v σ R p h‖)
  (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)

include hσ hd hC hn hv in
/-- The divergence of the radial field is continuous. -/
theorem continuousOn_discDivergence [T2Space Y] [CompactSpace Y] :
    ContinuousOn (discDivergence he u v σ R) {p : ℝ × Y | ‖σ p.1 p.2‖ < d} := by
  refine fun p hp => ContinuousAt.continuousWithinAt ?_
  have h1 := contMDiffAt_discField hσ hn hv hd hp (hC p hp)
  refine tendsto_finsetSum _ fun k _ => ?_
  have h2 := contMDiffAt_frameDeriv (i := k)
    (contMDiff_totalSpace_of_isLocalFrameOn (isLocalFrameOn_product he) k p) h1
  exact (continuousAt_const.inner h2.continuousAt).add
    (ContinuousAt.mul (continuous_frameDivergence (isLocalFrameOn_product he) k).continuousAt
      (continuousAt_const.inner h1.continuousAt))

variable (hC0 : 0 ≤ C) [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
include hσ hσm hn1 hv1 hd hC hn hv hC0

/-- The divergence theorem for the radial field, with continuous functions of the centre. -/
theorem integral_disc_eq_zero_of_continuous {f : ℝ × Y → ℝ} (hf : Continuous f)
    (hfc : HasCompactSupport f) (hfr : tsupport f ⊆ regularSet e σ) {h : ℝ → ℝ}
    (hh : ∀ s, 0 ≤ s → ContDiffAt ℝ 1 h s) {b : ℝ} (hb : b < d ^ 2) (hhb : ∀ s, b ≤ s → h s = 0) :
    Integrable (fun p : ℝ × Y => (2 * ‖σ p.1 p.2‖ ^ 2 * deriv h (‖σ p.1 p.2‖ ^ 2) +
      discDivergence he u v σ R p * h (‖σ p.1 p.2‖ ^ 2)) * f (foot p))
        (volume.prod (frameVolume e)) ∧
    ∫ p : ℝ × Y, (2 * ‖σ p.1 p.2‖ ^ 2 * deriv h (‖σ p.1 p.2‖ ^ 2) +
      discDivergence he u v σ R p * h (‖σ p.1 p.2‖ ^ 2)) * f (foot p)
        ∂(volume.prod (frameVolume e)) = 0 := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) Y
  have := isLocallyFiniteMeasure_frameVolume he
  have hU : IsOpen {p : ℝ × Y | ‖σ p.1 p.2‖ < d} := isOpen_lt hσ.continuous.norm continuous_const
  have hr : √(max b 0) < d := (Real.sqrt_lt' hd.pos).2 (max_lt hb (pow_pos hd.pos 2))
  let S : Set (ℝ × Y) := {p : ℝ × Y | ‖σ p.1 p.2‖ ≤ √(max b 0) ∧ foot p ∈ tsupport f}
  have hS : IsCompact S := isCompact_disc hσ hσm hn hn1 hv hv1 hd hC0 hC hfc hfr hr
  have hSU : S ⊆ {p : ℝ × Y | ‖σ p.1 p.2‖ < d} := fun p hp => lt_of_le_of_lt hp.1 hr
  let G : ℝ × Y → ℝ := fun p => 2 * ‖σ p.1 p.2‖ ^ 2 * deriv h (‖σ p.1 p.2‖ ^ 2) +
    discDivergence he u v σ R p * h (‖σ p.1 p.2‖ ^ 2)
  have hG : ContinuousOn G {p : ℝ × Y | ‖σ p.1 p.2‖ < d} := by
    have h1 : Continuous fun p : ℝ × Y => ‖σ p.1 p.2‖ ^ 2 := hσ.continuous.norm.pow 2
    have h2 : Continuous fun p : ℝ × Y => h (‖σ p.1 p.2‖ ^ 2) :=
      continuous_iff_continuousAt.2 fun p => ContinuousAt.comp (g := h)
        (hh _ (sq_nonneg ‖σ p.1 p.2‖)).continuousAt h1.continuousAt
    have h3 : Continuous fun p : ℝ × Y => deriv h (‖σ p.1 p.2‖ ^ 2) := by
      refine continuous_iff_continuousAt.2 fun p => ?_
      have h4 := ((hh _ (sq_nonneg ‖σ p.1 p.2‖)).continuousAt_fderiv one_ne_zero).clm_apply
        (continuousAt_const (y := (1 : ℝ)))
      exact ContinuousAt.comp (g := deriv h) h4 h1.continuousAt
    exact ((continuous_const.mul h1).mul h3).continuousOn.add
      ((continuousOn_discDivergence hσ hd hC hn hv).mul h2.continuousOn)
  have hG0 (p : ℝ × Y) (hp : ¬‖σ p.1 p.2‖ ≤ √(max b 0)) : G p = 0 := by
    have h1 : b < ‖σ p.1 p.2‖ ^ 2 := (le_max_left b 0).trans_lt
      ((Real.sqrt_lt' ((Real.sqrt_nonneg _).trans_lt (not_le.1 hp))).1 (not_le.1 hp))
    have h2 : h =ᶠ[𝓝 (‖σ p.1 p.2‖ ^ 2)] fun _ => 0 := by
      filter_upwards [lt_mem_nhds h1] with s hs
      exact hhb s (le_of_lt hs)
    simp only [G]
    rw [h2.deriv_eq, h2.self_of_nhds]
    simp
  have hFS {f' : ℝ × Y → ℝ} (hf' : Function.support f' ⊆ Function.support f) (p : ℝ × Y)
      (hp : p ∉ S) : G p * f' (foot p) = 0 := by
    rcases not_and_or.1 hp with hp | hp
    · rw [hG0 p hp, zero_mul]
    · rw [Function.notMem_support.1 fun h1 => hp (subset_tsupport f (hf' h1)), mul_zero]
  have hFi {f' : ℝ × Y → ℝ} (hf' : Function.support f' ⊆ Function.support f)
      (hfc' : Continuous f') :
      Integrable (fun p => G p * f' (foot p)) (volume.prod (frameVolume e)) := by
    refine Continuous.integrable_of_hasCompactSupport (continuous_of_continuousOn_of_compl hU hS hSU
      (hG.mul (hfc'.comp_continuousOn hd.contMDiffOn.continuousOn)) (hFS hf'))
        (HasCompactSupport.intro hS (hFS hf'))
  refine ⟨hFi subset_rfl hf, ?_⟩
  have hGi : Integrable (S.indicator fun p => |G p|) (volume.prod (frameVolume e)) :=
    ((hG.mono hSU).abs.integrableOn_compact hS).integrable_indicator hS.measurableSet
  set A := ∫ p, S.indicator (fun p => |G p|) p ∂(volume.prod (frameVolume e)) with hA
  have hA0 : 0 ≤ A := integral_nonneg fun p => indicator_nonneg (fun p _ => abs_nonneg _) p
  refine abs_eq_zero.1 (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (abs_nonneg _))
  obtain ⟨g, hg, hgs⟩ := hf.exists_contMDiff_approx (𝓘(ℝ, ℝ).prod (𝓡 3)) ⊤
    (continuous_const (y := ε / (A + 1))) fun _ => by positivity
  have h1 := integral_disc_eq_zero hσ hσm hn1 hv1 hd hC hn hv hC0 g.contMDiff
    (hfc.mono hgs) ((closure_mono hgs).trans hfr) hh hb hhb
  have h2 := integral_sub (hFi subset_rfl hf) (hFi hgs g.contMDiff.continuous)
  rw [show ∫ p, G p * g (foot p) ∂(volume.prod (frameVolume e)) = 0 from h1, sub_zero] at h2
  refine (congrArg abs h2.symm).trans_le ?_
  have h3 : ∀ᵐ p ∂(volume.prod (frameVolume e)), ‖G p * f (foot p) - G p * g (foot p)‖ ≤
      ε / (A + 1) * S.indicator (fun p => |G p|) p := by
    refine ae_of_all _ fun p => ?_
    by_cases hp : p ∈ S
    · rw [indicator_of_mem hp, ← mul_sub, Real.norm_eq_abs, abs_mul, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      rw [← Real.dist_eq, dist_comm]
      exact (hg (foot p)).le
    · rw [hFS subset_rfl p hp, hFS hgs p hp, indicator_of_notMem hp]
      simp
  refine (norm_integral_le_of_norm_le (hGi.const_mul (ε / (A + 1))) h3).trans ?_
  rw [integral_const_mul, ← hA, zero_add, div_mul_eq_mul_div]
  exact (div_le_iff₀ (by positivity)).2 (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right zero_le_one) hε.le)

omit hC0 hC in
open Classical in
/-- **Densities that are constant on normal discs** have the divergence theorem. -/
theorem isDiscMeasure_withDensity (hC0 : 0 ≤ C)
    (hC : ∀ p : ℝ × Y, ‖σ p.1 p.2‖ < d → ∀ h, ‖h‖ ≤ C * ‖discMap he u v σ R p h‖)
    {f W : ℝ × Y → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f)
    (hfr : tsupport f ⊆ regularSet e σ) {b : ℝ} (hb : b < d ^ 2) (hW : Measurable W)
    (hW0 : ∀ p, 0 ≤ W p) (hWf : ∀ p : ℝ × Y, ‖σ p.1 p.2‖ ^ 2 ≤ b → W p = f (foot p)) :
    IsDiscMeasure (fun p : ℝ × Y => ‖σ p.1 p.2‖)
      ((foot ⁻¹' regularSet e σ).piecewise (discDivergence he u v σ R) fun _ => 2) b
        ((volume.prod (frameVolume e)).withDensity fun p => ENNReal.ofReal (W p)) := by
  intro h hh hhb
  obtain ⟨h1, h2⟩ := integral_disc_eq_zero_of_continuous hσ hσm hn1 hv1 hd hC hn hv hC0 hf hfc hfr
    hh hb hhb
  have h3 (p : ℝ × Y) : (ENNReal.ofReal (W p)).toReal • (2 * ‖σ p.1 p.2‖ ^ 2 *
      deriv h (‖σ p.1 p.2‖ ^ 2) + (foot ⁻¹' regularSet e σ).piecewise (discDivergence he u v σ R)
        (fun _ => 2) p * h (‖σ p.1 p.2‖ ^ 2)) = (2 * ‖σ p.1 p.2‖ ^ 2 * deriv h (‖σ p.1 p.2‖ ^ 2) +
          discDivergence he u v σ R p * h (‖σ p.1 p.2‖ ^ 2)) * f (foot p) := by
    rw [ENNReal.toReal_ofReal (hW0 p), smul_eq_mul]
    by_cases hp : ‖σ p.1 p.2‖ ^ 2 ≤ b
    · rw [hWf p hp]
      by_cases hfp : foot p ∈ regularSet e σ
      · rw [piecewise_eq_of_mem _ _ _ (show p ∈ foot ⁻¹' regularSet e σ from hfp), mul_comm]
      · rw [image_eq_zero_of_notMem_tsupport fun h4 => hfp (hfr h4), zero_mul, mul_zero]
    · have h4 : h =ᶠ[𝓝 (‖σ p.1 p.2‖ ^ 2)] fun _ => 0 := by
        filter_upwards [lt_mem_nhds (not_le.1 hp)] with s hs
        exact hhb s (le_of_lt hs)
      rw [h4.deriv_eq, h4.self_of_nhds]
      simp
  have h5 : Measurable fun p => ENNReal.ofReal (W p) := hW.ennreal_ofReal
  have h6 : ∀ᵐ p ∂(volume.prod (frameVolume e)), ENNReal.ofReal (W p) < ⊤ :=
    ae_of_all _ fun p => ENNReal.ofReal_lt_top
  refine ⟨(integrable_withDensity_iff_integrable_smul' h5 h6).2 ?_, ?_⟩
  · exact h1.congr (ae_of_all _ fun p => (h3 p).symm)
  · rw [integral_withDensity_eq_integral_toReal_smul h5 h6]
    exact (integral_congr_ae (ae_of_all _ h3)).trans h2

end SeibergWitten.VortexSurface
