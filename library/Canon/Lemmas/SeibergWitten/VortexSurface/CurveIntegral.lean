/-
The integral over a holomorphic curve as a limit of means over normal discs.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.NormalDiscs
import Canon.Lemmas.SeibergWitten.VortexSurface.SmallDiscs
import Canon.Lemmas.SeibergWitten.VortexSurface.Solvable

/-!
# The integral over a curve

Let `σ` be a coordinate on the normal discs of a holomorphic curve. For a function `f` on the curve
the integrals of `f` over normal discs of radius `r`, divided by their area, converge to an integral
over the curve. The difference is at most `C r` times the limit, where `C` does not depend on `f`.

## Main results

* `SeibergWitten.VortexSurface.exists_tendsto_curveIntegral`: the limit.
* `SeibergWitten.VortexSurface.exists_abs_integral_sub_curveIntegral_le`: the difference.
-/

open AngularForm Filter Manifold MeasureTheory Module MonopoleFloer Set
open FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace Topology

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {d : ℝ} {Ω : Set (ℝ × Y)}
  {σ P B : ℝ → Y → ℍ[ℝ]} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
  [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
  (hvl : ∀ l : List (Fin 4), ∃ C, ∀ t y, ‖pathDerivs e v l t y‖ ≤ C)
  (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) (hσ : IsNormalSection he u v Ω σ P B)
  (hd : IsRetraction e σ d foot R) (hc : ∃ C, ∀ t y, ‖σ t y‖ < d → ∀ h : ℍ[ℝ],
    ‖h‖ ≤ C * (‖R t y h‖ + ‖alphaPart (v t y) (direction he u y) (pathDeriv e σ t y h)‖))
include hn hn1 hv hvl hv1 hσ hd hc

/-- **The integral over the curve** is the limit of means over normal discs. -/
theorem exists_tendsto_curveIntegral : ∃ C r₀ : ℝ, 0 < r₀ ∧ ∀ f : ℝ → Y → ℝ,
    Continuous (fun p : ℝ × Y => f p.1 p.2) → HasCompactSupport (fun p : ℝ × Y => f p.1 p.2) →
    (∀ t y, 0 ≤ f t y) →
    closure ({p : ℝ × Y | σ p.1 p.2 = 0} ∩ Function.support fun p : ℝ × Y => f p.1 p.2) ⊆ Ω →
      0 ≤ curveIntegral e σ foot f ∧ Tendsto (fun r : ℝ => (Real.pi * r ^ 2)⁻¹ *
        ∫ p in {p : ℝ × Y | ‖σ p.1 p.2‖ < r}, f (foot p).1 (foot p).2
          ∂(volume.prod (frameVolume e))) (𝓝[>] 0) (𝓝 (curveIntegral e σ foot f)) ∧
      ∀ r, 0 < r → r < r₀ →
        |∫ p in {p : ℝ × Y | ‖σ p.1 p.2‖ < r}, f (foot p).1 (foot p).2
            ∂(volume.prod (frameVolume e)) - Real.pi * r ^ 2 * curveIntegral e σ foot f| ≤
          C * r ^ 3 * curveIntegral e σ foot f := by
  classical
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) Y
  have := isLocallyFiniteMeasure_frameVolume he
  obtain ⟨C, hC0, hC⟩ := exists_norm_le_discMap hc
  obtain ⟨D, hD0, hD⟩ := exists_abs_discDivergence_le hσ.contMDiff
    (fun l => (hσ.exists_norm_le l).imp fun C hC t y => (hC t y).1)
    hσ.imQ_mul hn hn1 hv hvl hv1 hd hc
  have hd0 := hd.pos
  have hb : (d / 3) ^ 2 < d ^ 2 := by nlinarith
  have hδ (p : ℝ × Y) (hp : ‖σ p.1 p.2‖ ^ 2 < (d / 3) ^ 2) :
      |(foot ⁻¹' regularSet e σ).piecewise (discDivergence he u v σ R) (fun _ => 2) p - 2| ≤
        D * ‖σ p.1 p.2‖ := by
    by_cases hfp : p ∈ foot ⁻¹' regularSet e σ
    · rw [piecewise_eq_of_mem _ _ _ hfp]
      exact hD p (lt_of_pow_lt_pow_left₀ 2 hd0.le (hp.trans hb)) hfp
    · rw [piecewise_eq_of_notMem _ _ _ hfp, sub_self, abs_zero]
      positivity
  have hm : Measurable fun p : ℝ × Y => ‖σ p.1 p.2‖ := hσ.contMDiff.continuous.norm.measurable
  refine ⟨2 * D * Real.pi, min (d / 3) (D + 1)⁻¹, lt_min (by positivity) (by positivity),
    fun f hf hfc hf0 hfΩ => ?_⟩
  obtain ⟨g, hg, hgc, hg0, hgr, hgf⟩ := exists_tsupport_subset_regularSet hn1 hv1 hσ hf hfc
    (fun p => hf0 p.1 p.2) hfΩ
  let w : ℝ → ℝ := fun r => Real.smoothTransition (2 - 3 * r / d)
  have hw : Continuous w := Real.smoothTransition.continuous.comp (by fun_prop)
  have hw0 (r : ℝ) (hr : 2 * d / 3 ≤ r) : w r = 0 := by
    refine Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 ((le_div_iff₀ hd0).2 ?_))
    linarith
  have hw1 (r : ℝ) (hr : r ≤ d / 3) : w r = 1 := by
    refine Real.smoothTransition.one_of_one_le ?_
    have h1 : 3 * r / d ≤ 1 := (div_le_iff₀ hd0).2 (by linarith)
    linarith
  obtain ⟨h1, h2⟩ := continuous_disc hn hn1 hv hv1 hσ hd hc hg hgc hgr hw (r := 2 * d / 3)
    (by linarith) hw0
  have h10 (p : ℝ × Y) : 0 ≤ w ‖σ p.1 p.2‖ * g (foot p) :=
    mul_nonneg (Real.smoothTransition.nonneg _) (hg0 _)
  have i1 := h1.integrable_of_hasCompactSupport h2 (μ := volume.prod (frameVolume e))
  have d1 := isDiscMeasure_withDensity (W := fun p : ℝ × Y => w ‖σ p.1 p.2‖ * g (foot p))
    hσ.contMDiff
    hσ.imQ_mul hn1 hv1 hd hn hv hC0 hC hg hgc hgr hb h1.measurable h10 fun p hp => by
      rw [hw1 _ (le_of_sq_le_sq hp (by positivity)), one_mul]
  have f1 := isFiniteMeasure_withDensity_ofReal i1.2
  obtain ⟨L, hL0, hL, hL'⟩ := d1.exists_tendsto hD0 (by positivity) hm (fun p => norm_nonneg _) hδ
  have h3 (r : ℝ) (hr : r ≤ d / 3) : ∫ p in {p : ℝ × Y | ‖σ p.1 p.2‖ < r},
      f (foot p).1 (foot p).2 ∂(volume.prod (frameVolume e)) =
        ((volume.prod (frameVolume e)).withDensity fun p : ℝ × Y =>
          ENNReal.ofReal (w ‖σ p.1 p.2‖ * g (foot p))).real {p : ℝ × Y | ‖σ p.1 p.2‖ < r} := by
    have h4 := measurableSet_lt hm (measurable_const (a := r))
    rw [measureReal_withDensity_ofReal h1.measurable h10 h4]
    refine setIntegral_congr_fun h4 fun p (hp : ‖σ p.1 p.2‖ < r) => ?_
    rw [hw1 _ (hp.le.trans hr), one_mul, hgf _ (hd.eq_zero p (by linarith))]
  have h4 : Tendsto (fun r : ℝ => (Real.pi * r ^ 2)⁻¹ *
      ∫ p in {p : ℝ × Y | ‖σ p.1 p.2‖ < r}, f (foot p).1 (foot p).2
        ∂(volume.prod (frameVolume e))) (𝓝[>] 0) (𝓝 (L / Real.pi)) := by
    refine (hL.div_const Real.pi).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (show 0 < d / 3 by positivity)] with r hr
    rw [h3 r hr.2.le]
    field_simp
  have h5 : curveIntegral e σ foot f = L / Real.pi := h4.limUnder_eq
  rw [h5]
  refine ⟨by positivity, h4, fun r hr hr' => ?_⟩
  have h6 : D * r ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left (hr'.le.trans (min_le_right _ _)) hD0).trans ?_
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    linarith
  have h7 := hL' r hr (pow_le_pow_left₀ hr.le (hr'.le.trans (min_le_left _ _)) 2) h6
  rw [h3 r (hr'.le.trans (min_le_left _ _))]
  refine le_of_eq_of_le ?_ (h7.trans_eq ?_)
  · congr 2
    field_simp
  · field_simp

/-- Integrals over normal discs are nearly multiples of the integral over the curve. -/
theorem exists_abs_integral_sub_curveIntegral_le : ∃ C r₀ : ℝ, 0 < r₀ ∧ ∀ f : ℝ → Y → ℝ,
    Continuous (fun p : ℝ × Y => f p.1 p.2) → HasCompactSupport (fun p : ℝ × Y => f p.1 p.2) →
    (∀ t y, 0 ≤ f t y) → tsupport (fun p : ℝ × Y => spread σ d foot f p.1 p.2) ⊆ Ω →
      0 ≤ curveIntegral e σ foot f ∧ ∀ r, 0 < r → r < r₀ →
        |∫ p in {p : ℝ × Y | ‖σ p.1 p.2‖ < r}, f (foot p).1 (foot p).2
            ∂(volume.prod (frameVolume e)) - Real.pi * r ^ 2 * curveIntegral e σ foot f| ≤
          C * r ^ 3 * curveIntegral e σ foot f := by
  obtain ⟨C, r₀, hr₀, h⟩ := exists_tendsto_curveIntegral hn hn1 hv hvl hv1 hσ hd hc
  refine ⟨C, r₀, hr₀, fun f hf hfc hf0 hfΩ => ?_⟩
  obtain ⟨h1, -, h2⟩ := h f hf hfc hf0 ((closure_mono fun p hp => by
    show spread σ d foot f p.1 p.2 ≠ 0
    rw [spread, show foot (p.1, p.2) = p from hd.eq_self p hp.1, tubeCutoff,
      show σ p.1 p.2 = 0 from hp.1, norm_zero, mul_zero, zero_div, sub_zero,
      Real.smoothTransition.one_of_one_le one_le_two, one_smul]
    exact hp.2).trans hfΩ)
  exact ⟨h1, h2⟩

end SeibergWitten.VortexSurface
