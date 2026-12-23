/-
Sums of integrals over a holomorphic curve.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveIntegral

/-!
# Sums of integrals over a curve

The integral over the zeros of a normal section is a limit of means over normal discs. It is
additive.

## Main results

* `SeibergWitten.VortexSurface.integrableOn_foot`: functions of the centres are integrable.
* `SeibergWitten.VortexSurface.curveIntegral_eq_sum`: the integral of a sum.
-/

open Filter Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set
open SeibergWitten.LargeField
open scoped ContDiff Manifold Matrix Quaternion Topology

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
  (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) (hσ : IsNormalSection he u v Ω σ P B)
  (hd : IsRetraction e σ d foot R) (hc : ∃ C, ∀ t y, ‖σ t y‖ < d → ∀ h : ℍ[ℝ],
    ‖h‖ ≤ C * (‖R t y h‖ + ‖alphaPart (v t y) (direction he u y) (pathDeriv e σ t y h)‖))
include hn hn1 hv hv1 hσ hd hc

/-- Functions of the centres of normal discs are integrable. -/
theorem integrableOn_foot {f : ℝ → Y → ℝ} (hf : Continuous fun p : ℝ × Y => f p.1 p.2)
    (hfc : HasCompactSupport fun p : ℝ × Y => f p.1 p.2) (hf0 : ∀ t y, 0 ≤ f t y)
    (hfΩ : closure ({p : ℝ × Y | σ p.1 p.2 = 0} ∩ Function.support fun p : ℝ × Y => f p.1 p.2) ⊆ Ω)
    {r : ℝ} (hr : r ≤ d / 3) : IntegrableOn (fun p : ℝ × Y => f (foot p).1 (foot p).2)
      {p : ℝ × Y | ‖σ p.1 p.2‖ < r} (volume.prod (frameVolume e)) := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) Y
  have := isLocallyFiniteMeasure_frameVolume he
  have hd0 := hd.pos
  obtain ⟨g, hg, hgc, -, hgr, hgf⟩ := exists_tsupport_subset_regularSet hn1 hv1 hσ hf hfc
    (fun p => hf0 p.1 p.2) hfΩ
  obtain ⟨h1, h2⟩ := continuous_disc hn hn1 hv hv1 hσ hd hc hg hgc hgr
    (w := fun r => Real.smoothTransition (2 - 3 * r / d))
    (Real.smoothTransition.continuous.comp (by fun_prop)) (r := 2 * d / 3) (by linarith)
    fun r hr => Real.smoothTransition.zero_of_nonpos
      (sub_nonpos.2 ((le_div_iff₀ hd0).2 (by linarith)))
  refine ((h1.integrable_of_hasCompactSupport h2).integrableOn).congr_fun (fun p hp => ?_)
    (measurableSet_lt hσ.contMDiff.continuous.norm.measurable measurable_const)
  have hp : ‖σ p.1 p.2‖ < r := hp
  have h3 : 3 * ‖σ p.1 p.2‖ / d ≤ 1 := (div_le_iff₀ hd0).2 (by linarith)
  show Real.smoothTransition _ * g (foot p) = f (foot p).1 (foot p).2
  rw [Real.smoothTransition.one_of_one_le (by linarith), one_mul,
    hgf _ (hd.eq_zero p (by linarith))]

variable (hvl : ∀ l : List (Fin 4), ∃ C, ∀ t y, ‖pathDerivs e v l t y‖ ≤ C)
include hvl

/-- The integral over the curve of a sum. -/
theorem curveIntegral_eq_sum {ι : Type*} [Fintype ι] {f : ι → ℝ → Y → ℝ} {g : ℝ → Y → ℝ}
    (hf : ∀ j, Continuous fun p : ℝ × Y => f j p.1 p.2)
    (hfc : ∀ j, HasCompactSupport fun p : ℝ × Y => f j p.1 p.2) (hf0 : ∀ j t y, 0 ≤ f j t y)
    (hfΩ : ∀ j, closure ({p : ℝ × Y | σ p.1 p.2 = 0} ∩
      Function.support fun p : ℝ × Y => f j p.1 p.2) ⊆ Ω)
    (hg : ∀ t y, σ t y = 0 → g t y = ∑ j, f j t y) :
    curveIntegral e σ foot g = ∑ j, curveIntegral e σ foot (f j) := by
  obtain ⟨C, r₀, hr₀, h⟩ := exists_tendsto_curveIntegral hn hn1 hv hvl hv1 hσ hd hc
  have h1 := tendsto_finsetSum Finset.univ fun j _ => (h (f j) (hf j) (hfc j) (hf0 j) (hfΩ j)).2.1
  refine (h1.congr' ?_).limUnder_eq
  have hd0 := hd.pos
  filter_upwards [Ioo_mem_nhdsGT (show 0 < d / 3 by positivity)] with r hr
  rw [← Finset.mul_sum, ← integral_finsetSum _ fun j _ => integrableOn_foot hn hn1 hv hv1 hσ hd hc
    (hf j) (hfc j) (hf0 j) (hfΩ j) hr.2.le]
  congr 1
  refine setIntegral_congr_fun (measurableSet_lt hσ.contMDiff.continuous.norm.measurable
    measurable_const) fun p (hp : ‖σ p.1 p.2‖ < r) => ?_
  exact (hg _ _ (hd.eq_zero p (by linarith [hr.2]))).symm

end SeibergWitten.VortexSurface
