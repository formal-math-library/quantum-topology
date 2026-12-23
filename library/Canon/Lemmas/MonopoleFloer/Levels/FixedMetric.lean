/-
The energy of the connection zero along a path of exact one-forms for a fixed metric.
-/
import Canon.Lemmas.MonopoleFloer.Levels.ZeroEnergy
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.ExactPerturbation

/-!
# The energy of the connection zero for a fixed metric

A smooth path of one-forms on a closed three-manifold with a metric does not move near the zeros of
their curls. Off the zeros the curls have vacua. The integral of the one-form over their curvature,
less that of the connection zero, changes by the flux through the velocity of the one-form.

## Main results

* `FurtherProofs.MonopoleKnot.exists_isVacuumData_exactForm`: the vacua.
* `FurtherProofs.MonopoleKnot.integral_sub_starCurvature_zero_sub`: the flux.
-/

open Manifold MeasureTheory MonopoleFloer Set Topology
open SeibergWitten (direction direction_sum_smul)
open SeibergWitten.LargeField
open scoped ContDiff Manifold Matrix

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {n : Y → Fin 3 → ℝ}
  (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n) (hn1 : ∀ y, n y ⬝ᵥ n y = 1) {l : ℝ → Y → Fin 3 → ℝ}
  (hl : IsSmoothFunctionFamily l)
include hn hn1 hl

/-- The curls of a path of one-forms have vacua at all times. -/
theorem exists_isVacuumData_exactForm : ∃ (A : ℝ → Y → Fin 3 → ℝ) (τ : ℝ → Y → Fin 3 → Fin 3 → ℝ),
    ∀ t, IsVacuumData he (fun y => ∑ k, n y k • e k y) (exactForm he (l t)) (A t) (τ t) := by
  borelize Y
  have hd : direction he (fun y => ∑ k, n y k • e k y) = n := funext fun y =>
    direction_sum_smul he ((Finset.sum_congr rfl fun j _ => sq _).trans (hn1 y))
  obtain ⟨A, τ, hA, -⟩ := exists_isVacuumData (W := ℝ) (he := fun _ => he)
    (u := fun _ y => ∑ k, n y k • e k y) (v := fun t => exactForm he (l t))
    (isFrameFamily_const he) (by simpa only [hd] using isSmoothFunctionFamily_const hn)
    (fun _ y => by rw [hd, hn1]) (isSmoothFunctionFamily_frameCurl hl)
    fun t y => FrameHodge.codifferential_frameCurl he (hl.contMDiff t) y
  exact ⟨A, τ, hA⟩

variable [ConnectedSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  (h0 : ∀ t y, exactForm he (l t) y = 0 → ∀ᶠ z in 𝓝 y, ∀ s, l s z = l 0 z)
  {A : ℝ → Y → Fin 3 → ℝ} {τ : ℝ → Y → Fin 3 → Fin 3 → ℝ}
  (hA : ∀ t, IsVacuumData he (fun y => ∑ k, n y k • e k y) (exactForm he (l t)) (A t) (τ t))
  {t₀ : ℝ} (hA0 : Integrable (A t₀) (frameVolume e))
  (hz : ∀ᵐ y ∂frameVolume e, exactForm he (l t₀) y ≠ 0)
include h0 hA hA0 hz

/-- **The energy of the connection zero** for a fixed metric changes by the flux of the vacua
through the velocity of the one-forms. -/
theorem integral_sub_starCurvature_zero_sub (a b : ℝ) :
    let D (t : ℝ) (y : Y) := A t y - starCurvature he (fun y => ∑ k, n y k • e k y) 0 y
    (∀ t, Integrable (A t) (frameVolume e)) ∧
      Continuous (fun t => ∫ y, deriv (fun s => l s y) t ⬝ᵥ D t y ∂frameVolume e) ∧
        ∫ t in a..b, ∫ y, deriv (fun s => l s y) t ⬝ᵥ D t y ∂frameVolume e =
          ∫ y, l b y ⬝ᵥ D b y ∂frameVolume e - ∫ y, l a y ⬝ᵥ D a y ∂frameVolume e := by
  borelize Y
  intro D
  let P : DataPath Y :=
    { frame := fun _ => e
      isLocalFrameOn := fun _ => he
      contMDiff_frame := fun i j => contMDiff_const.congr fun p => he.coeff_self (mem_univ p.2) j i
      direction := n
      contMDiff_direction := hn
      direction_ne_zero := fun y h => by simpa [h] using hn1 y
      form := fun t => exactForm he (l t)
      contMDiff_form := isSmoothFunctionFamily_frameCurl hl
      isTame := fun t => isTame_exactPerturbation (hl.contMDiff t) }
  have hdl (t : ℝ) (k : Fin 3) (y : Y) :
      frameCurl (P.isLocalFrameOn t) (fun k y => l t y k) k y = P.form t y k := rfl
  have h1 (t : ℝ) (y : Y) (hy : P.form t y = 0) : ∃ μ : ℝ → ℝ, ∀ᶠ z in 𝓝 y, ∀ s,
      l s z = μ s • l 0 z ∧ ∀ i, P.frame s i z = μ s • P.frame 0 i z :=
    ⟨fun _ => 1, (h0 t y hy).mono fun z hz s =>
      ⟨by rw [hz, one_smul], fun i => (one_smul _ _).symm⟩⟩
  obtain ⟨-, -, h2, -⟩ := P.exists_integral_sub_starCurvature_eq hl hdl h1 hA hA0 hz
  have hz0 : frameVolume e {y | exactForm he (l 0) y = 0} = 0 := measure_mono_null (fun y hy => by
    obtain ⟨μ, hμ⟩ := P.exists_form_eq_sq_smul hl hdl h1 0 hy
    have h3 : exactForm he (l t₀) y = μ t₀ ^ 2 • exactForm he (l 0) y := (hμ.self_of_nhds t₀).2.2
    rw [show exactForm he (l 0) y = 0 from hy, smul_zero] at h3
    exact not_not.2 h3) hz
  obtain ⟨-, h3, h4⟩ := P.contDiff_integral_sub_starCurvature_zero hl hdl hA (h2 0) hz0 h1
  have hS (t : ℝ) (y : Y) (i j : Fin 3) : P.strain t y i j = 0 := by
    change (deriv (fun _ => frameMatrix he e y i j) t +
      deriv (fun _ => frameMatrix he e y j i) t) / 2 = 0
    simp
  have hV (t : ℝ) (y : Y) : P.formSpeed l t y = deriv (fun s => l s y) t := by
    refine Eq.trans (funext fun k => ?_)
      (deriv_pi fun k => differentiableAt_pi.1 (hl.differentiableAt y t) k).symm
    change deriv (fun s => (frameMatrix he e y *ᵥ l s y) k) t = _
    have h1 : frameMatrix he e y = 1 := Matrix.ext fun i j =>
      (he.coeff_self (mem_univ y) j i).trans (by simp [Matrix.one_apply])
    simp only [h1, Matrix.one_mulVec]
  simp only [hS, hV, zero_mul, Finset.sum_const_zero, integral_zero, mul_zero, sub_zero] at h4
  refine ⟨h2, (h3.continuous_deriv le_rfl).congr h4, ?_⟩
  refine (intervalIntegral.integral_congr fun t _ => (h4 t).symm).trans
    (intervalIntegral.integral_deriv_eq_sub (fun t _ => h3.differentiable one_ne_zero t)
      ((h3.continuous_deriv le_rfl).intervalIntegrable _ _))

end FurtherProofs.MonopoleKnot
