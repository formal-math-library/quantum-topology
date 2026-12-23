/-
The errors of pairs of a connection and a spinor in common coordinates.
-/
import Canon.Lemmas.Manifold.FrameIdentification.Cut
import Canon.Lemmas.SeibergWitten.VortexSurface.CarriedFields
import Canon.Lemmas.SeibergWitten.VortexSurface.WindowNorms

/-!
# Errors in common coordinates

If open sets of two manifolds are identified such that the frames, the fields and the perturbations
there agree, then also the errors in the Seiberg-Witten equations agree for pairs that are carried
from one of them to the other one.

## Main results

* `SeibergWitten.VortexSurface.pathError_eq_of_isFrameIdentification`: the errors.
* `SeibergWitten.VortexSurface.windowMean_le_of_isFrameIdentification`: their norms on intervals.
-/

open Manifold MeasureTheory Set Topology
open scoped ContDiff Quaternion
open private frameDeriv_comp_eq from Canon.Lemmas.SeibergWitten.VortexSurface.CarriedFields

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y Y' : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [TopologicalSpace Y'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y']
  [IsManifold (𝓡 3) ∞ Y'] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {e' : Fin 3 → (y : Y') → TangentSpace (𝓡 3) y}

/-- **The error of a pair in common coordinates.** -/
theorem pathError_eq_of_isFrameIdentification
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ}
    {u : (y : Y) → TangentSpace (𝓡 3) y} {u' : (y : Y') → TangentSpace (𝓡 3) y}
    {j : OpenPartialHomeomorph Y' Y} (hj : IsFrameIdentification e' e j) {t : ℝ} {y : Y'}
    (hy : y ∈ j.source) (hdir : ∀ y ∈ j.source, direction he' u' y = direction he u (j y))
    {w : ℝ → Y → Fin 3 → ℝ} {w' : ℝ → Y' → Fin 3 → ℝ} (hw : w' t y = w t (j y))
    {A φ : ℝ → Y → ℍ[ℝ]} {A' φ' : ℝ → Y' → ℍ[ℝ]}
    (hA : ∀ᶠ p : ℝ × Y' in 𝓝 (t, y), A' p.1 p.2 = A p.1 (j p.2))
    (hφ : ∀ᶠ p : ℝ × Y' in 𝓝 (t, y), φ' p.1 p.2 = φ p.1 (j p.2)) :
    pathError he' u' w' A' φ' t y = pathError he u w A φ t (j y) := by
  have h1 : φ' t y = φ t (j y) := hφ.self_of_nhds
  have h2 {f : ℝ → Y → ℍ[ℝ]} {f' : ℝ → Y' → ℍ[ℝ]}
      (hf : ∀ᶠ p : ℝ × Y' in 𝓝 (t, y), f' p.1 p.2 = f p.1 (j p.2)) {W : Type}
      [NormedAddCommGroup W] [NormedSpace ℝ W] (F : ℍ[ℝ] → W) :
      deriv (fun s => F (f' s y)) t = deriv (fun s => F (f s (j y))) t ∧ ∀ k,
        frameDeriv e' k (fun z => F (f' t z)) y = frameDeriv e k (fun z => F (f t z)) (j y) := by
    refine ⟨Filter.EventuallyEq.deriv_eq <| ((continuous_id.prodMk
      continuous_const).continuousAt.eventually hf).mono fun s hs => congrArg F hs, fun k => ?_⟩
    have h3 : (fun z => F (f' t z)) =ᶠ[𝓝 y] fun z => F (f t (j z)) :=
      ((continuous_const.prodMk continuous_id).continuousAt.eventually hf).mono fun z hz =>
        congrArg F hz
    exact (congrArg (fun L : TangentSpace (𝓡 3) y →L[ℝ] W => L (e' k y)) h3.mfderiv_eq).trans
      (frameDeriv_comp_eq hj hy k fun z => F (f t z))
  have h3 (i : Fin 3) := h2 hA fun q => imPart q i
  have h4 {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (F : (Fin 3 → ℝ) → W) (k : Fin 3) :
      frameDeriv e' k (fun z => F (direction he' u' z)) y =
        frameDeriv e k (fun z => F (direction he u z)) (j y) := by
    have h5 : (fun z => F (direction he' u' z)) =ᶠ[𝓝 y] fun z => F (direction he u (j z)) := by
      filter_upwards [j.open_source.mem_nhds hy] with z hz
      rw [hdir z hz]
    exact (congrArg (fun L : TangentSpace (𝓡 3) y →L[ℝ] W => L (e' k y)) h5.mfderiv_eq).trans
      (frameDeriv_comp_eq hj hy k fun z => F (direction he u z))
  have h5 (k : Fin 3) := h4 (fun v => v) k
  have h6 (k : Fin 3) := h4 (fun v => imQ v) k
  have hS (i k l : Fin 3) : structureFunction he' i k l y = structureFunction he i k l (j y) :=
    hj.structureFunction_eq (he := he) (he' := he') hy i k l
  have hspin (i : Fin 3) : spinCoeff he' i y = spinCoeff he i (j y) := by
    simp only [spinCoeff, frameLeviCivitaCoeff, hS]
    rfl
  have h7 : pathCurvature he' u' A' t y = pathCurvature he u A t (j y) := by
    simp only [pathCurvature, MonopoleFloer.starCurvature, SeibergWitten.curvature, hS, hdir y hy,
      h5, fun i => (h3 i).1, fun i k => (h3 i).2 k, (h2 hA fun q => q.re).2, hA.self_of_nhds]
  have h8 : pathDirac he' u' A' φ' t y = pathDirac he u A φ t (j y) := by
    simp only [pathDirac, dirac, SeibergWitten.spinorDeriv, hspin, h6, hdir y hy,
      (h2 hφ fun q => q).1, (h2 hφ fun q => q).2, h1, hA.self_of_nhds]
  rw [pathError, pathError, h7, h1, hdir y hy, hw, h8]

/-- **Norms on intervals in common coordinates.** Finitely many parts of a manifold are identified
with parts of another one. The field `f` vanishes outside these parts, and there it is at most as
large as a field `g i` in the other coordinates. -/
theorem windowMean_le_of_isFrameIdentification [CompactSpace Y] [CompactSpace Y']
    [MeasurableSpace Y] [BorelSpace Y] [MeasurableSpace Y'] [BorelSpace Y'] {ι : Type*} [Fintype ι]
    {e : ι → Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    (he : ∀ i, IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (e i) univ)
    (he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ)
    {j : ι → OpenPartialHomeomorph Y' Y} (hj : ∀ i, IsFrameIdentification e' (e i) (j i))
    {W W' : Type*} [NormedAddCommGroup W] [NormedAddCommGroup W'] {f : ℝ → Y' → W'}
    {g : ι → ℝ → Y → W} (hf : Continuous fun p : ℝ × Y' => f p.1 p.2)
    (hg : ∀ i, Continuous fun p : ℝ × Y => g i p.1 p.2)
    (h : ∀ t y, f t y = 0 ∨ ∃ i, y ∈ (j i).source ∧ ‖f t y‖ ≤ ‖g i t (j i y)‖) (s : ℝ) :
    windowMean e' f s ≤ ∑ i, windowMean (e i) (g i) s := by
  have (i : ι) := isFiniteMeasure_frameVolume (he i)
  have := isFiniteMeasure_frameVolume he'
  have hgt (i : ι) (t : ℝ) : Integrable (fun y => ‖g i t y‖ ^ 2) (frameVolume (e i)) :=
    (((hg i).comp (Continuous.prodMk_right t)).norm.pow 2).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hft (t : ℝ) : Integrable (fun y => ‖f t y‖ ^ 2) (frameVolume e') :=
    ((hf.comp (Continuous.prodMk_right t)).norm.pow 2).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have h1 (t : ℝ) : ∫ y, ‖f t y‖ ^ 2 ∂frameVolume e' ≤
      ∑ i, ∫ y, ‖g i t y‖ ^ 2 ∂frameVolume (e i) := by
    have h2 (i : ι) := (hj i).integral_indicator_comp (hgt i t)
    calc
      ∫ y, ‖f t y‖ ^ 2 ∂frameVolume e' ≤ ∫ y, ∑ i, (j i).source.indicator
          ((fun y => ‖g i t y‖ ^ 2) ∘ j i) y ∂frameVolume e' := by
        refine integral_mono (hft t) (integrable_finsetSum _ fun i _ => (h2 i).1) fun y => ?_
        have h3 (i : ι) : 0 ≤ (j i).source.indicator ((fun y => ‖g i t y‖ ^ 2) ∘ j i) y :=
          indicator_nonneg (fun y _ => sq_nonneg _) _
        obtain h4 | ⟨i, hi, h4⟩ := h t y
        · simpa [h4] using Finset.sum_nonneg fun i _ => h3 i
        · refine le_trans ?_ (Finset.single_le_sum (fun i _ => h3 i) (Finset.mem_univ i))
          rw [indicator_of_mem hi]
          exact pow_le_pow_left₀ (norm_nonneg _) h4 2
      _ = ∑ i, ∫ y in (j i).target, ‖g i t y‖ ^ 2 ∂frameVolume (e i) := by
        rw [integral_finsetSum _ fun i _ => (h2 i).1]
        exact Finset.sum_congr rfl fun i _ => (h2 i).2
      _ ≤ _ := Finset.sum_le_sum fun i _ =>
          setIntegral_le_integral (hgt i t) (.of_forall fun _ => sq_nonneg _)
  have h2 := memLp_one_iff_integrable.1 (memLp_window he' (f := fun t y => ‖f t y‖ ^ 2)
    (hf.norm.pow 2) s 1)
  have h3 (i : ι) := memLp_one_iff_integrable.1 (memLp_window (he i) (f := fun t y => ‖g i t y‖ ^ 2)
    ((hg i).norm.pow 2) s 1)
  refine Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg fun i _ => Real.sqrt_nonneg _, ?_⟩
  refine le_trans ?_ (Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => Real.sqrt_nonneg _)
  have h4 (i : ι) : windowMean (e i) (g i) s ^ 2 =
      ∫ t in Icc s (s + 1), ∫ y, ‖g i t y‖ ^ 2 ∂frameVolume (e i) := by
    rw [windowMean, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _), setIntegral_prod _ (h3 i)]
    simp only [Measure.restrict_univ]
  simp only [h4]
  rw [setIntegral_prod _ h2]
  simp only [← Measure.prod_restrict, Measure.restrict_univ] at h2 h3 ⊢
  rw [← integral_finsetSum _ fun i _ => (h3 i).integral_prod_left]
  exact integral_mono h2.integral_prod_left
    (integrable_finsetSum _ fun i _ => (h3 i).integral_prod_left) h1

end SeibergWitten.VortexSurface
