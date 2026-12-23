import Canon.Lemmas.SeibergWitten.Cylinder.EndModuli.GaugeProjection
import Canon.Published3.SeibergWitten.InfinitesimalGauge

/-!
# The gauge direction of a function of class `L²_1`

The proofs about manifolds with an end take the gauge direction of a function as a bounded operator
`SeibergWitten.Cylinder.gaugeImage` from functions of class `L²_1` to square integrable triples.  It
is the only bounded operator that takes a smooth function with compact support to the official
variation of the configuration by the infinitesimal gauge transformation of this function.

## Main result

* `Published3.Links.GaugeImage.eq_gaugeImage_iff`
-/

open MeasureTheory Set Quaternion Manifold
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Published3.Links.GaugeImage

open _root_.SeibergWitten Cylinder

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x} {τ : M → ℝ} {c : M → ℍ[ℝ] × (Fin 3 → ℝ)}

/-- The gauge direction of a function of class `L²_1` that has derivatives along the frame almost
everywhere is its official gauge direction, with the function of the triple zero. -/
theorem coeFn_gaugeImage_eq (hc : MemLp (linearizationField he u c) ∞ (frameVolume e))
    {J : ↥(frameSobolevJets ℝ he)} {f : M → ℝ}
    (hJ : J.1 =ᵐ[frameVolume e] fun x => (f x, fun i => frameDeriv e i f x)) :
    gaugeImage he u c hc J =ᵐ[frameVolume e] fun x =>
      let v := Published3.SeibergWitten.infinitesimalGauge he u (fun y => (c y).1) f x
      tripleEquiv (v.1, v.2, 0) := by
  filter_upwards [coeFn_gaugeImage hc J, hJ] with x h1 h2
  rw [h1, h2]
  refine congrArg tripleEquiv (Prod.ext ?_ rfl)
  simp [Published3.SeibergWitten.infinitesimalGauge, gaugeBlock, spinorSMul]

variable [T2Space M] [SigmaCompactSpace M]

/-- **The gauge direction.**  On a manifold with a cylindrical end, a bounded operator from
functions of class `L²_1` to square integrable triples is `gaugeImage` exactly when it takes every
smooth function with compact support to its official gauge direction, with the function of the
triple zero. -/
theorem eq_gaugeImage_iff (h : IsCylindricalEnd he u τ)
    (hc : MemLp (linearizationField he u c) ∞ (frameVolume e))
    (T : ↥(frameSobolevJets ℝ he) →L[ℝ] Lp TripleSpace 2 (frameVolume e)) :
    T = gaugeImage he u c hc ↔ ∀ (J : ↥(frameSobolevJets ℝ he)) (f : M → ℝ),
      ContMDiff I 𝓘(ℝ) ∞ f → HasCompactSupport f →
      (J.1 =ᵐ[frameVolume e] fun x => (f x, fun i => frameDeriv e i f x)) →
      T J =ᵐ[frameVolume e] fun x =>
        let v := Published3.SeibergWitten.infinitesimalGauge he u (fun y => (c y).1) f x
        tripleEquiv (v.1, v.2, 0) := by
  refine ⟨fun hT J f _ _ hJ => hT ▸ coeFn_gaugeImage_eq hc hJ, fun hT => ?_⟩
  refine ContinuousLinearMap.ext fun J => ?_
  exact induction_on_smooth_function h (isClosed_eq T.continuous (gaugeImage he u c hc).continuous)
    (fun K f hf hfc hK => Lp.ext ((hT K f hf hfc hK).trans (coeFn_gaugeImage_eq hc hK).symm)) J

end Published3.Links.GaugeImage
