/-
Holomorphic curves into a surface read in a chart of the target.
-/
import Canon.Lemmas.RiemannSurface.Similarity.PlaneCurves
import Canon.Lemmas.FloerAnalysis.CONT.PathCoefficients
import Canon.Geometry.Manifold.RiemannSurface

/-!
# Holomorphic curves into a surface

A smooth map `U` of a planar domain to a surface with `dU (i) = J_{Re W} (dU 1)`, for a smooth
path `J` of almost complex structures inducing the orientation and a holomorphic `W` with values
over the open interval, is in the chart at a value a curve in the sense of
`CauchyTransform.IsCurveAt`.  So its fibres are discrete where it is not constant, its critical
points are isolated and it is open.

## Main results

* `CauchyTransform.isCurveAt_chart`: the reading.
* `CauchyTransform.injective_nhds_and_map_nhds`: a regular point is a point of local homeomorphy.
* `CauchyTransform.surface_trichotomy`: constant, or isolated in its fibre, open and regular
  nearby.
-/

open Set Filter Complex HeegaardFloer
open scoped Topology ContDiff Manifold ComplexConjugate

noncomputable section

namespace CauchyTransform

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S]
  {J : ℝ → ∀ a : S, TangentSpace 𝓘(ℝ, ℂ) a →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) a}
  {U : ℂ → S} {W : ℂ → ℂ} {s : Set ℂ} {z₀ : ℂ}

/-- The hypotheses on a curve into a surface on a planar domain. -/
structure IsSurfaceCurveOn (J : ℝ → ∀ a : S, TangentSpace 𝓘(ℝ, ℂ) a →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) a)
    (U : ℂ → S) (W : ℂ → ℂ) (s : Set ℂ) : Prop where
  /-- The structures form a smooth path. -/
  path : IsAlmostComplexPath 𝓘(ℝ, ℂ) J
  /-- They induce the orientation. -/
  positive : ∀ t ∈ Icc (0 : ℝ) 1, ∀ (a : S) (v : ℂ), v ≠ 0 →
    let w : ℂ := J t a v
    0 < (conj v * w).im
  /-- The domain is open. -/
  isOpen : IsOpen s
  /-- The map is smooth. -/
  smooth : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ U s
  /-- The parameter is holomorphic. -/
  holomorphic : DifferentiableOn ℂ W s
  /-- The parameter lies over the open interval. -/
  strip : ∀ z ∈ s, (W z).re ∈ Ioo (0 : ℝ) 1
  /-- The equation. -/
  equation : ∀ z ∈ s, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) U z I =
    J (W z).re (U z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) U z (1 : ℂ))

variable (h : IsSurfaceCurveOn J U W s)
include h

/-- In the chart at a value a curve into a surface is a curve into the plane. -/
theorem isCurveAt_chart (hz₀ : z₀ ∈ s) :
    IsCurveAt (fun p => PathCoefficients.coefficients J (U z₀) ((W p.1).re, p.2))
      (chartAt ℂ (U z₀) ∘ U) z₀ := by
  have : IsManifold 𝓘(ℝ, ℂ) 1 S := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  set a₀ := U z₀ with ha₀
  set φ := extChartAt 𝓘(ℝ, ℂ) a₀ with hφ
  have hφc : ⇑φ = ⇑(chartAt ℂ a₀) := by simp [hφ]
  have ha₀s : a₀ ∈ φ.source := mem_extChartAt_source a₀
  have hs : s ∈ 𝓝 z₀ := h.isOpen.mem_nhds hz₀
  have hUc : ContinuousAt U z₀ := (h.smooth.continuousOn).continuousAt hs
  have hsrc : ∀ᶠ z in 𝓝 z₀, z ∈ s ∧ U z ∈ φ.source :=
    (eventually_mem_set.2 hs).and (hUc.eventually (extChartAt_source_mem_nhds a₀))
  have hT : Icc (0 : ℝ) 1 ×ˢ φ.target ∈ 𝓝 ((W z₀).re, φ a₀) :=
    prod_mem_nhds (Icc_mem_nhds (h.strip z₀ hz₀).1 (h.strip z₀ hz₀).2)
      ((isOpen_extChartAt_target a₀).mem_nhds (φ.map_source ha₀s))
  have hW : ContDiffAt ℝ 2 (fun p : ℂ × ℂ => ((W p.1).re, p.2)) (z₀, φ a₀) := by
    have hWa : ContDiffAt ℝ 2 W z₀ :=
      ((h.holomorphic.analyticAt hs).contDiffAt (n := 2)).restrict_scalars ℝ
    exact ((reCLM.contDiff.contDiffAt.comp z₀ hWa).comp (z₀, φ a₀) contDiffAt_fst).prodMk
      contDiffAt_snd
  have hnear : ∀ᶠ p in 𝓝 (z₀, φ a₀), (W p.1).re ∈ Icc (0 : ℝ) 1 ∧ p.2 ∈ φ.target :=
    hW.continuousAt.eventually (eventually_mem_set.2 hT)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine contMDiffAt_iff_contDiffAt.1 ?_
    exact ((contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas a₀)
      (mem_chart_source ℂ a₀)).comp z₀ ((h.smooth z₀ hz₀).contMDiffAt hs)).of_le (by decide)
  · simp only [Function.comp_apply, ← hφc, ← ha₀]
    exact ContDiffAt.comp (z₀, φ a₀) (g := PathCoefficients.coefficients J a₀)
      (((PathCoefficients.contDiffOn_coefficients h.path.2 a₀).contDiffAt hT).of_le (by decide))
      hW
  · simp only [Function.comp_apply, ← hφc, ← ha₀]
    filter_upwards [hnear] with p hp v
    have hA := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm (I := 𝓘(ℝ, ℂ)) hp.2
    have hB := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt (I := 𝓘(ℝ, ℂ)) hp.2
    rw [modelWithCornersSelf_coe, range_id, mfderivWithin_univ] at hA hB
    set b := φ.symm p.2 with hb
    set D := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ b with hD
    set D' := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm p.2 with hD'
    show D (J (W p.1).re b (D' (D (J (W p.1).re b (D' v))))) = -v
    have h1 : D' (D (J (W p.1).re b (D' v))) = J (W p.1).re b (D' v) :=
      ContinuousLinearMap.ext_iff.1 hB _
    rw [h1, h.path.1 _ hp.1, map_neg]
    exact congrArg (-·) (ContinuousLinearMap.ext_iff.1 hA v)
  · intro v hv
    have := h.positive (W z₀).re (Ioo_subset_Icc_self (h.strip z₀ hz₀)) a₀ v hv
    simp only [Function.comp_apply, ← hφc, ← ha₀]
    rw [hφ, PathCoefficients.coefficients_self]
    exact this
  · filter_upwards [hsrc] with z hz
    obtain ⟨hzs, hzφ⟩ := hz
    have hB := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := 𝓘(ℝ, ℂ)) hzφ
    rw [modelWithCornersSelf_coe, range_id, mfderivWithin_univ] at hB
    have hd : ∀ e, fderiv ℝ (chartAt ℂ a₀ ∘ U) z e =
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ (U z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) U z e) := fun e => by
      rw [← hφc, ← mfderiv_eq_fderiv, mfderiv_comp z (mdifferentiableAt_extChartAt
          (by rwa [hφ, extChartAt_source] at hzφ))
        (((h.smooth z hzs).contMDiffAt (h.isOpen.mem_nhds hzs)).mdifferentiableAt (by simp))]
      rfl
    rw [hd, hd, h.equation z hzs]
    show _ = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ (φ.symm ((chartAt ℂ a₀) (U z))) (J (W z).re
      (φ.symm ((chartAt ℂ a₀) (U z))) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm ((chartAt ℂ a₀) (U z))
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ (U z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) U z (1 : ℂ)))))
    have key : ∀ (b : S), b = U z → ∀ w : ℂ,
        w = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) U z (1 : ℂ) →
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ (U z) (J (W z).re (U z)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) U z (1 : ℂ))) =
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ b (J (W z).re b w) := by
      rintro b rfl w rfl
      rfl
    rw [← hφc]
    exact key _ (φ.left_inv hzφ) _ (ContinuousLinearMap.ext_iff.1 hB _)

/-- At a regular point the map is injective nearby and open. -/
theorem injective_nhds_and_map_nhds (hz₀ : z₀ ∈ s)
    (hreg : Function.Bijective (fderiv ℝ (chartAt ℂ (U z₀) ∘ U) z₀)) :
    (∃ N ∈ 𝓝 z₀, InjOn U N) ∧ map U (𝓝 z₀) = 𝓝 (U z₀) := by
  set φ := chartAt ℂ (U z₀)
  have hc := isCurveAt_chart h hz₀
  set L : ℂ ≃L[ℝ] ℂ :=
    (LinearEquiv.ofBijective (fderiv ℝ (φ ∘ U) z₀).toLinearMap hreg).toContinuousLinearEquiv
  have hst : HasStrictFDerivAt (φ ∘ U) (L : ℂ →L[ℝ] ℂ) z₀ :=
    (hc.smooth.hasStrictFDerivAt (by norm_num)).congr_fderiv (by ext; rfl)
  have hev : ∀ᶠ z in 𝓝 z₀, U z ∈ φ.source :=
    ((h.smooth.continuousOn).continuousAt (h.isOpen.mem_nhds hz₀)).eventually
      (φ.open_source.mem_nhds (mem_chart_source ℂ _))
  refine ⟨⟨(hst.toOpenPartialHomeomorph _).source, (hst.toOpenPartialHomeomorph _).open_source.mem_nhds
      hst.mem_toOpenPartialHomeomorph_source, fun x hx y hy hxy =>
        (hst.toOpenPartialHomeomorph _).injOn hx hy (congrArg φ hxy)⟩, ?_⟩
  have hm := hst.map_nhds_eq_of_equiv
  have heq : U =ᶠ[𝓝 z₀] φ.symm ∘ (φ ∘ U) := hev.mono fun z hz => (φ.left_inv hz).symm
  rw [Filter.map_congr heq, ← Filter.map_map, hm]
  have hsymm := φ.symm.map_nhds_eq (x := φ (U z₀)) (φ.map_source (mem_chart_source ℂ _))
  rwa [φ.left_inv (mem_chart_source ℂ _)] at hsymm

/-- **The trichotomy**: near a point a curve is constant, or else the point is isolated in its
fibre, the map is open there, and every nearby point is one of local homeomorphy. -/
theorem surface_trichotomy (hz₀ : z₀ ∈ s) :
    (∀ᶠ z in 𝓝 z₀, U z = U z₀) ∨
      (∀ᶠ z in 𝓝[≠] z₀, U z ≠ U z₀) ∧ (∀ N ∈ 𝓝 z₀, U '' N ∈ 𝓝 (U z₀)) ∧
        ∀ᶠ z in 𝓝[≠] z₀, (∃ N ∈ 𝓝 z, InjOn U N) ∧ map U (𝓝 z) = 𝓝 (U z) := by
  set φ := chartAt ℂ (U z₀)
  have hc := isCurveAt_chart h hz₀
  have hev : ∀ᶠ z in 𝓝 z₀, U z ∈ φ.source ∧ z ∈ s :=
    (((h.smooth.continuousOn).continuousAt (h.isOpen.mem_nhds hz₀)).eventually
      (φ.open_source.mem_nhds (mem_chart_source ℂ _))).and
        (eventually_mem_set.2 (h.isOpen.mem_nhds hz₀))
  by_cases hconst : ∀ᶠ z in 𝓝 z₀, (φ ∘ U) z = (φ ∘ U) z₀
  · refine Or.inl ?_
    filter_upwards [hconst, hev] with z hz hz' using φ.injOn hz'.1 (mem_chart_source ℂ _) hz
  refine Or.inr ⟨?_, fun N hN => ?_, ?_⟩
  · filter_upwards [(eventually_eq_or_eventually_ne hc).resolve_left hconst] with z hz he
    exact hz (congrArg φ he)
  · have hN' : N ∩ {z | U z ∈ φ.source ∧ z ∈ s} ∈ 𝓝 z₀ := inter_mem hN hev
    have hi := image_mem_nhds hc hconst hN'
    have hsymm := φ.symm.map_nhds_eq (x := φ (U z₀)) (φ.map_source (mem_chart_source ℂ _))
    rw [φ.left_inv (mem_chart_source ℂ _)] at hsymm
    rw [← hsymm]
    refine mem_of_superset (image_mem_map hi) ?_
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨z, hz.1, (φ.left_inv hz.2.1).symm⟩
  · filter_upwards [eventually_regular hc hconst, nhdsWithin_le_nhds hev] with z hz hz'
    refine injective_nhds_and_map_nhds h hz'.2 ?_
    -- the chart at `z₀` and the chart at `z` differ by a diffeomorphism
    set ψ := chartAt ℂ (U z)
    have hback : ContDiffAt ℝ 1 (φ ∘ ψ.symm) (ψ (U z)) := by
      refine contMDiffAt_iff_contDiffAt.1 ?_
      refine (contMDiffAt_of_mem_maximalAtlas (I := 𝓘(ℝ, ℂ))
        (IsManifold.chart_mem_maximalAtlas (U z₀)) ?_).comp (ψ (U z))
        ((contMDiffOn_symm_of_mem_maximalAtlas (I := 𝓘(ℝ, ℂ))
          (IsManifold.chart_mem_maximalAtlas (U z))).contMDiffAt
            (ψ.open_target.mem_nhds (ψ.map_source (mem_chart_source ℂ _))))
      rw [ψ.left_inv (mem_chart_source ℂ _)]
      exact hz'.1
    have hUc : ContinuousAt U z :=
      (h.smooth.continuousOn).continuousAt (h.isOpen.mem_nhds hz'.2)
    have he : (φ ∘ U) =ᶠ[𝓝 z] (φ ∘ ψ.symm) ∘ (ψ ∘ U) := by
      filter_upwards [hUc.eventually (ψ.open_source.mem_nhds (mem_chart_source ℂ _))] with x hx
      simp [ψ.left_inv hx]
    have hψd : DifferentiableAt ℝ (ψ ∘ U) z :=
      (isCurveAt_chart h hz'.2).smooth.differentiableAt (by norm_num)
    rw [he.fderiv_eq, fderiv_comp z (hback.differentiableAt one_ne_zero) hψd] at hz
    refine ⟨Function.Injective.of_comp hz.1, ?_⟩
    exact (LinearMap.injective_iff_surjective (f := (fderiv ℝ (ψ ∘ U) z).toLinearMap)).1
      (Function.Injective.of_comp hz.1)

end CauchyTransform
