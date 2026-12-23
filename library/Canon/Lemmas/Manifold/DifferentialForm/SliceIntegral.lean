/-
The integral over a compact factor of the slices of a form on a product of manifolds.
-/
import Canon.Lemmas.Analysis.ParametricManifoldIntegral
import Canon.Lemmas.Manifold.DeRhamHomotopy
import Canon.Manifold.Orientation.Prod

/-!
# Integrals of the slices of a form

Let `M` be a manifold without boundary modelled on a finite-dimensional space and `N` a compact
manifold with a finite measure `μ` and a continuous weight `w`.  A form `σ` on `M × N` has the
slices `σ|_{M × {y}}`; their weighted integral is a form on `M`.  It is smooth when `σ` is, and
its exterior derivative is the integral of the slices of `dσ`.

## Main results

* `Manifold.sliceIntegral`: the integral of the slices.
* `Manifold.isSmoothForm_sliceIntegral`: it is smooth.
* `Manifold.extDeriv_sliceIntegral`: `d` commutes with it.
-/

open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {J : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N]
  {k : ℕ}

variable (I J) in
/-- The weighted integral over `y` of the slices at `y` of a form on `M × N`. -/
def sliceIntegral [MeasurableSpace N] (μ : Measure N) (w : N → ℝ)
    (σ : (p : M × N) → TangentSpace (I.prod J) p [⋀^Fin k]→L[ℝ] ℝ) :
    (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ := fun x =>
  show E [⋀^Fin k]→L[ℝ] ℝ from
    ∫ y, w y • (show E [⋀^Fin k]→L[ℝ] ℝ from pullback I (I.prod J) (fun x => (x, y)) σ x) ∂μ

variable [IsManifold I ∞ M] [IsManifold J ∞ N]
  {σ : (p : M × N) → TangentSpace (I.prod J) p [⋀^Fin k]→L[ℝ] ℝ}

/-- A slice of a form, read in a chart, is the form read in a product chart on the vectors of
the first factor. -/
theorem formInChartB_slice (σ : (p : M × N) → TangentSpace (I.prod J) p [⋀^Fin k]→L[ℝ] ℝ)
    (x₀ : M) (y₀ : N) {z : E} (hz : z ∈ (extChartAt I x₀).target) {y : N}
    (hy : y ∈ (extChartAt J y₀).source) :
    formInChartB I x₀ (pullback I (I.prod J) (fun x => (x, y)) σ) z =
      (formInChartB (I.prod J) (x₀, y₀) σ (z, extChartAt J y₀ y)).compContinuousLinearMap
        (ContinuousLinearMap.inl ℝ E EN) := by
  set p : M := (extChartAt I x₀).symm z
  have hp : p ∈ (extChartAt I x₀).source := (extChartAt I x₀).map_target hz
  have hsymm : (extChartAt (I.prod J) (x₀, y₀)).symm (z, extChartAt J y₀ y) = (p, y) := by
    rw [extChartAt_prod]
    exact Prod.ext rfl ((extChartAt J y₀).left_inv hy)
  have hm : ∀ u : E,
      (mfderiv I (I.prod J) (fun x : M => (x, y)) p u : E × EN) = (u, 0) := fun u => by
    rw [mfderiv_prod_left]
    rfl
  have ht : ∀ u : E,
      (tangentCoordChange (I.prod J) (x₀, y₀) (p, y) (p, y) ((u, 0) : E × EN) : E × EN) =
        (tangentCoordChange I x₀ p p u, 0) := fun u => by
    have h := congrArg (fun T : E × EN →L[ℝ] E × EN => T (u, 0))
      (tangentCoordChange_prod (I := I) (J := J) (p := (x₀, y₀)) (q := (p, y)) (z := (p, y))
        ⟨hp, mem_extChartAt_source p⟩ ⟨hy, mem_extChartAt_source y⟩)
    refine h.trans ?_
    simp
  have hc : formInChartB (I.prod J) (x₀, y₀) σ (z, extChartAt J y₀ y) =
      (show (E × EN) [⋀^Fin k]→L[ℝ] ℝ from σ (p, y)).compContinuousLinearMap
        (tangentCoordChange (I.prod J) (x₀, y₀) (p, y) (p, y)) := by
    rw [formInChartB, hsymm]
    rfl
  ext v
  rw [hc]
  exact congrArg (show (E × EN) [⋀^Fin k]→L[ℝ] ℝ from σ (p, y))
    (funext fun i => (hm _).trans (ht (v i)).symm)

variable [I.Boundaryless]

/-- The slices of a smooth form, read in a chart, form a smooth family. -/
theorem contMDiffOn_formInChartB_slice (hσ : IsSmoothForm (I.prod J) σ) (x₀ : M) :
    ContMDiffOn (𝓘(ℝ, E).prod J) 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ) ∞
      (fun q : E × N => formInChartB I x₀ (pullback I (I.prod J) (fun x => (x, q.2)) σ) q.1)
      ((extChartAt I x₀).target ×ˢ univ) := by
  intro q hq
  set y₀ : N := q.2
  have hopen : IsOpen ((extChartAt I x₀).target ×ˢ (chartAt HN y₀).source) :=
    (isOpen_extChartAt_target x₀).prod (chartAt HN y₀).open_source
  refine ContMDiffAt.contMDiffWithinAt (ContMDiffOn.contMDiffAt
    (s := (extChartAt I x₀).target ×ˢ (chartAt HN y₀).source) ?_
    (hopen.mem_nhds ⟨hq.1, mem_chart_source HN y₀⟩))
  have hψ : ContMDiffOn (𝓘(ℝ, E).prod J) 𝓘(ℝ, E × EN) ∞
      (fun r : E × N => (r.1, extChartAt J y₀ r.2))
      ((extChartAt I x₀).target ×ˢ (chartAt HN y₀).source) :=
    contMDiff_fst.contMDiffOn.prodMk_space
      (contMDiffOn_extChartAt.comp contMDiff_snd.contMDiffOn fun r hr => hr.2)
  have h : ContDiffOn ℝ ∞ (formInChartB (I.prod J) (x₀, y₀) σ)
      ((extChartAt I x₀).target ×ˢ (extChartAt J y₀).target) := by
    have h := hσ (x₀, y₀)
    rwa [extChartAt_prod, PartialEquiv.prod_target] at h
  set Φ : ((E × EN) [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] E [⋀^Fin k]→L[ℝ] ℝ :=
    ContinuousAlternatingMap.compContinuousLinearMapCLM (ContinuousLinearMap.inl ℝ E EN)
  have hF : ContMDiffOn 𝓘(ℝ, E × EN) 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ) ∞
      (Φ ∘ formInChartB (I.prod J) (x₀, y₀) σ)
      ((extChartAt I x₀).target ×ˢ (extChartAt J y₀).target) :=
    contMDiffOn_iff_contDiffOn.2 (Φ.contDiff.comp_contDiffOn h)
  refine (hF.comp hψ fun r hr => ⟨hr.1, (extChartAt J y₀).map_source ?_⟩).congr fun r hr => ?_
  · rw [extChartAt_source]
    exact hr.2
  · exact formInChartB_slice σ x₀ y₀ hr.1 (by rw [extChartAt_source]; exact hr.2)

/-- The slices of a smooth form at a point depend continuously on the slice. -/
theorem continuous_slice (hσ : IsSmoothForm (I.prod J) σ) (x : M) :
    Continuous fun y : N =>
      (show E [⋀^Fin k]→L[ℝ] ℝ from pullback I (I.prod J) (fun x => (x, y)) σ x) := by
  have h := (contMDiffOn_formInChartB_slice hσ x).continuousOn.comp_continuous
    (Continuous.prodMk_right (extChartAt I x x)) fun y => ⟨mem_extChartAt_target x, mem_univ y⟩
  refine h.congr fun y => ?_
  ext v
  exact formInChart_self (I := I) x _ v

variable [FiniteDimensional ℝ E] [CompactSpace N] [MeasurableSpace N] [OpensMeasurableSpace N]
  {μ : Measure N}
  [IsFiniteMeasure μ] {w : N → ℝ}

omit [FiniteDimensional ℝ E] in
/-- The value of the integral of the slices of a smooth form. -/
theorem sliceIntegral_apply (hσ : IsSmoothForm (I.prod J) σ) (hw : Continuous w) (x : M)
    (v : Fin k → TangentSpace I x) :
    sliceIntegral I J μ w σ x v =
      ∫ y, w y • pullback I (I.prod J) (fun x => (x, y)) σ x v ∂μ :=
  ((ContinuousAlternatingMap.apply ℝ E ℝ (show Fin k → E from v)).integral_comp_comm
    ((hw.smul (continuous_slice hσ x)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))).symm

omit [FiniteDimensional ℝ E] in
/-- The integral of the slices read in a chart is the integral of the slices read in it. -/
theorem formInChartB_sliceIntegral (hσ : IsSmoothForm (I.prod J) σ) (hw : Continuous w) (x₀ : M)
    {z : E} (hz : z ∈ (extChartAt I x₀).target) :
    formInChartB I x₀ (sliceIntegral I J μ w σ) z =
      ∫ y, w y • formInChartB I x₀ (pullback I (I.prod J) (fun x => (x, y)) σ) z ∂μ := by
  ext v
  have hc : Continuous fun y : N =>
      formInChartB I x₀ (pullback I (I.prod J) (fun x => (x, y)) σ) z :=
    (contMDiffOn_formInChartB_slice hσ x₀).continuousOn.comp_continuous
      (Continuous.prodMk_right z) fun y => ⟨hz, mem_univ y⟩
  refine (sliceIntegral_apply hσ hw _ _).trans ?_
  exact (ContinuousAlternatingMap.apply ℝ E ℝ v).integral_comp_comm
    ((hw.smul hc).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

/-- The integral of the slices of a smooth form is smooth. -/
theorem isSmoothForm_sliceIntegral (hσ : IsSmoothForm (I.prod J) σ) (hw : Continuous w) :
    IsSmoothForm I (sliceIntegral I J μ w σ) := fun x₀ =>
  (ParametricManifoldIntegral.contDiffOn_integral (isOpen_extChartAt_target x₀) hw
    (contMDiffOn_formInChartB_slice hσ x₀)).congr fun _ hz =>
      formInChartB_sliceIntegral hσ hw x₀ hz

/-- **The exterior derivative commutes with the integral of the slices.** -/
theorem extDeriv_sliceIntegral (hσ : IsSmoothForm (I.prod J) σ)
    (hdσ : IsSmoothForm (I.prod J) (extDeriv (I.prod J) σ)) (hw : Continuous w) :
    extDeriv I (sliceIntegral I J μ w σ) = sliceIntegral I J μ w (extDeriv (I.prod J) σ) := by
  funext x
  ext v
  refine Eq.trans ?_ (sliceIntegral_apply hdσ hw x v).symm
  revert v
  show ∀ v : Fin (k + 1) → E, _
  intro v
  set z₀ : E := extChartAt I x x
  set U : Set E := (extChartAt I x).target
  have hUo : IsOpen U := isOpen_extChartAt_target x
  have hz : z₀ ∈ U := mem_extChartAt_target x
  set F : E × N → E [⋀^Fin k]→L[ℝ] ℝ := fun q =>
    formInChartB I x (pullback I (I.prod J) (fun x => (x, q.2)) σ) q.1
  have hF := contMDiffOn_formInChartB_slice hσ x
  have hd := ParametricManifoldIntegral.hasFDerivAt_integral (μ := μ) (f := F) hUo hw hF hz
  have heq : formInChartB I x (sliceIntegral I J μ w σ) =ᶠ[𝓝 z₀]
      fun z => ∫ y, w y • F (z, y) ∂μ :=
    Filter.eventually_of_mem (hUo.mem_nhds hz) fun z hz => formInChartB_sliceIntegral hσ hw x hz
  set Λ : (E →L[ℝ] E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ :=
    (ContinuousAlternatingMap.apply ℝ E ℝ v).comp
      (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℝ)
  have hD : Continuous fun y : N => fderiv ℝ (fun z => F (z, y)) z₀ :=
    (ParametricManifoldIntegral.contMDiffOn_fderiv hUo hF).continuousOn.comp_continuous
      (Continuous.prodMk_right z₀) fun y => ⟨hz, mem_univ y⟩
  show extDerivWithin (formInChartB I x (sliceIntegral I J μ w σ)) (range I) z₀ v = _
  rw [ModelWithCorners.Boundaryless.range_eq_univ, extDerivWithin_univ, heq.extDeriv_eq]
  show Λ (fderiv ℝ (fun z => ∫ y, w y • F (z, y) ∂μ) z₀) = _
  have hint : Integrable (fun y => w y • fderiv ℝ (fun z => F (z, y)) z₀) μ :=
    (hw.smul hD).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [hd.fderiv, ← Λ.integral_comp_comm hint]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  refine (map_smul Λ (w y) _).trans (congrArg (w y • ·) ?_)
  have hsl : ContMDiff I (I.prod J) ∞ fun x : M => (x, y) := contMDiff_id.prodMk contMDiff_const
  rw [← extDeriv_pullback hσ hsl]
  show _root_.extDeriv (fun z => F (z, y)) z₀ v = extDerivWithin _ (range I) z₀ v
  rw [ModelWithCorners.Boundaryless.range_eq_univ, extDerivWithin_univ]

end Manifold
