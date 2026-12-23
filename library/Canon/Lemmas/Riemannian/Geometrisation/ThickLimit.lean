/-
The limit at almost hyperbolic base points.
-/
import Canon.Lemmas.Riemannian.Geometrisation.AlmostGeometric
import Canon.Lemmas.Riemannian.Geometrisation.HyperbolicCharts
import Canon.Lemmas.Riemannian.Geometrisation.PointedLimitVolume
import Canon.Lemmas.Riemannian.Global.BallVolume
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The limit at almost hyperbolic base points

Let metrics `g n` on a closed connected three-manifold `M` have base points `x n` whose unit balls
have volume at least `θ > 0` and near which the curvature is almost `-1` at levels tending to
infinity, and volumes at most `V + 2/(n+1)`.

* `Geometrisation.HasAlmostIsometricEmbeddings`: compact parts of a manifold map by embeddings
  that are ever more isometric.
* `Geometrisation.exists_hyperbolic_limit`: a subsequence has a complete connected hyperbolic
  limit of volume at most `V`, whose compact parts embed almost isometrically in `M`; if it is
  compact, `M` is hyperbolic.
* `Geometrisation.exists_hasConstantCurvature_or_volume_lt`: the thick alternative, given the
  metric of volume less than `V` for a limit that is not compact.
-/

open Bundle Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

set_option maxSynthPendingDepth 3

namespace Geometrisation

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M]
  [BorelSpace M]

/-- Each compact subset of `(H, gH)` has maps into `M` that are eventually smooth open embeddings
of a neighbourhood, pull `g i` back to forms that are uniformly close to `gH` there and converge to
it with all derivatives, and keep it at bounded distance from the base points. -/
def HasAlmostIsometricEmbeddings {H : Type*} [TopologicalSpace H]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) H] [IsManifold (𝓡 3) ∞ H]
    (gH : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : H => TangentSpace (𝓡 3) x))
    (g : ℕ → ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x)) (x : ℕ → M) : Prop :=
  ∀ K : Set H, IsCompact K → ∃ (F : ℕ → H → M) (U : Set H), IsOpen U ∧ K ⊆ U ∧
    (∀ᶠ i in atTop, ∃ Φ : OpenPartialHomeomorph H M, ⇑Φ = F i ∧ Φ.source = U ∧
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ Φ Φ.source ∧ ContMDiffOn (𝓡 3) (𝓡 3) ∞ Φ.symm Φ.target) ∧
    (∀ ε > 0, ∀ᶠ i in atTop, ∀ y ∈ U, ∀ v : TangentSpace (𝓡 3) y,
      (g i).inner (F i y) (mfderiv (𝓡 3) (𝓡 3) (F i) y v) (mfderiv (𝓡 3) (𝓡 3) (F i) y v) ∈
        Icc ((1 - ε) * gH.inner y v v) ((1 + ε) * gH.inner y v v)) ∧
    (∀ c ∈ IsManifold.maximalAtlas (𝓡 3) ∞ H, ∀ z ∈ c.target, c.symm z ∈ U →
      SmoothConvergence.TendstoNear atTop
        (fun i => chartMetric (Riemannian.comapForm (F i) (g i)) c) (chartMetric gH.inner c) z) ∧
    ∃ R, ∀ᶠ i in atTop, ∀ y ∈ U, F i y ∈ Riemannian.ball (g i) (x i) R

/-- **The limit at almost hyperbolic base points.** -/
theorem exists_hyperbolic_limit
    (g : ℕ → ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x))
    (x : ℕ → M) {V : ℝ} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hvol : ∀ n, (Riemannian.volumeMeasure (g n)).real univ ≤ V + 2 / (n + 1))
    (hhyp : ∀ n, IsHyperbolicNear (g n) (φ n) (x n))
    {θ : ℝ} (hθ : 0 < θ)
    (hball : ∀ n, θ ≤ (Riemannian.volumeMeasure (g n)).real (Riemannian.ball (g n) (x n) 1)) :
    ∃ (H : Type) (_ : TopologicalSpace H) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) H)
      (_ : IsManifold (𝓡 3) ∞ H)
      (_ : T2Space H) (_ : SecondCountableTopology H) (_ : ConnectedSpace H)
      (_ : MeasurableSpace H) (_ : BorelSpace H) (σ : ℕ → ℕ)
      (gH : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
        (fun x : H => TangentSpace (𝓡 3) x)),
      StrictMono σ ∧ Riemannian.IsComplete gH ∧ Riemannian.HasConstantCurvature gH (-1) ∧
      Riemannian.volumeMeasure gH univ ≤ ENNReal.ofReal V ∧
      (CompactSpace H → ∃ g' : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
        (fun p : M => TangentSpace (𝓡 3) p), Riemannian.HasConstantCurvature g' (-1)) ∧
      HasAlmostIsometricEmbeddings gH (fun i => g (σ i)) (fun i => x (σ i)) := by
  obtain ⟨χ, ρ, hχ, hρ, hcentre, hlow, hbound⟩ :=
    exists_uniformCharts_of_isHyperbolicNear g x hφ hθ hball hhyp
  obtain ⟨κ, _, H, _, _, _, _, _, _, σ, gH, p, e, ψ, hσ, hgH, hlim⟩ :=
    Riemannian.exists_isChartPointedLimit g x hχ hρ hcentre hlow hbound
  let _ : MeasurableSpace H := borel H
  have : BorelSpace H := ⟨rfl⟩
  have hsmall : ∀ (c : ℝ) {ε : ℝ}, 0 < ε → ∀ᶠ n : ℕ in atTop, c / ((n : ℝ) + 1) < ε := fun c ε hε =>
    (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      ).eventually (gt_mem_nhds hε)
  have hK : Riemannian.HasConstantCurvature gH (-1) := by
    refine hlim.hasConstantCurvature fun R ε hε => ?_
    have h1 : ∀ᶠ n : ℕ in atTop, R ≤ (n : ℝ) + 1 :=
      (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop R)).mono fun n hn => by
        linarith
    filter_upwards [(hφ.comp hσ).tendsto_atTop.eventually (h1.and (hsmall 1 hε))]
      with i hi y hy c hc hyc u v huv
    obtain ⟨hl, hu⟩ := (hhyp (σ i)).1 y (lt_of_lt_of_le hy (ENNReal.ofReal_le_ofReal hi.1)) c hc
      hyc u v huv
    have h2 : (1 : ℝ) / ((φ (σ i) : ℕ) + 1) < ε := hi.2
    rw [abs_lt]
    constructor <;> linarith
  refine ⟨H, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, σ, gH, hσ, hgH, hK, ?_,
    fun _ => hlim.exists_hasConstantCurvature hK, fun K hK' => ?_⟩
  · refine hlim.volumeMeasure_univ_le fun ε hε => ?_
    filter_upwards [hσ.tendsto_atTop.eventually (hsmall 2 hε)] with i hi
    have := Riemannian.isFiniteMeasure_volumeMeasure (g (σ i))
    rw [← ofReal_measureReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal ((hvol (σ i)).trans (by linarith))
  · obtain ⟨F, U, hU, hKU, hΦ, hiso, hconv, -, hR⟩ := hlim.exists_embeddings hK'
    exact ⟨F, U, hU, hKU, hΦ, hiso, hconv, hR⟩

/-- **The thick alternative.** If every limit that is not compact gives a metric with `R ≥ -6` of
volume less than `V`, then `M` is hyperbolic or has such a metric. -/
theorem exists_hasConstantCurvature_or_volume_lt
    (g : ℕ → ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x))
    (x : ℕ → M) {V : ℝ} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hvol : ∀ n, (Riemannian.volumeMeasure (g n)).real univ ≤ V + 2 / (n + 1))
    (hhyp : ∀ n, IsHyperbolicNear (g n) (φ n) (x n))
    {θ : ℝ} (hθ : 0 < θ)
    (hball : ∀ n, θ ≤ (Riemannian.volumeMeasure (g n)).real (Riemannian.ball (g n) (x n) 1))
    (hcusp : ∀ (H : Type) [TopologicalSpace H] [T2Space H] [SecondCountableTopology H]
      [ConnectedSpace H] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) H] [IsManifold (𝓡 3) ∞ H]
      [MeasurableSpace H] [BorelSpace H]
      (gH : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
        (fun x : H => TangentSpace (𝓡 3) x)) (σ : ℕ → ℕ), StrictMono σ →
      Riemannian.IsComplete gH → Riemannian.HasConstantCurvature gH (-1) → ¬ CompactSpace H →
      Riemannian.volumeMeasure gH univ ≤ ENNReal.ofReal V →
      HasAlmostIsometricEmbeddings gH (fun i => g (σ i)) (fun i => x (σ i)) →
      ∃ g' : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
        (fun p : M => TangentSpace (𝓡 3) p), (∀ y, -6 ≤ Riemannian.Global.scal g' y) ∧
          (Riemannian.volumeMeasure g').real univ < V) :
    (∃ g' : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun p : M => TangentSpace (𝓡 3) p), Riemannian.HasConstantCurvature g' (-1)) ∨
    ∃ g' : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun p : M => TangentSpace (𝓡 3) p), (∀ y, -6 ≤ Riemannian.Global.scal g' y) ∧
        (Riemannian.volumeMeasure g').real univ < V := by
  obtain ⟨H, _, _, _, _, _, _, _, _, σ, gH, hσ, hgH, hK, hV, hcpt, hemb⟩ :=
    exists_hyperbolic_limit g x hφ hvol hhyp hθ hball
  by_cases hc : CompactSpace H
  · exact .inl (hcpt hc)
  exact .inr (hcusp H gH σ hσ hgH hK hc hV hemb)

end Geometrisation
