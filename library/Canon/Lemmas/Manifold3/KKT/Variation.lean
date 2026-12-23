/-
The variation of the series of the slices of a family of propagators.
-/
import Canon.Lemmas.Jacobi.PropagatorSeries
import Canon.Lemmas.Manifold3.KKT.Anomaly.AnomalySeries
import Canon.Lemmas.Manifold3.KKT.Assembly
import Canon.Lemmas.Manifold3.KKT.Families.OfPropagator

/-!
# The variation of the series along a family

A family of propagators between two propagators moves the logarithm of the series by the integral
in time of the connected graphs weighted by a rate, the value of the data on the diagonal.  A rate
that is a multiple of the coefficients of the anomaly moves it by that multiple of the anomaly,
and the rate zero leaves it unchanged.

## Main definitions

* `Manifold3.KKT.rateSeries`: connected graphs weighted by a rate.
* `Manifold3.KKT.HasLogVariation`: the variation formula between two forms.

## Main results

* `Manifold3.KKT.isIntegralOverConfigurations_congr`
* `Manifold3.KKT.log_eq_of_hasLogVariation`
* `Manifold3.KKT.log_eq_of_isPrimitive`

This file contains lemmas and auxiliary definitions only.
-/

open Set MeasureTheory
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.KKT

open Manifold Jacobi Jacobi.Diagram

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]

/-- The connected graphs without loop, weighted by `c`, divided by the numbers of namings. -/
def rateSeries (c : ∀ n, Diagram (Fin (2 * n)) Empty → ℝ) : Space.Completed ℝ :=
  ⟨PowerSeries.mk fun n => gradedPart n (connectedGraphs (2 * n)) (c n), fun n => by
    rw [PowerSeries.coeff_mk]
    exact gradedPart_mem n _ _⟩

/-- A rate that is a multiple of the coefficients of the anomaly gives that multiple of the
anomaly. -/
theorem rateSeries_eq_smul {c : ∀ n, Diagram (Fin (2 * n)) Empty → ℝ} {s : ℝ}
    (h : ∀ n, ∀ D ∈ connectedGraphs (2 * n), c n D = s * graphCoefficient D) :
    rateSeries c = s • anomalySeries := by
  refine GradedCompletion.ext fun n => ?_
  rw [map_smul, component_anomalySeries]
  simp only [rateSeries, GradedCompletion.component_apply, PowerSeries.coeff_mk, gradedPart]
  rw [smul_comm s, Finset.smul_sum (r := s)]
  refine congrArg _ (Finset.sum_congr rfl fun D hD => ?_)
  rw [h n D hD, mul_smul]

/-- The logarithm of the series moves from `η` to `η'` by the time integral of the connected
graphs weighted by `c`. -/
def HasLogVariation (o : Manifold.Orientation (𝓡 3) M)
    (η η' : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ)
    (c : ℝ → ∀ n, Diagram (Fin (2 * n)) Empty → ℝ) : Prop :=
  ∀ Z Z', Space.IsConfigurationSeries o η Z → Space.IsConfigurationSeries o η' Z' →
    ∀ (φ : Module.Dual ℝ (Space ℝ Empty)) (d : ℕ),
      φ (GradedCompletion.component (Space.degreePart ℝ) d (GradedCompletion.log Z')) -
          φ (GradedCompletion.component (Space.degreePart ℝ) d (GradedCompletion.log Z)) =
        ∫ t in (0 : ℝ)..1, φ (GradedCompletion.component (Space.degreePart ℝ) d (rateSeries (c t)))

variable {o : Manifold.Orientation (𝓡 3) M}
  {η η' : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ}
  {Z Z' : Space.Completed ℝ}

/-- The density of a graph without loop reads the form at distinct points only. -/
theorem isIntegralOverConfigurations_congr {m : ℕ} {D : Diagram (Fin m) Empty}
    (hD : D.HasNoLoop) (h : ∀ x y : M, x ≠ y → η (x, y) = η' (x, y)) {s : ℝ}
    (hs : IsIntegralOverConfigurations o (D.configurationDensity η) s) :
    IsIntegralOverConfigurations o (D.configurationDensity η') s := by
  intro ρ hρ
  obtain ⟨hint, hsum⟩ := hs ρ hρ
  have heq : ∀ c : Fin m → M, EqOn
      (weightedIntegrand o (D.configurationDensity η) (fun a b => ρ a b) c)
      (weightedIntegrand o (D.configurationDensity η') (fun a b => ρ a b) c)
      (configurationChartDomain c) := fun c y hy => by
    simp only [weightedIntegrand, configurationDensity, edgeWedge]
    refine congrArg _ (congrArg _ (Finset.sum_congr rfl fun σ _ => congrArg _
      (Finset.prod_congr rfl fun a _ => ?_)))
    rw [h _ _ fun he => PointClusters.slot_ends_ne hD a (hy.2 he)]
  refine ⟨fun c => (hint c).congr_fun (heq c)
    (ConfigurationPartition.isOpen_configurationChartDomain c).measurableSet, ?_⟩
  rw [← hsum]
  exact finsum_congr fun c => setIntegral_congr_fun
    (ConfigurationPartition.isOpen_configurationChartDomain c).measurableSet (heq c).symm

/-- **A rate proportional to the anomaly** moves the logarithm by a multiple of the anomaly. -/
theorem log_eq_of_hasLogVariation {c : ℝ → ∀ n, Diagram (Fin (2 * n)) Empty → ℝ}
    (hvar : HasLogVariation o η η' c) {rate : ℝ → ℝ}
    (hc : ∀ t n, ∀ D ∈ connectedGraphs (2 * n), c t n D = rate t * graphCoefficient D)
    (hZ : Space.IsConfigurationSeries o η Z) (hZ' : Space.IsConfigurationSeries o η' Z') :
    GradedCompletion.log Z' =
      (∫ t in (0 : ℝ)..1, rate t) • anomalySeries + GradedCompletion.log Z := by
  refine GradedCompletion.ext fun d => ?_
  rw [← sub_eq_zero]
  refine (Module.forall_dual_apply_eq_zero_iff ℝ _).1 fun φ => ?_
  have h := hvar Z Z' hZ hZ' φ d
  simp only [rateSeries_eq_smul (hc _), map_smul, smul_eq_mul,
    intervalIntegral.integral_mul_const] at h
  rw [map_sub, map_add, map_add, map_smul, map_smul, smul_eq_mul, ← h]
  ring

/-- **The rate zero** leaves the logarithm unchanged. -/
theorem log_eq_of_hasLogVariation_zero {c : ℝ → ∀ n, Diagram (Fin (2 * n)) Empty → ℝ}
    (hvar : HasLogVariation o η η' c)
    (hc : ∀ t n, ∀ D ∈ connectedGraphs (2 * n), c t n D = 0)
    (hZ : Space.IsConfigurationSeries o η Z) (hZ' : Space.IsConfigurationSeries o η' Z') :
    GradedCompletion.log Z' = GradedCompletion.log Z := by
  have h := log_eq_of_hasLogVariation hvar (rate := fun _ => 0)
    (fun t n D hD => by simp [hc t n D hD]) hZ hZ'
  simpa using h

/-- Two propagators of one framing whose difference has a primitive have one logarithm, if the
family interpolating with it varies with the rate zero. -/
theorem log_eq_of_isPrimitive {e : EuclideanSpace ℝ (Fin 3) → M} {r : ℝ}
    {τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
    {μ : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 1]→L[ℝ] ℝ}
    {c : ℝ → ∀ n, Diagram (Fin (2 * n)) Empty → ℝ}
    (hη : IsPropagator o e r τ η) (hη' : IsPropagator o e r τ η')
    (hμ : IsPrimitive e r η η' μ)
    (hvar : ∀ Ω, IsFamily o e r τ directionForm Ω →
      (∀ x y : M, x ≠ y → slice Ω 0 (x, y) = η (x, y)) →
      (∀ x y : M, x ≠ y → slice Ω 1 (x, y) = η' (x, y)) → HasLogVariation o η η' c)
    (hc : ∀ t n, ∀ D ∈ connectedGraphs (2 * n), c t n D = 0)
    (hZ : Space.IsConfigurationSeries o η Z) (hZ' : Space.IsConfigurationSeries o η' Z') :
    GradedCompletion.log Z' = GradedCompletion.log Z :=
  log_eq_of_hasLogVariation_zero
    (hvar _ (isFamily_interpolation hη hη' hμ)
      (fun x y _ => congrFun slice_interpolation_zero (x, y))
      fun x y _ => congrFun slice_interpolation_one (x, y)) hc hZ hZ'

end Manifold3.KKT

end
