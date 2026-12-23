/-
Orientation by a volume form, and the integral of a volume form through a parametrization.
-/
import Canon.Manifold.Integral
import Canon.Lemmas.Manifold.Integral.Properties
import Canon.Lemmas.Manifold.Orientation.OfForm
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Volume forms

A real differential form of top degree on a manifold which is continuous in charts and vanishes
nowhere is a volume form: it defines an orientation (`Manifold.Orientation.ofForm`), for which
its integral is the integral of a density.

## Main results

* `Manifold.frameSign_ofForm_mul`: for the orientation of a volume form, the sign of a family of
  tangent vectors times the value of the form on it is the absolute value of this value.
* `Manifold.addHaar_target_diff_preimage_eq_zero`: a criterion for a parametrization to cover
  almost all of every chart: the points which it misses lie in countably many differentiable
  images of sets of measure zero.
* `Manifold.integral_ofForm_eq_setIntegral`: on a compact manifold, the integral of a volume form
  for its own orientation is the integral of the absolute value of its coefficient in any
  parametrization of almost all of the manifold.
-/

open scoped Manifold ContDiff Topology
open Module MeasureTheory Set Function

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- A nonzero alternating map of degree `k` stays nonzero when its arguments are indexed by
`Fin (finrank ℝ E)`, for `k = finrank ℝ E`. -/
theorem domDomCongr_ne_zero {k : ℕ} (h : k = finrank ℝ E) {x : M}
    {a : TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ} (ha : a ≠ 0) :
    a.toAlternatingMap.domDomCongr (finCongr h) ≠ 0 := by
  intro h0
  apply ha
  ext v
  have h1 := congrArg (fun f : TangentSpace I x [⋀^Fin (finrank ℝ E)]→ₗ[ℝ] ℝ =>
    f (fun i => v ((finCongr h).symm i))) h0
  simpa [AlternatingMap.domDomCongr_apply, Function.comp_def] using h1

/-- The orientation of a manifold defined by a volume form: a real form `α` of top degree which
is continuous in charts and vanishes nowhere.  A basis of a tangent space defines this
orientation exactly when `α` is positive on it. -/
def Orientation.ofForm {k : ℕ} (h : k = finrank ℝ E)
    (α : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) (hα : ContinuousInCharts I α)
    (h0 : ∀ x, α x ≠ 0) : Orientation I M where
  toFun x := rayOfNeZero ℝ ((α x).toAlternatingMap.domDomCongr (finCongr h))
    (domDomCongr_ne_zero I h (h0 x))
  locally_const := eventually_map_tangentCoordChange_rayOfNeZero
    (fun x => (α x).toAlternatingMap.domDomCongr (finCongr h))
    (fun x => domDomCongr_ne_zero I h (h0 x))
    (fun x₀ v => ((hα x₀ (fun i => v (finCongr h i))).continuousAt
      (extChartAt_source_mem_nhds x₀) :))

/-- For the orientation defined by a volume form `α` on a manifold of positive dimension, the
sign of a family of tangent vectors times the value of `α` on the family is the absolute value
of this value. -/
theorem frameSign_ofForm_mul {k : ℕ} (h : k = finrank ℝ E) (hE : 0 < finrank ℝ E)
    (α : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) (hα : ContinuousInCharts I α)
    (h0 : ∀ x, α x ≠ 0) (x : M) (v : Fin (finrank ℝ E) → TangentSpace I x) :
    frameSign ((Orientation.ofForm I h α hα h0).toFun x) v * α x (fun i => v (Fin.cast h i)) =
      |α x (fun i => v (Fin.cast h i))| := by
  have hfin : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  exact @frameSign_mul_eq_abs (TangentSpace I x) _ _ hfin (finrank ℝ E) hE rfl
    ((Orientation.ofForm I h α hα h0).toFun x)
    ((α x).toAlternatingMap.domDomCongr (finCongr h))
    (fun b hb => ((b.orientation_eq_rayOfNeZero_iff _ (domDomCongr_ne_zero I h (h0 x))).1 hb).le)
    v

variable [MeasurableSpace E] [BorelSpace E]

/-- **A parametrization which covers almost everything.**  Let `g` be a map from the model
vector space to the manifold and `U` a set.  If the points of the manifold which are not in
`g '' U` lie in the union of countably many images `Φ i '' N i` of sets of measure zero under
maps which are differentiable on them, then in every chart the points not in `g '' U` form a set
of measure zero. -/
theorem addHaar_target_diff_preimage_eq_zero (μ : Measure E) [μ.IsAddHaarMeasure] {g : E → M}
    {U : Set E} {ι : Type*} [Countable ι] {Φ : ι → E → M} {N : ι → Set E}
    (hΦ : ∀ i, ∀ z ∈ N i, MDifferentiableAt 𝓘(ℝ, E) I (Φ i) z) (hN : ∀ i, μ (N i) = 0)
    (hcover : (g '' U)ᶜ ⊆ ⋃ i, Φ i '' N i) (x : M) :
    μ ((extChartAt I x).target \ (extChartAt I x).symm ⁻¹' (g '' U)) = 0 := by
  refine measure_mono_null
    (t := ⋃ i, (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' (Φ i '' N i)) ?_
    (measure_iUnion_null_iff.2 fun i => ?_)
  · rintro y ⟨hy, hy'⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hcover hy')
    exact mem_iUnion.2 ⟨i, hy, hi⟩
  · rw [← image_extChartAt_comp I x]
    exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero μ
      (fun z hz => (hasFDerivAt_extChartAt_comp I (hΦ i z hz.1)
        hz.2).differentiableAt.differentiableWithinAt)
      (measure_mono_null inter_subset_left (hN i))

variable [T2Space M] [CompactSpace M]

/-- **The integral of a volume form through a parametrization.**  Let `α` be a volume form on a
compact manifold `M` of positive dimension, and let `g` be a map from the model vector space to
`M` which is differentiable and injective on a measurable set `U`, and such that in every chart
the points not in `g '' U` form a set of measure zero.  Then the integral of `α` over `M`, for
the orientation which `α` defines, is the integral over `U` of the absolute value of the
pull-back of `α` by `g` evaluated on a basis `b`, for the Lebesgue measure of `b`. -/
theorem integral_ofForm_eq_setIntegral {k : ℕ} (h : k = finrank ℝ E) (hE : 0 < finrank ℝ E)
    {α : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ} (hα : ContinuousInCharts I α)
    (h0 : ∀ x, α x ≠ 0) (b : Basis (Fin (finrank ℝ E)) ℝ E) {g : E → M} {U : Set E}
    (hU : MeasurableSet U) (hg : ∀ z ∈ U, MDifferentiableAt 𝓘(ℝ, E) I g z) (hinj : InjOn g U)
    (hnull : ∀ x : M,
      b.addHaar ((extChartAt I x).target \ (extChartAt I x).symm ⁻¹' (g '' U)) = 0) :
    integral I (Orientation.ofForm I h α hα h0) α =
      ∫ z in U, |α (g z) (fun i => mfderiv 𝓘(ℝ, E) I g z (b (Fin.cast h i)))| ∂b.addHaar := by
  have hsum : integral I (Orientation.ofForm I h α hα h0) α =
      chartSum I (Orientation.ofForm I h α hα h0) α h (finBasis ℝ E) (finBasis ℝ E).addHaar
        (fun c => ⇑((chartPartition I M).1.toPartitionOfUnity c)) id := by
    unfold integral
    rw [dif_pos h]
    rfl
  rw [hsum, chartSum_basis I _ α h b (finBasis ℝ E),
    chartSum_eq_setIntegral_of_parametrization I _ hα isClosed_closure.isCompact h b
      (chartPartition I M).1.toPartitionOfUnity id (chartPartition_isSubordinate I) hU hg hinj
      hnull]
  refine setIntegral_congr_fun hU fun z _ => ?_
  exact frameSign_ofForm_mul I h hE α hα h0 (g z) _

end Manifold

end
