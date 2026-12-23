/-
Lebesgue norms of functions with support in a chart, on the manifold and in the chart.
-/
import Canon.Lemmas.Manifold.Divergence.Frame
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# Lebesgue norms in a chart

For the volume of a smooth frame, a function that vanishes outside a compact set in the domain of a
chart has, for every finite exponent, norm comparable with that of its reading in the chart for
Lebesgue measure: the density is bounded above and below on the compact set.

## Main definition

* `Manifold.SobolevEmbedding.chartExtend I x₀ q`: the reading of `q`, extended by zero.

## Main result

* `Manifold.SobolevEmbedding.exists_eLpNorm_chartExtend`: the comparison.
-/

open MeasureTheory Set Module Function
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

namespace Manifold.SobolevEmbedding

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {V : Type*} [NormedAddCommGroup V]

/-- The function `q` read in the preferred chart at `x₀` and extended by zero to the model
space. -/
def chartExtend (x₀ : M) (q : M → V) : E → V :=
  (extChartAt I x₀).target.indicator (q ∘ (extChartAt I x₀).symm)

variable {I}

/-- On the image of the chart the extension is the function read in the chart. -/
theorem chartExtend_apply (x₀ : M) (q : M → V) {y : E} (hy : y ∈ (extChartAt I x₀).target) :
    chartExtend I x₀ q y = q ((extChartAt I x₀).symm y) :=
  indicator_of_mem hy _

/-- The extension vanishes outside the image of a set outside which the function vanishes. -/
theorem chartExtend_eq_zero (x₀ : M) {q : M → V} {S : Set M} (hq : ∀ x ∉ S, q x = 0) {y : E}
    (hy : y ∉ extChartAt I x₀ '' S) : chartExtend I x₀ q y = 0 := by
  by_cases hyT : y ∈ (extChartAt I x₀).target
  · rw [chartExtend_apply x₀ q hyT, hq]
    exact fun hS => hy ⟨_, hS, (extChartAt I x₀).right_inv hyT⟩
  · exact indicator_of_notMem hyT _

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}

/-- For a compact set `S` in the domain of a chart and a finite exponent, the extension in the
chart of a function that vanishes outside `S` is strongly measurable if the function is, and
the two norms are bounded by a multiple of one another. -/
theorem exists_eLpNorm_chartExtend (he : IsLocalFrameOn I E ∞ e univ) (x₀ : M) {S : Set M}
    (hS : IsCompact S) (hsub : S ⊆ (chartAt H x₀).source) {p : ℝ≥0∞} (hp : p ≠ ⊤) :
    ∃ C : ℝ≥0, ∀ q : M → V, AEStronglyMeasurable q (frameVolume e) → (∀ x ∉ S, q x = 0) →
      AEStronglyMeasurable (chartExtend I x₀ q) (finBasis ℝ E).addHaar ∧
      eLpNorm (chartExtend I x₀ q) p (finBasis ℝ E).addHaar ≤
        C * eLpNorm q p (frameVolume e) ∧
      eLpNorm q p (frameVolume e) ≤
        C * eLpNorm (chartExtend I x₀ q) p (finBasis ℝ E).addHaar := by
  set μ := (finBasis ℝ E).addHaar
  set T := (extChartAt I x₀).target
  set ρ := chartDensity e x₀
  have hTm : MeasurableSet T := measurableSet_extChartAt_target I x₀
  have hsub' : S ⊆ (extChartAt I x₀).source := by rwa [extChartAt_source]
  set K := extChartAt I x₀ '' S
  have hK : IsCompact K := hS.image_of_continuousOn ((continuousOn_extChartAt x₀).mono hsub')
  have hKT : K ⊆ T := by
    rintro _ ⟨x, hx, rfl⟩
    exact (extChartAt I x₀).map_source (hsub' hx)
  have hρc : ContinuousOn (fun y => (ρ y).toReal) K :=
    (contDiffOn_toReal_chartDensity he x₀).continuousOn.mono hKT
  -- bounds of the density on the compact set
  obtain ⟨m, hm, hmρ⟩ : ∃ m : ℝ, 0 < m ∧ ∀ y ∈ K, m ≤ (ρ y).toReal :=
    hK.exists_forall_le' hρc fun y hy => toReal_chartDensity_pos he x₀ (hKT hy)
  obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn hρc
  have hρR : ∀ y ∈ K, ρ y ≤ ENNReal.ofReal R := fun y hy =>
    ENNReal.le_ofReal_iff_toReal_le (chartDensity_ne_top he x₀ (hKT hy))
      ((norm_nonneg _).trans (hR y hy)) |>.2 ((le_abs_self _).trans (hR y hy))
  have hρm : ∀ y ∈ K, ENNReal.ofReal m ≤ ρ y := fun y hy =>
    (ENNReal.ofReal_le_iff_le_toReal (chartDensity_ne_top he x₀ (hKT hy))).2 (hmρ y hy)
  set ν := (μ.restrict T).withDensity ρ
  have hmap : chartVolume e x₀ = Measure.map (extChartAt I x₀).symm ν := rfl
  have hνK : ν.restrict K = (μ.restrict K).withDensity ρ := by
    rw [restrict_withDensity hK.measurableSet, Measure.restrict_restrict hK.measurableSet,
      inter_eq_left.2 hKT]
  have hle1 : ν.restrict K ≤ ENNReal.ofReal R • μ.restrict K := by
    rw [hνK, ← withDensity_const]
    exact withDensity_mono ((ae_restrict_iff' hK.measurableSet).2 (ae_of_all _ hρR))
  have hle2' : ENNReal.ofReal m • μ.restrict K ≤ ν.restrict K := by
    rw [hνK, ← withDensity_const]
    exact withDensity_mono ((ae_restrict_iff' hK.measurableSet).2 (ae_of_all _ hρm))
  have hm0 : ENNReal.ofReal m ≠ 0 := (ENNReal.ofReal_pos.2 hm).ne'
  have hle2 : μ.restrict K ≤ (ENNReal.ofReal m)⁻¹ • ν.restrict K := by
    calc μ.restrict K = (ENNReal.ofReal m)⁻¹ • ENNReal.ofReal m • μ.restrict K := by
          rw [smul_smul, ENNReal.inv_mul_cancel hm0 ENNReal.ofReal_ne_top, one_smul]
      _ ≤ _ := Measure.le_iff.2 fun s _ => by
          simp only [Measure.smul_apply, smul_eq_mul]
          exact mul_le_mul' le_rfl (by simpa using Measure.le_iff'.1 hle2' s)
  have hc : ∀ {c : ℝ≥0∞}, c ≠ ⊤ → c ^ (1 / p).toReal ≠ ⊤ := fun h =>
    ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg h
  refine ⟨max ((ENNReal.ofReal m)⁻¹ ^ (1 / p).toReal).toNNReal
    (ENNReal.ofReal R ^ (1 / p).toReal).toNNReal, fun q hq hq0 => ?_⟩
  have hsymm : AEMeasurable (extChartAt I x₀).symm ν := aemeasurable_extChartAt_symm x₀ _ _
  have hqc : AEStronglyMeasurable q (Measure.map (extChartAt I x₀).symm ν) := by
    rw [← hmap, ← frameVolume_restrict_chartAt_source e x₀]
    exact hq.restrict
  have hcomp : AEStronglyMeasurable (q ∘ (extChartAt I x₀).symm) ν :=
    hqc.comp_aemeasurable hsymm
  set Q := chartExtend I x₀ q
  have hQ0 : ∀ y ∉ K, Q y = 0 := fun y hy => chartExtend_eq_zero x₀ hq0 hy
  have hQν : Q =ᵐ[ν] q ∘ (extChartAt I x₀).symm := by
    refine (withDensity_absolutelyContinuous _ _).ae_le ?_
    filter_upwards [ae_restrict_mem hTm] with y hy using chartExtend_apply x₀ q hy
  have hQsupp : support Q ⊆ K := fun y hy => by_contra fun h => hy (hQ0 y h)
  have hQK : AEStronglyMeasurable Q (μ.restrict K) := by
    have h : AEStronglyMeasurable Q (ν.restrict K) := (hcomp.congr hQν.symm).restrict
    exact h.mono_ac
      ((Measure.absolutelyContinuous_of_le hle2).trans Measure.smul_absolutelyContinuous)
  have hind : K.indicator Q = Q := indicator_eq_self.2 hQsupp
  have hnorm : eLpNorm q p (frameVolume e) = eLpNorm Q p (ν.restrict K) := by
    rw [eLpNorm_restrict_eq_of_support_subset hQsupp, eLpNorm_congr_ae hQν,
      ← eLpNorm_map_measure hqc hsymm, ← hmap, ← frameVolume_restrict_chartAt_source e x₀,
      eLpNorm_restrict_eq_of_support_subset fun x hx => hsub (by_contra fun h => hx (hq0 x h))]
  refine ⟨?_, ?_, ?_⟩
  · rw [← hind]
    exact (aestronglyMeasurable_indicator_iff hK.measurableSet).2 hQK
  · rw [hnorm, ← eLpNorm_restrict_eq_of_support_subset (μ := μ) hQsupp]
    refine (eLpNorm_mono_measure Q hle2).trans ?_
    rw [eLpNorm_smul_measure_of_ne_top hp, smul_eq_mul]
    refine mul_le_mul' ?_ le_rfl
    rw [← ENNReal.coe_toNNReal (hc (ENNReal.inv_ne_top.2 hm0))]
    exact ENNReal.coe_le_coe.2 (le_max_left _ _)
  · rw [hnorm, ← eLpNorm_restrict_eq_of_support_subset (μ := μ) hQsupp]
    refine (eLpNorm_mono_measure Q hle1).trans ?_
    rw [eLpNorm_smul_measure_of_ne_top hp, smul_eq_mul]
    refine mul_le_mul' ?_ le_rfl
    rw [← ENNReal.coe_toNNReal (hc (ENNReal.ofReal_ne_top (r := R)))]
    exact ENNReal.coe_le_coe.2 (le_max_right _ _)

end Manifold.SobolevEmbedding
