/-
The part of the propagator between the pieces away from a seam point.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.CrossPullback

/-!
# The propagator between the pieces away from a seam point

The integral over the seam which gives the propagator between the pieces, with a weight `1 - w`
at the seam point, is continuous in coordinates of the two points wherever these differ from every
seam point near which `w` is not one, points of the boundary included.

## Main definitions

* `QuantisationTheory.BVBFV.CrossPropagator.crossRemainder`: the weighted integral.

## Main results

* `QuantisationTheory.BVBFV.CrossPropagator.continuousOn_crossRemainder`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Module Set Filter Function
open scoped Manifold ContDiff Topology
open _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.CrossPropagator

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P)
  {gf₁ : GaugeFixing P₁} {gf₂ : GaugeFixing P₂} (c₁ : ResidualBases gf₁) (c₂ : ResidualBases gf₂)

/-- **The propagator between the pieces off a weight `w`** at the seam point, in coordinates. -/
def crossRemainder (x₂ : P₂.M) (x₁ : P₁.M) (w : G.S → ℝ) (ξ : PointVector n × PointVector n) :
    (PointVector n × PointVector n) [⋀^Fin n]→L[ℝ] ℝ :=
  ∑ c ∈ seamCharts (n := n), ∫ z, (1 - w ((extChartAt (𝓡 n) c).symm z)) •
    seamDensity G.seamOrientation n (crossEdgesInChart G c₁ c₂ x₂ x₁ ξ) c z

/-- **It is continuous** where the points differ from the seam points with weight not one. -/
theorem continuousOn_crossRemainder {x₂ : P₂.M} {x₁ : P₁.M} {w : G.S → ℝ} (hw : Continuous w)
    {K₂ K₁ : Set (PointVector n)} (hK₂ : K₂ ⊆ (extChartAt (𝓡∂ (n + 1)) x₂).target)
    (hK₁ : K₁ ⊆ (extChartAt (𝓡∂ (n + 1)) x₁).target)
    (hsep₂ : ∀ s ∈ closure {s | w s ≠ 1}, ∀ u ∈ K₂,
      (extChartAt (𝓡∂ (n + 1)) x₂).symm u ≠ seamPointSnd G s)
    (hsep₁ : ∀ s ∈ closure {s | w s ≠ 1}, ∀ u ∈ K₁,
      (extChartAt (𝓡∂ (n + 1)) x₁).symm u ≠ seamPointFst G s) :
    ContinuousOn (crossRemainder G c₁ c₂ x₂ x₁ w) (K₂ ×ˢ K₁) := by
  refine continuousOn_finsetSum _ fun c _ => ?_
  set e₂ := extChartAt (𝓡∂ (n + 1)) x₂
  set e₁ := extChartAt (𝓡∂ (n + 1)) x₁
  set e := extChartAt (𝓡 n) c
  obtain ⟨hK, hKt⟩ := isCompact_weightSupport (n := n) c
  refine continuousOn_integral_of_compact_support hK ?_ fun ξ z _ hz => by
    simp [seamDensity_eq_zero _ hz]
  rintro ⟨ξ, z⟩ ⟨hξ, -⟩
  -- where the support is left the integrand vanishes
  by_cases hz : z ∈ e '' tsupport ((Manifold.chartPartition (𝓡 n) G.S).1 c)
  swap
  · refine (continuousWithinAt_const (b := 0)).congr_of_eventuallyEq ?_ (by
      simp only [uncurry, seamDensity_eq_zero _ hz, smul_zero])
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      ((hK.isClosed.isOpen_compl.preimage continuous_snd).mem_nhds hz)] with p hp
    simp only [uncurry, seamDensity_eq_zero _ hp, smul_zero]
  have hzt : z ∈ e.target := hKt hz
  have hes : ContinuousAt e.symm z := continuousAt_extChartAt_symm'' hzt
  by_cases hs : e.symm z ∈ closure {s | w s ≠ 1}
  swap
  · have h1 : ∀ᶠ z' in 𝓝 z, e.symm z' ∉ closure {s | w s ≠ 1} :=
      hes.preimage_mem_nhds (isClosed_closure.isOpen_compl.mem_nhds hs)
    have h2 : ∀ z', e.symm z' ∉ closure {s | w s ≠ 1} → w (e.symm z') = 1 := fun z' hz' =>
      by_contra fun h => hz' (subset_closure h)
    refine (continuousWithinAt_const (b := 0)).congr_of_eventuallyEq ?_ (by
      simp only [uncurry, h2 z hs, sub_self, zero_smul, e])
    filter_upwards [mem_nhdsWithin_of_mem_nhds (continuous_snd.continuousAt.preimage_mem_nhds
      (x := (ξ, z)) h1)] with p hp
    simp only [uncurry, h2 p.2 hp, sub_self, zero_smul, e]
  -- elsewhere both propagators are smooth
  let T₂ : Set (PointVector n × SeamVector n) :=
    {p | p.1 ∈ e₂.target ∧ p.2 ∈ e.target ∧ e₂.symm p.1 ≠ seamPointSnd G (e.symm p.2)}
  let T₁ : Set (SeamVector n × PointVector n) :=
    {p | p.1 ∈ e.target ∧ p.2 ∈ e₁.target ∧ seamPointFst G (e.symm p.1) ≠ e₁.symm p.2}
  have hL₂ : ContDiffOn ℝ ∞ (legSnd G c₂ x₂ c) T₂ := by
    refine contDiffOn_formInChartB_pullback gf₂.isPropagator.1
      (contMDiff_id.prodMap (contMDiff_seamPointSnd G)) _ ?_ fun p hp => ?_
    · rw [extChartAt_prod]
      exact fun p hp => ⟨hp.1, hp.2.1⟩
    · rw [extChartAt_prod]
      exact hp.2.2
  have hL₁ : ContDiffOn ℝ ∞ (legFst G c₁ x₁ c) T₁ := by
    refine contDiffOn_formInChartB_pullback gf₁.isPropagator.1
      ((contMDiff_seamPointFst G).prodMap contMDiff_id) _ ?_ fun p hp => ?_
    · rw [extChartAt_prod]
      exact fun p hp => ⟨hp.1, hp.2.1⟩
    · rw [extChartAt_prod]
      exact hp.2.2
  set D : Set ((PointVector n × PointVector n) × SeamVector n) :=
    {p | (p.1.1, p.2) ∈ T₂ ∧ (p.2, p.1.2) ∈ T₁}
  let a : Bool → (PointVector n × PointVector n) × SeamVector n →
      ((PointVector n × PointVector n) × SeamVector n) [⋀^Fin n]→L[ℝ] ℝ := fun b p =>
    bif b then (legSnd G c₂ x₂ c (p.1.1, p.2)).compContinuousLinearMap pairVectorSnd
    else (legFst G c₁ x₁ c (p.2, p.1.2)).compContinuousLinearMap pairVectorFst
  have ha : ∀ b ∈ [true, false], ContDiffOn ℝ 0 (a b) D := by
    intro b _
    cases b
    · exact ((ContinuousAlternatingMap.compContinuousLinearMapCLM pairVectorFst).contDiff
        |>.comp_contDiffOn (hL₁.comp
          (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst)).contDiffOn
            fun p (hp : p ∈ D) => hp.2)).of_le zero_le
    · exact ((ContinuousAlternatingMap.compContinuousLinearMapCLM pairVectorSnd).contDiff
        |>.comp_contDiffOn (hL₂.comp
          ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd).contDiffOn
            fun p (hp : p ∈ D) => hp.1)).of_le zero_le
  have hread : ContinuousOn (fun p : (PointVector n × PointVector n) × SeamVector n =>
      seamReading n (crossEdgesInChart G c₁ c₂ x₂ x₁ p.1) c p.2) D :=
    (contDiffOn_wedgeForm (fun _ : Bool => n) a (N := n + n) [true, false] ha).continuousOn.congr
      fun p hp => by
        rw [seamReading_crossEdgesInChart G c₁ c₂ x₂ x₁ c hp.1.1 hp.2.2.1 hp.1.2.1]
        simp only [List.map_cons, List.map_nil, a, cond_true, cond_false]
  have hweight : ContinuousOn (fun p : (PointVector n × PointVector n) × SeamVector n =>
      (1 - w (e.symm p.2)) * seamPointWeight G.seamOrientation c (e.symm p.2)) D := by
    intro p hp
    have h : ContinuousAt (fun z => (1 - w (e.symm z)) *
        seamPointWeight G.seamOrientation c (e.symm z)) p.2 :=
      (continuousAt_const.sub (hw.continuousAt.comp (continuousAt_extChartAt_symm'' hp.1.2.1))).mul
        (contDiffAt_seamPointWeight hp.1.2.1).continuousAt
    exact (h.comp continuous_snd.continuousAt).continuousWithinAt
  have hF : ContinuousOn (fun p : (PointVector n × PointVector n) × SeamVector n =>
      (1 - w (e.symm p.2)) •
        seamDensity G.seamOrientation n (crossEdgesInChart G c₁ c₂ x₂ x₁ p.1) c p.2) D :=
    (hweight.smul ((standardSlot n (PointVector n × PointVector n) n).continuous.comp_continuousOn
      hread)).congr fun p hp => by
        rw [seamDensity, indicator_of_mem hp.1.2.1, smul_smul, Pi.smul_apply', comp_apply,
          standardSlot_apply]
  have hmem : (ξ, z) ∈ D := ⟨⟨hK₂ hξ.1, hzt, hsep₂ _ hs _ hξ.1⟩,
    hzt, hK₁ hξ.2, (hsep₁ _ hs _ hξ.2).symm⟩
  refine (hF (ξ, z) hmem).mono_of_mem_nhdsWithin ?_
  have hA : ∀ᶠ p : (PointVector n × PointVector n) × SeamVector n in
      𝓝[(K₂ ×ˢ K₁) ×ˢ univ] (ξ, z), p.1.1 ∈ e₂.target ∧ p.1.2 ∈ e₁.target ∧ p.2 ∈ e.target := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (continuous_snd.continuousAt.preimage_mem_nhds (x := (ξ, z))
        ((isOpen_extChartAt_target (I := 𝓡 n) c).mem_nhds hzt))] with p hp hp'
    exact ⟨hK₂ hp.1.1, hK₁ hp.1.2, hp'⟩
  have hT : Tendsto (fun p : (PointVector n × PointVector n) × SeamVector n =>
      (e₂.symm p.1.1, e₁.symm p.1.2, e.symm p.2)) (𝓝[(K₂ ×ˢ K₁) ×ˢ univ] (ξ, z))
      (𝓝 (e₂.symm ξ.1, e₁.symm ξ.2, e.symm z)) := by
    refine Tendsto.prodMk_nhds ?_ (Tendsto.prodMk_nhds ?_ ?_)
    · exact (((continuousOn_extChartAt_symm x₂).mono hK₂).continuousWithinAt hξ.1).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨((continuous_fst.comp continuous_fst).tendsto _).mono_left
          nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun p hp => hp.1.1⟩)
    · exact (((continuousOn_extChartAt_symm x₁).mono hK₁).continuousWithinAt hξ.2).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨((continuous_snd.comp continuous_fst).tendsto _).mono_left
          nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun p hp => hp.1.2⟩)
    · exact hes.tendsto.comp ((continuous_snd.tendsto _).mono_left nhdsWithin_le_nhds)
  have hopen : IsOpen {q : P₂.M × P₁.M × G.S |
      q.1 ≠ seamPointSnd G q.2.2 ∧ seamPointFst G q.2.2 ≠ q.2.1} :=
    (isClosed_eq continuous_fst ((contMDiff_seamPointSnd G).continuous.comp
      (continuous_snd.comp continuous_snd))).isOpen_compl.inter
      (isClosed_eq ((contMDiff_seamPointFst G).continuous.comp (continuous_snd.comp continuous_snd))
        (continuous_fst.comp continuous_snd)).isOpen_compl
  filter_upwards [hA, hT.eventually (hopen.mem_nhds ⟨hmem.1.2.2, hmem.2.2.2⟩)] with p hp hp'
  exact ⟨⟨hp.1, hp.2.2, hp'.1⟩, hp.2.2, hp.2.1, hp'.2⟩

end QuantisationTheory.BVBFV.CrossPropagator

end
