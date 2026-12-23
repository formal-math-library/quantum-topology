/-
The propagator between the pieces near a seam point as a product of two kernels.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.WedgeList
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.WedgePair
import Canon.Lemmas.QuantisationTheory.BVBFV.CrossPropagator.CrossRemainder
import Canon.Lemmas.QuantisationTheory.BVBFV.CrossPropagator.KernelRest
import Canon.Lemmas.QuantisationTheory.BVBFV.CrossPropagator.ScaledPair
import Canon.Lemmas.QuantisationTheory.BVBFV.CrossPropagator.SideCoordinates
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.SeamFibreLocal

/-!
# The propagator between the pieces near a seam point

In coordinates of the two sides near a seam point a cut-off at the seam point splits the
propagator between the pieces into the product of two kernels, integrated against the cut-off and
the sign of the chart, and the integral off the cut-off.  The kernels are the propagator of the
second piece and that of the first with its points exchanged, at a point and a seam point.

## Main definitions

* `QuantisationTheory.BVBFV.CrossPropagator.seamCutOff`: a function of the parameter on the seam.

## Main results

* `QuantisationTheory.BVBFV.CrossPropagator.crossReading_apply_eq`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Module Metric Set Filter Function ContinuousAlternatingMap
open scoped Manifold ContDiff Topology
open _root_.BVBFV
open FieldTheoryResults.BVBFV (transposeForm transposeForm_apply)

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.CrossPropagator

section CutOff

variable {n : ℕ} {S : Type*} [TopologicalSpace S] [ChartedSpace (SeamVector n) S]
  {s₀ : S} {χ : SeamVector n → ℝ} {K : Set (SeamVector n)}

open scoped Classical in
/-- **A function of the parameter** in the chart at `s₀`, as one on the seam, zero off the
chart. -/
def seamCutOff (s₀ : S) (χ : SeamVector n → ℝ) (s : S) : ℝ :=
  if s ∈ (extChartAt (𝓡 n) s₀).source then χ (extChartAt (𝓡 n) s₀ s) else 0

/-- Where it is not zero the parameter lies in the support. -/
theorem seamCutOff_ne_zero (hsupp : ∀ a, a ∉ K → χ a = 0) {s : S} (hs : seamCutOff s₀ χ s ≠ 0) :
    s ∈ (extChartAt (𝓡 n) s₀).source ∧ extChartAt (𝓡 n) s₀ s ∈ K := by
  rw [seamCutOff] at hs
  split_ifs at hs with h
  · exact ⟨h, by_contra fun hK => hs (hsupp _ hK)⟩
  · exact absurd rfl hs

/-- Its value at a parameter. -/
theorem seamCutOff_symm {a : SeamVector n} (ha : a ∈ (extChartAt (𝓡 n) s₀).target) :
    seamCutOff s₀ χ ((extChartAt (𝓡 n) s₀).symm a) = χ a := by
  rw [seamCutOff, if_pos ((extChartAt (𝓡 n) s₀).map_target ha),
    (extChartAt (𝓡 n) s₀).right_inv ha]

/-- **It is continuous** for a continuous function supported compactly in the chart. -/
theorem continuous_seamCutOff [T2Space S] (hχ : Continuous χ) (hK : IsCompact K)
    (hKt : K ⊆ (extChartAt (𝓡 n) s₀).target) (hsupp : ∀ a, a ∉ K → χ a = 0) :
    Continuous (seamCutOff s₀ χ) := by
  classical
  have hC : IsClosed ((extChartAt (𝓡 n) s₀).symm '' K) :=
    (hK.image_of_continuousOn ((continuousOn_extChartAt_symm s₀).mono hKt)).isClosed
  refine continuous_iff_continuousAt.2 fun s => ?_
  by_cases hs : s ∈ (extChartAt (𝓡 n) s₀).source
  · refine ((hχ.continuousAt.comp (continuousAt_extChartAt' hs))).congr ?_
    filter_upwards [(isOpen_extChartAt_source s₀).mem_nhds hs] with s' hs'
    rw [seamCutOff, if_pos hs', comp_apply]
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [hC.isOpen_compl.mem_nhds fun ⟨a, ha, has⟩ =>
      hs (has ▸ (extChartAt (𝓡 n) s₀).map_target (hKt ha))] with s' hs'
    by_contra h
    obtain ⟨h1, h2⟩ := seamCutOff_ne_zero hsupp (Ne.symm h)
    exact hs' ⟨_, h2, (extChartAt (𝓡 n) s₀).left_inv h1⟩

end CutOff

variable {n : ℕ} {P₁ P₂ P Q₁ Q₂ : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P)
  {gf₁ : GaugeFixing P₁} {gf₂ : GaugeFixing P₂} (c₁ : ResidualBases gf₁) (c₂ : ResidualBases gf₂)
  {s₀ : G.S} {f₂ : P₂.M → Q₂.M} {f₁ : P₁.M → Q₁.M} {y₂ : Q₂.M} {y₁ : Q₁.M}
  {ψ₂ ψ₁ : PointVector n → PointVector n} {L₂ L₁ : PointVector n →L[ℝ] PointVector n}
  {x₂ : P₂.M} {x₁ : P₁.M} {Φ₂ Φ₁ : PointVector n → PointVector n} {a₀ : SeamVector n}
  {ρ₂ ρ₁ : ℝ}
  (h₂ : IsSideCoordinates f₂ (seamPointSnd G) s₀ y₂ ψ₂ L₂ x₂ Φ₂ a₀ ρ₂)
  (h₁ : IsSideCoordinates f₁ (seamPointFst G) s₀ y₁ ψ₁ L₁ x₁ Φ₁ a₀ ρ₁)

include h₂ in
/-- **The propagator of the second piece** at a point and a seam point, in the coordinates. -/
theorem legSnd_apply_eq {x : PointVector n} (hx : x ∈ ball (seamInclusion a₀) ρ₂) (hx0 : 0 < x 0)
    {θ : SeamVector n} (hθ : θ ∈ ball a₀ ρ₂)
    (u : Fin n → (PointVector n × PointVector n) × SeamVector n) :
    legSnd G c₂ x₂ s₀ (Φ₂ x, θ)
        (fun i => (fderiv ℝ Φ₂ x (u i).1.1, (u i).2)) =
      legKernel (chartReading x₂ Φ₂ c₂.gaugeData.eta) (θ, seamDifference x θ)
        (fun i => seamPairFirst (u i)) := by
  have hxt : Φ₂ x ∈ (extChartAt (𝓡∂ (n + 1)) x₂).target := (h₂.interior x hx hx0).1
  have hθt := h₂.param_mem θ hθ
  have hseam := h₂.seam _ (seamInclusion_mem_ball hθ) (seamInclusion_zero θ)
  rw [horizontal_seamInclusion] at hseam
  rw [legSnd_eq G c₂ ((extChartAt (𝓡∂ (n + 1)) x₂).map_target hxt)
    ((extChartAt (𝓡 n) s₀).map_target hθt)]
  have e1 : seamEnds (θ, seamDifference x θ) = (seamInclusion θ, x) := by
    simp [seamEnds, seamDifference]
  have e2 : ∀ i, seamEnds (seamPairFirst (u i)) = (seamInclusion (u i).2, (u i).1.1) := fun i => by
    simp [seamEnds, seamPairFirst]
  simp only [legKernel, chartReading, compContinuousLinearMap_apply, comp_def,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', e1, e2,
    Prod.swap_prod_mk]
  erw [e1]
  exact congrArg₂ (fun (q : P₂.M) (U : Fin n → PointVector n × PointVector n) =>
    (show (PointVector n × PointVector n) [⋀^Fin n]→L[ℝ] ℝ from
      c₂.gaugeData.eta ((extChartAt (𝓡∂ (n + 1)) x₂).symm (Φ₂ x), q)) U) hseam.symm
    (funext fun i => Prod.ext rfl
      (h₂.collarTangent_seamInclusion (contMDiff_seamPointSnd G) hθ (u i).2).symm)

include h₁ in
/-- **The propagator of the first piece with its points exchanged**, likewise. -/
theorem legFst_apply_eq {y : PointVector n} (hy : y ∈ ball (seamInclusion a₀) ρ₁) (hy0 : 0 < y 0)
    {θ : SeamVector n} (hθ : θ ∈ ball a₀ ρ₁)
    (u : Fin n → (PointVector n × PointVector n) × SeamVector n) :
    legFst G c₁ x₁ s₀ (θ, Φ₁ y)
        (fun i => ((u i).2, fderiv ℝ Φ₁ y (u i).1.2)) =
      legKernel (chartReading x₁ Φ₁ (transposeForm c₁.gaugeData.eta)) (θ, seamDifference y θ)
        (fun i => seamPairSecond (u i)) := by
  have hyt : Φ₁ y ∈ (extChartAt (𝓡∂ (n + 1)) x₁).target := (h₁.interior y hy hy0).1
  have hθt := h₁.param_mem θ hθ
  have hseam := h₁.seam _ (seamInclusion_mem_ball hθ) (seamInclusion_zero θ)
  rw [horizontal_seamInclusion] at hseam
  rw [legFst_eq G c₁ ((extChartAt (𝓡 n) s₀).map_target hθt)
    ((extChartAt (𝓡∂ (n + 1)) x₁).map_target hyt)]
  have e1 : seamEnds (θ, seamDifference y θ) = (seamInclusion θ, y) := by
    simp [seamEnds, seamDifference]
  have e2 : ∀ i, seamEnds (seamPairSecond (u i)) = (seamInclusion (u i).2, (u i).1.2) := fun i => by
    simp [seamEnds, seamPairSecond]
  simp only [legKernel, compContinuousLinearMap_apply, comp_def, chartReading_transposeForm]
  simp only [chartReading,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', e1, e2,
    Prod.swap_prod_mk]
  erw [e1]
  exact congrArg₂ (fun (q : P₁.M) (U : Fin n → PointVector n × PointVector n) =>
    (show (PointVector n × PointVector n) [⋀^Fin n]→L[ℝ] ℝ from
      c₁.gaugeData.eta (q, (extChartAt (𝓡∂ (n + 1)) x₁).symm (Φ₁ y))) U) hseam.symm
    (funext fun i => Prod.ext
      (h₁.collarTangent_seamInclusion (contMDiff_seamPointFst G) hθ (u i).2).symm rfl)

include h₂ h₁ in
/-- **The propagator between the pieces near the seam point**: the product of the two kernels
against the cut-off and the sign of the chart, and the integral off the cut-off. -/
theorem crossReading_apply_eq {χ : SeamVector n → ℝ} (hχ : Continuous χ) {r : ℝ} (hr₂ : r < ρ₂)
    (hr₁ : r < ρ₁) (hsupp : ∀ a, a ∉ closedBall a₀ r → χ a = 0) {x y : PointVector n}
    (hx : x ∈ ball (seamInclusion a₀) ρ₂) (hx0 : 0 < x 0)
    (hy : y ∈ ball (seamInclusion a₀) ρ₁) (hy0 : 0 < y 0)
    (v : Fin n → PointVector n × PointVector n) :
    crossReading G c₁ c₂ x₂ x₁ (Φ₂ x, Φ₁ y)
        (fun i => (fderiv ℝ Φ₂ x (v i).1, fderiv ℝ Φ₁ y (v i).2)) =
      (∫ θ, χ θ * (seamParameterSign G.seamOrientation s₀ id θ *
        physicalProduct (legKernel (chartReading x₂ Φ₂ c₂.gaugeData.eta))
          (legKernel (chartReading x₁ Φ₁ (transposeForm c₁.gaugeData.eta))) x y θ v)) +
      crossRemainder G c₁ c₂ x₂ x₁ (seamCutOff s₀ χ) (Φ₂ x, Φ₁ y)
        (fun i => (fderiv ℝ Φ₂ x (v i).1, fderiv ℝ Φ₁ y (v i).2)) := by
  set e := extChartAt (𝓡 n) s₀
  set w := seamCutOff s₀ χ
  have hW : closedBall a₀ r ⊆ e.target := fun a ha =>
    h₂.param_mem a (closedBall_subset_ball hr₂ ha)
  have hw : Continuous w := continuous_seamCutOff hχ (isCompact_closedBall _ _) hW hsupp
  have hxt := h₂.interior x hx hx0
  have hyt := h₁.interior y hy hy0
  have hx' : (extChartAt (𝓡∂ (n + 1)) x₂).symm (Φ₂ x) ∉ range (seamPointSnd G) := by
    rintro ⟨s, hs⟩
    exact symm_ne_incl hxt (G.seam₂ s) hs.symm
  have hy' : (extChartAt (𝓡∂ (n + 1)) x₁).symm (Φ₁ y) ∉ range (seamPointFst G) := by
    rintro ⟨s, hs⟩
    exact symm_ne_incl hyt (G.seam₁ s) hs.symm
  set F := crossEdgesInChart G c₁ c₂ x₂ x₁ (Φ₂ x, Φ₁ y)
  have hF : ∀ c, ContinuousOn (seamReading n F c) (extChartAt (𝓡 n) c).target := fun c => by
    let a : Bool → SeamVector n → ((PointVector n × PointVector n) × SeamVector n)
        [⋀^Fin n]→L[ℝ] ℝ := fun b z =>
      bif b then (legSnd G c₂ x₂ c (Φ₂ x, z)).compContinuousLinearMap pairVectorSnd
      else (legFst G c₁ x₁ c (z, Φ₁ y)).compContinuousLinearMap pairVectorFst
    have ha : ∀ b ∈ [true, false], ContDiffOn ℝ 0 (a b) (extChartAt (𝓡 n) c).target := by
      intro b _
      cases b
      · exact ((ContinuousAlternatingMap.compContinuousLinearMapCLM pairVectorFst).contDiff
          |>.comp_contDiffOn ((contDiffOn_legFst G c₁ x₁ c).comp
            (contDiff_id.prodMk contDiff_const).contDiffOn fun z hz => ⟨hz, hyt⟩)).of_le zero_le
      · exact ((ContinuousAlternatingMap.compContinuousLinearMapCLM pairVectorSnd).contDiff
          |>.comp_contDiffOn ((contDiffOn_legSnd G c₂ x₂ c).comp
            (contDiff_const.prodMk contDiff_id).contDiffOn fun z hz => ⟨hxt, hz⟩)).of_le zero_le
    refine (contDiffOn_wedgeForm (fun _ : Bool => n) a (N := n + n) [true, false] ha).continuousOn
      |>.congr fun z hz => ?_
    rw [seamReading_crossEdgesInChart G c₁ c₂ x₂ x₁ c hxt.1 hyt.1 hz]
    simp only [List.map_cons, List.map_nil, a, cond_true, cond_false]
  rw [crossReading, seamFibre_apply_eq_setIntegral_add hF _ hw (g := e.symm)
    (W := closedBall a₀ r) measurableSet_closedBall
    (fun z hz => ((contMDiffOn_extChartAt_symm s₀).contMDiffAt
      ((isOpen_extChartAt_target (I := 𝓡 n) s₀).mem_nhds (hW hz))).mdifferentiableAt
        (show (∞ : WithTop ℕ∞) ≠ 0 by simp))
    (e.symm.injOn.mono hW) fun p hp => ?_]
  swap
  · obtain ⟨h1, h2⟩ := seamCutOff_ne_zero hsupp hp
    exact ⟨_, h2, e.left_inv h1⟩
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Eq.trans (setIntegral_congr_fun measurableSet_closedBall fun θ hθ => ?_)
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun θ hθ => by rw [hsupp θ hθ, zero_mul])
    have hθt := hW hθ
    rw [show w (e.symm θ) = χ θ from seamCutOff_symm hθt]
    refine congrArg (χ θ * ·) (congrArg₂ (· * ·) rfl ?_)
    have hT : ∀ i, mfderiv (𝓡 n) (𝓡 n) e.symm θ (EuclideanSpace.single i 1) =
        tangentCoordChange (𝓡 n) s₀ (e.symm θ) (e.symm θ) (EuclideanSpace.single i 1) := fun i => by
      have h' := Manifold.mfderivWithin_extChartAt_symm_eq_tangentCoordChange (I := 𝓡 n) (x₀ := s₀)
        (x := e.symm θ) (by rw [← extChartAt_source (I := 𝓡 n)]; exact e.map_target hθt)
      rw [e.right_inv hθt, show range (𝓡 n) = univ from
        ModelWithCorners.Boundaryless.range_eq_univ, mfderivWithin_univ] at h'
      exact DFunLike.congr_fun h' _
    rw [show (fun i => mfderiv (𝓡 n) (𝓡 n) e.symm θ (EuclideanSpace.single i 1)) = _ from
      funext hT, seamPointForm_apply_coord _ (e.map_target hθt), e.right_inv hθt,
      seamReading_crossEdgesInChart G c₁ c₂ x₂ x₁ s₀ hxt.1 hyt.1 hθt,
      _root_.BVBFV.wedgeForm_two, secondSlot_apply, physicalProduct, secondSlot_apply]
    set D : (PointVector n × PointVector n) × SeamVector n →L[ℝ]
        (PointVector n × PointVector n) × SeamVector n :=
      ((fderiv ℝ Φ₂ x).prodMap (fderiv ℝ Φ₁ y)).prodMap (ContinuousLinearMap.id ℝ (SeamVector n))
    rw [show pairFrame (fun i => (fderiv ℝ Φ₂ x (v i).1, fderiv ℝ Φ₁ y (v i).2))
        (fun a => EuclideanSpace.single a (1 : ℝ)) = D ∘ pairFrame v seamFrame from
      (map_pairFrame ((fderiv ℝ Φ₂ x).prodMap (fderiv ℝ Φ₁ y))
        (ContinuousLinearMap.id ℝ (SeamVector n)) v seamFrame).symm,
      ← compContinuousLinearMap_apply, ← Manifold.WedgeAlgebra.wedgeAt_compContinuousLinearMap]
    congr 2
    · exact ContinuousAlternatingMap.ext fun u =>
        legSnd_apply_eq G c₂ h₂ hx hx0 (closedBall_subset_ball hr₂ hθ) u
    · exact ContinuousAlternatingMap.ext fun u =>
        legFst_apply_eq G c₁ h₁ hy hy0 (closedBall_subset_ball hr₁ hθ) u
  · rw [crossRemainder, ContinuousAlternatingMap.sum_apply]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hi : Integrable fun z => (1 - w ((extChartAt (𝓡 n) c).symm z)) •
        seamDensity G.seamOrientation n F c z := by
      obtain ⟨hK, hKt⟩ := isCompact_weightSupport (n := n) c
      refine ((integrable_seamDensity (hF c)).integrableOn.continuousOn_smul
        (K := extChartAt (𝓡 n) c '' tsupport ((Manifold.chartPartition (𝓡 n) G.S).1 c))
        ?_ hK).integrable_of_forall_notMem_eq_zero
          fun z hz => by rw [seamDensity_eq_zero _ hz, smul_zero]
      exact continuousOn_const.sub (hw.comp_continuousOn
        ((continuousOn_extChartAt_symm c).mono hKt))
    exact (ContinuousLinearMap.integral_comp_comm
      (ContinuousAlternatingMap.apply ℝ (PointVector n × PointVector n) ℝ _) hi)

end QuantisationTheory.BVBFV.CrossPropagator

end
