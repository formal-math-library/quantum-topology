/-
The integral of the density in the last bulk point over one chart, in a patch.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.Global.PointPiece
import Canon.Lemmas.Manifold.Integral.PullbackInterior

/-!
# One chart in a patch

The integral, weighted by a function supported in a chart of a patch, of the density in the last
bulk point is the integral over the half space of the form read in the patch with a weight on the
half space.

## Main results

* `QuantisationTheory.BVBFV.Patch.exists_chart_weight`
-/

open Set Filter Function Module MeasureTheory Manifold
open BVBFV (ConfigurationVector PolarisedManifold)
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n K m q : ℕ} {Q : PolarisedManifold n}

namespace Patch

variable (C : Patch Q)
  (γ : (Fin (K + 1) → Q.M) → (Fin m → Q.N) →
    ConfigurationVector n (K + 1) m [⋀^Fin (q + (n + 1))]→L[ℝ] ℝ)

/-- The sign of the standard frame read in a chart is constant near each point of the chart. -/
theorem frameSign_standardFrame_eventuallyEq (o : Manifold.Orientation (𝓡∂ (n + 1)) Q.M)
    {x₀ p₀ : Q.M} (hp₀ : p₀ ∈ (extChartAt (𝓡∂ (n + 1)) x₀).source) :
    ∀ᶠ p in 𝓝 p₀, Manifold.frameSign (o.toFun p) (fun a =>
        tangentCoordChange (𝓡∂ (n + 1)) x₀ p p (standardFrame n a)) =
      Manifold.frameSign (o.toFun p₀) fun a =>
        tangentCoordChange (𝓡∂ (n + 1)) x₀ p₀ p₀ (standardFrame n a) := by
  let S := (finBasis ℝ (EuclideanSpace ℝ (Fin (n + 1)))).constr ℝ ⇑(standardFrame n)
  have hS : LinearMap.det S ≠ 0 := by
    rw [show S = ((finBasis ℝ _).equiv (standardFrame n) (Equiv.refl _)).toLinearMap from
      (finBasis ℝ _).ext fun i => by simp [S]]
    exact (LinearEquiv.isUnit_det' _).ne_zero
  have key : ∀ p ∈ (extChartAt (𝓡∂ (n + 1)) x₀).source,
      Manifold.frameSign (o.toFun p) (fun a =>
        tangentCoordChange (𝓡∂ (n + 1)) x₀ p p (standardFrame n a)) =
      SignType.sign (LinearMap.det S) *
        Manifold.frameSign (o.toFun p) (chartFrame (𝓡∂ (n + 1)) x₀ p) := fun p hp => by
    have : FiniteDimensional ℝ (TangentSpace (𝓡∂ (n + 1)) p) :=
      (standardFrame n).finiteDimensional_of_finite
    have hT : LinearMap.det (tangentCoordChange (𝓡∂ (n + 1)) x₀ p p).toLinearMap ≠ 0 :=
      det_tangentCoordChange_ne_zero (𝓡∂ (n + 1)) hp
    have h1 := frameSign_comp_basis (V := TangentSpace (𝓡∂ (n + 1)) p) (o.toFun p)
      (standardFrame n) (tangentCoordChange (𝓡∂ (n + 1)) x₀ p p).toLinearMap hT
    have h2 := frameSign_comp_basis (V := TangentSpace (𝓡∂ (n + 1)) p) (o.toFun p)
      (finBasis ℝ (EuclideanSpace ℝ (Fin (n + 1)))) S hS
    have h3 := frameSign_comp_basis (V := TangentSpace (𝓡∂ (n + 1)) p) (o.toFun p)
      (finBasis ℝ (EuclideanSpace ℝ (Fin (n + 1))))
      (tangentCoordChange (𝓡∂ (n + 1)) x₀ p p).toLinearMap hT
    have h4 : ⇑S ∘ ⇑(finBasis ℝ (EuclideanSpace ℝ (Fin (n + 1)))) = ⇑(standardFrame n) :=
      funext fun i => (finBasis ℝ _).constr_basis ℝ _ i
    have h5 : Manifold.frameSign (o.toFun p) ⇑(standardFrame n) = SignType.sign (LinearMap.det S) *
        Manifold.frameSign (o.toFun p) ⇑(finBasis ℝ (EuclideanSpace ℝ (Fin (n + 1)))) :=
      (congrArg (Manifold.frameSign (o.toFun p)) h4.symm).trans h2
    exact h1.trans ((congrArg (fun t : ℝ => (SignType.sign (LinearMap.det
      (tangentCoordChange (𝓡∂ (n + 1)) x₀ p p).toLinearMap) : ℝ) * t) h5).trans
        ((mul_left_comm _ _ _).trans (congrArg _ h3.symm)))
  filter_upwards [Manifold.frameSign_chartFrame_eventuallyEq (𝓡∂ (n + 1)) o hp₀,
    (isOpen_extChartAt_source (I := 𝓡∂ (n + 1)) x₀).mem_nhds hp₀] with p h hp
  rw [key p hp, key p₀ hp₀, h]

/-- **One chart as an integral over the half space.** -/
theorem exists_chart_weight {U : Set (EuclideanSpace ℝ (Fin (n + 1)))} {x₀ : Q.M}
    {v : EuclideanSpace ℝ (Fin (n + 1))} (hU : IsOpen U) (hUC : U ⊆ C.domain) (hv : v 0 = 0)
    (hC : ∀ u' ∈ U, 0 ≤ u' 0 → u' - v ∈ (extChartAt (𝓡∂ (n + 1)) x₀).target ∧
      C.toM u' = (extChartAt (𝓡∂ (n + 1)) x₀).symm (u' - v))
    {φ : Q.M → ℝ} (hφ : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ φ)
    (hsupp : tsupport φ ⊆ (extChartAt (𝓡∂ (n + 1)) x₀).source ∩
      extChartAt (𝓡∂ (n + 1)) x₀ ⁻¹' ((fun y => y + v) ⁻¹' U)) :
    ∃ ρ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ, ContDiff ℝ ∞ ρ ∧ HasCompactSupport ρ ∧
      tsupport ρ ⊆ C.domain ∧
      ∀ X : Fin K ⊕ Fin m → EuclideanSpace ℝ (Fin (n + 1)), (∀ i, X i ∈ C.domain) →
        (∀ w, 0 < X (Sum.inl w) 0) → (∀ b, X (Sum.inr b) 0 = 0) →
        IntegrableOn (fibreIntegrand ρ (C.splitForm γ) X) {u | 0 < u 0} →
        IntegrableOn (fun y => (φ ((extChartAt (𝓡∂ (n + 1)) x₀).symm y) *
            chartJac (𝓡∂ (n + 1)) x₀ ((extChartAt (𝓡∂ (n + 1)) x₀).symm y)) •
            pointDensity γ (C.bulkPoints X) (C.boundaryPoints X)
              ((extChartAt (𝓡∂ (n + 1)) x₀).symm y))
          (extChartAt (𝓡∂ (n + 1)) x₀).target volume ∧
        halfSpaceFibre ρ (C.splitForm γ) X =
          (chartIntegral (𝓡∂ (n + 1)) volume (pointDensity γ (C.bulkPoints X) (C.boundaryPoints X))
            x₀ φ).compContinuousLinearMap (C.configurationDeriv X) := by
  classical
  set e := extChartAt (𝓡∂ (n + 1)) x₀ with he
  set T : Q.M → EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) := fun p =>
    tangentCoordChange (𝓡∂ (n + 1)) x₀ p p
  set s : Q.M → ℝ := fun p =>
    Manifold.frameSign (Q.orientation.toFun p) fun a => T p (standardFrame n a)
  have hH : ∀ y ∈ e.target, 0 ≤ y 0 := fun y hy => by
    have := extChartAt_target_subset_range (I := 𝓡∂ (n + 1)) x₀ hy
    rwa [range_modelWithCornersEuclideanHalfSpace] at this
  set L := (fun y => y + v) '' (e '' tsupport φ)
  have hL : IsCompact L :=
    (((isClosed_tsupport φ).isCompact.image_of_continuousOn ((continuousOn_extChartAt x₀).mono
      (hsupp.trans inter_subset_left)))).image (continuous_add_const v)
  have hLU : L ⊆ U := by
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact (hsupp hp).2
  set f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun u => φ (e.symm (u - v)) * s (e.symm (u - v))
  have hf : ContDiffOn ℝ ∞ f (U ∩ {u | 0 ≤ u 0}) := by
    intro u hu
    obtain ⟨ht, -⟩ := hC u hu.1 hu.2
    have hin : MapsTo (fun u => u - v) (U ∩ {u | 0 ≤ u 0}) e.target := fun w hw =>
      (hC w hw.1 hw.2).1
    have h1 : ContDiffWithinAt ℝ ∞ (fun u => φ (e.symm (u - v))) (U ∩ {u | 0 ≤ u 0}) u :=
      ((hφ.comp_contMDiffOn (contMDiffOn_extChartAt_symm x₀)).contDiffOn.comp
        (contDiff_id.sub (contDiff_const (c := v))).contDiffOn hin) u hu
    have h2 : (fun u => s (e.symm (u - v))) =ᶠ[𝓝[U ∩ {u | 0 ≤ u 0}] u]
        fun _ => s (e.symm (u - v)) := by
      have hc : ContinuousWithinAt (fun w => e.symm (w - v)) (U ∩ {u | 0 ≤ u 0}) u :=
        (continuousOn_extChartAt_symm x₀).comp (continuous_sub_right v).continuousOn hin u hu
      exact hc.eventually (frameSign_standardFrame_eventuallyEq Q.orientation (e.map_target ht))
    exact h1.mul (contDiffWithinAt_const.congr_of_eventuallyEq h2 rfl)
  obtain ⟨ρ, hρ, hρc, hρU, hρf⟩ := exists_halfSpace_weight hU hL hLU hf fun u hu h0 hL' => by
    refine mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport fun hp => hL' ⟨_, ⟨_, hp, rfl⟩, ?_⟩) _
    show e (e.symm (u - v)) + v = u
    rw [e.right_inv (hC u hu h0).1, sub_add_cancel]
  refine ⟨ρ, hρ, hρc, hρU.trans hUC, fun X hX hbulk hwall hint => ?_⟩
  set D := pointDensity γ (C.bulkPoints X) (C.boundaryPoints X)
  set g : EuclideanSpace ℝ (Fin (n + 1)) → ConfigurationVector n K m [⋀^Fin q]→L[ℝ] ℝ :=
    e.target.indicator fun y => (φ (e.symm y) * chartJac (𝓡∂ (n + 1)) x₀ (e.symm y)) • D (e.symm y)
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : (ConfigurationVector n K m [⋀^Fin q]→L[ℝ] ℝ) →L[ℝ]
      (Fin K ⊕ Fin m → EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin q]→L[ℝ] ℝ,
      ∀ a, Λ a = a.compContinuousLinearMap (C.configurationDeriv X) :=
    ⟨ContinuousAlternatingMap.compContinuousLinearMapCLM (C.configurationDeriv X), fun _ => rfl⟩
  -- the two integrands off the hyperplane
  have hpt : ({u | 0 < u 0}.indicator (fibreIntegrand ρ (C.splitForm γ) X)) =ᵐ[volume]
      fun u => Λ (g (u - v)) := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1
      (Manifold.addHaar_wall (n := n + 1) (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))))]
      with u hu0
    have huv : (u - v) 0 = u 0 := by simp [hv]
    rcases lt_or_gt_of_ne (show u 0 ≠ 0 from hu0) with h0 | h0
    · rw [Set.indicator_of_notMem (s := {u : EuclideanSpace ℝ (Fin (n + 1)) | 0 < u 0})
        (fun h : 0 < u 0 => absurd h h0.le.not_gt),
        show g (u - v) = 0 from indicator_of_notMem (fun h => (hH _ h).not_gt (huv ▸ h0)) _, map_zero]
    · rw [indicator_of_mem (show u ∈ {u | 0 < u 0} from h0)]
      by_cases hu : u ∈ U
      · obtain ⟨ht, -⟩ := hC u hu h0.le
        rw [C.fibreIntegrand_splitForm γ hU hC hu h0 ρ X, hΛ,
          show g (u - v) = _ from indicator_of_mem ht _, hρf u h0.le, indicator_of_mem hu]
        congr 1
        rw [mul_smul, mul_smul]
        refine congrArg (φ (e.symm (u - v)) • ·) ?_
        exact frameSign_smul_pointContraction γ _ _ _ (T (e.symm (u - v))).toLinearMap
          (det_tangentCoordChange_ne_zero (𝓡∂ (n + 1)) (e.map_target ht))
      · have hρ0 : ρ u = 0 := by rw [hρf u h0.le, indicator_of_notMem hu]
        rw [show fibreIntegrand ρ (C.splitForm γ) X u = 0 by simp [fibreIntegrand, hρ0],
          show g (u - v) = 0 from ?_, map_zero]
        by_cases ht : u - v ∈ e.target
        · simp only [g, indicator_of_mem ht]
          have h : φ (e.symm (u - v)) = 0 := image_eq_zero_of_notMem_tsupport fun hp => hu (by
            have := (hsupp hp).2
            simpa [← he, e.right_inv ht] using this)
          rw [h, zero_mul, zero_smul]
        · exact indicator_of_notMem ht _
  have hHm : MeasurableSet {u : EuclideanSpace ℝ (Fin (n + 1)) | 0 < u 0} :=
    (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)).measurableSet
  have hΛg : Integrable (fun u => Λ (g (u - v))) volume :=
    (hint.integrable_indicator hHm).congr hpt
  obtain ⟨R, hR⟩ := (C.configurationDeriv X).toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 (C.surjective_configurationDeriv hX hbulk hwall))
  obtain ⟨Λ', hΛ'⟩ : ∃ Λ' : ((Fin K ⊕ Fin m → EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin q]→L[ℝ] ℝ)
      →L[ℝ] ConfigurationVector n K m [⋀^Fin q]→L[ℝ] ℝ, ∀ a, Λ' (Λ a) = a :=
    ⟨ContinuousAlternatingMap.compContinuousLinearMapCLM R.toContinuousLinearMap, fun a => by
      refine ContinuousAlternatingMap.ext fun w => ?_
      rw [hΛ]
      exact congrArg a (funext fun i => DFunLike.congr_fun hR (w i))⟩
  have hg : Integrable g volume := by
    refine (Λ'.integrable_comp (hΛg.comp_add_right v)).congr (ae_of_all _ fun y => ?_)
    simp only [add_sub_cancel_right, hΛ']
  refine ⟨(integrable_indicator_iff (measurableSet_extChartAt_target (𝓡∂ (n + 1)) x₀)).1 hg, ?_⟩
  rw [halfSpaceFibre, ← integral_indicator hHm, integral_congr_ae hpt,
    integral_sub_right_eq_self (fun u => Λ (g u)) v, Λ.integral_comp_comm hg, hΛ,
    chartIntegral, ← integral_indicator (measurableSet_extChartAt_target (𝓡∂ (n + 1)) x₀)]

end Patch

end QuantisationTheory.BVBFV

end
