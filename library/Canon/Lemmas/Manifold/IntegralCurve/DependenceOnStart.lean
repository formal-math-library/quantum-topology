/-
Integral curves depend continuously on their starting point, also at the boundary.
-/
import Canon.Lemmas.Bordism.FlowLine
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique

/-!
# Dependence on the starting point at a boundary point

No flow is needed: for a `C¹` field every integral curve starting near a given point stays near it
for a uniform time, and two of them stay close for that time, by Grönwall's inequality in a chart.
The point may lie on the boundary and the field may be transverse to it.

## Main results

* `Manifold.exists_eventually_curve_mem`: curves starting nearby stay nearby.
* `Manifold.exists_eventually_curve_endpoint_mem`: their end points depend continuously on the
  starting points.
-/

open scoped Manifold ContDiff Topology NNReal
open Set Filter Function

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [T2Space M]
  {w : (x : M) → TangentSpace I x}

set_option backward.isDefEq.respectTransparency false in
/-- A ball in the chart at `q`, carried into a given neighbourhood, on which the field read in the
chart is Lipschitz, and in which curves starting near `q` stay for a uniform time. -/
private theorem exists_chart_stay
    (hw : ContMDiff I I.tangent 1 fun x => (⟨x, w x⟩ : TangentBundle I M)) (q : M) {O : Set M}
    (hO : O ∈ 𝓝 q) :
    ∃ (V : E → E) (K : ℝ≥0) (S : Set E) (δ : ℝ), 0 < δ ∧ LipschitzOnWith K V S ∧
      ∀ᶠ y in 𝓝 q, ∀ (r : ℝ) (γ : ℝ → M), r ≤ δ → IsMIntegralCurveOn γ w (Icc 0 r) → γ 0 = y →
        (∀ u ∈ Icc 0 r, γ u ∈ O ∧ γ u ∈ (extChartAt I q).source) ∧
          ContinuousOn (extChartAt I q ∘ γ) (Icc 0 r) ∧
          (∀ u ∈ Ico 0 r, HasDerivWithinAt (extChartAt I q ∘ γ)
            (V ((extChartAt I q ∘ γ) u)) (Ici u) u) ∧
          ∀ u ∈ Ico 0 r, (extChartAt I q ∘ γ) u ∈ S := by
  set φ := extChartAt I q with hφ
  set V : E → E := fun x => tangentCoordChange I (φ.symm x) q (φ.symm x) (w (φ.symm x)) with hV
  have hw' := hw q
  rw [contMDiffAt_iff] at hw'
  obtain ⟨K, S, hS, hlip⟩ : ∃ K, ∃ S ∈ 𝓝[range I] (φ q), LipschitzOnWith K V S :=
    hw'.2.snd.exists_lipschitzOnWith I.convex_range
  have hsymm : φ.symm (φ q) = q := extChartAt_to_inv q
  have hnear : φ.target ∩ φ.symm ⁻¹' O ∈ 𝓝[range I] (φ q) := by
    refine inter_mem (extChartAt_target_mem_nhdsWithin q) ?_
    refine (continuousAt_extChartAt_symm q).continuousWithinAt.preimage_mem_nhdsWithin ?_
    rwa [hsymm]
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 (inter_mem hS hnear)
  set ρ := ε / 2
  have hρ : 0 < ρ := half_pos hε
  set Q := Metric.closedBall (φ q) ρ ∩ range I
  have hQ : Q ⊆ S ∩ (φ.target ∩ φ.symm ⁻¹' O) := fun x hx =>
    hball ⟨Metric.closedBall_subset_ball (half_lt_self hε) hx.1, hx.2⟩
  set C := φ.symm '' Q
  have hC : IsClosed C :=
    (((isCompact_closedBall (φ q) ρ).inter_right I.isClosed_range).image_of_continuousOn
      ((continuousOn_extChartAt_symm q).mono fun x hx => (hQ hx).2.1)).isClosed
  have hCQ : ∀ x ∈ C, x ∈ φ.source ∧ x ∈ O ∧ φ x ∈ Q := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨φ.map_target (hQ hz).2.1, (hQ hz).2.2, by rwa [φ.right_inv (hQ hz).2.1]⟩
  set B := ‖V (φ q)‖ + K * ρ + 1
  have hB : 0 < B := by positivity
  have hbound : ∀ x ∈ Q, ‖V x‖ ≤ B := fun x hx => by
    have h0 : φ q ∈ S := (hQ ⟨Metric.mem_closedBall_self hρ.le,
      extChartAt_target_subset_range q (mem_extChartAt_target q)⟩).1
    have h1 := hlip.norm_sub_le (hQ hx).1 h0
    have h2 : ‖x - φ q‖ ≤ ρ := by simpa [dist_eq_norm] using hx.1
    have h3 : (K : ℝ) * ‖x - φ q‖ ≤ K * ρ := mul_le_mul_of_nonneg_left h2 K.2
    calc ‖V x‖ ≤ ‖V x - V (φ q)‖ + ‖V (φ q)‖ := norm_le_norm_sub_add _ _
      _ ≤ B := by simp only [B]; linarith
  refine ⟨V, K, S, ρ / (4 * B), by positivity, hlip, ?_⟩
  have hev : ∀ᶠ y in 𝓝 q, y ∈ φ.source ∧ ‖φ y - φ q‖ < ρ / 2 := by
    refine Filter.Eventually.and (extChartAt_source_mem_nhds q) ?_
    have hc : ContinuousAt (fun y => ‖φ y - φ q‖) q :=
      ((continuousAt_extChartAt q).sub continuousAt_const).norm
    exact hc.eventually (eventually_lt_nhds (by simpa using half_pos hρ))
  filter_upwards [hev] with y hy r γ hr hγ hγ0
  -- the curve read in the chart
  have hderiv : ∀ u ∈ Icc 0 r, γ u ∈ φ.source →
      HasDerivWithinAt (φ ∘ γ) (V ((φ ∘ γ) u)) (Icc 0 r) u := fun u hu hsrc => by
    have hsrc' : γ u ∈ (chartAt H q).source := extChartAt_source I q ▸ hsrc
    have e : V ((φ ∘ γ) u) = tangentCoordChange I (γ u) q (γ u) (w (γ u)) := by
      rw [hV]
      simp only [comp_apply]
      rw [φ.left_inv hsrc]
    rw [e]
    rw [hasDerivWithinAt_iff_hasFDerivWithinAt, ← hasMFDerivWithinAt_iff_hasFDerivWithinAt]
    apply (HasMFDerivWithinAt.comp u (hasMFDerivWithinAt_extChartAt (I := I) hsrc') (hγ u hu)
      (Set.subset_preimage_image _ _)).congr_mfderiv
    refine ContinuousLinearMap.ext fun a => ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply, map_smul,
      ← one_apply_eq_self (F := TangentSpace 𝓘(ℝ, ℝ) u →L[ℝ] TangentSpace 𝓘(ℝ, ℝ) u) a,
      ← ContinuousLinearMap.smulRight_apply, mfderiv_chartAt_eq_tangentCoordChange hsrc']
    rfl
  have hstart : γ 0 ∈ C := by
    rw [hγ0, ← φ.left_inv hy.1]
    exact ⟨φ y, ⟨by simpa [dist_eq_norm] using hy.2.le.trans (half_le_self hρ.le),
      extChartAt_target_subset_range q (φ.map_source hy.1)⟩, rfl⟩
  set T : Set ℝ := {u | γ u ∈ C ∧ ‖φ (γ u) - φ y‖ ≤ B * u}
  have hcont : ContinuousOn γ (Icc 0 r) := hγ.continuousOn
  have hall : Icc 0 r ⊆ T := by
    refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin ?_ ⟨hstart, by simp [hγ0]⟩ fun u hu => ?_
    · have h1 : IsClosed (Icc (0 : ℝ) r ∩ γ ⁻¹' C) :=
        hcont.preimage_isClosed_of_isClosed isClosed_Icc hC
      have h2 : ContinuousOn (fun u => ‖φ (γ u) - φ y‖ - B * u) (Icc 0 r ∩ γ ⁻¹' C) :=
        ((((continuousOn_extChartAt q).comp (hcont.mono inter_subset_left)
          fun u hu => (hCQ _ hu.2).1).sub continuousOn_const).norm).sub
            (continuous_const.mul continuous_id).continuousOn
      have h3 := h2.preimage_isClosed_of_isClosed h1 isClosed_Iic (t := Iic (0 : ℝ))
      convert h3 using 1
      ext u
      simp only [T, mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_Iic, sub_nonpos]
      tauto
    obtain ⟨⟨huC, hud⟩, hu0, hur⟩ := hu
    obtain ⟨husrc, -, huQ⟩ := hCQ _ huC
    have hlt : ‖φ (γ u) - φ q‖ < ρ := by
      have h1 : B * u ≤ ρ / 4 := by
        have := mul_le_mul_of_nonneg_left (hur.le.trans hr) hB.le
        rwa [show B * (ρ / (4 * B)) = ρ / 4 by field_simp] at this
      calc ‖φ (γ u) - φ q‖ ≤ ‖φ (γ u) - φ y‖ + ‖φ y - φ q‖ := norm_sub_le_norm_sub_add_norm_sub ..
        _ < ρ := by linarith [hy.2]
    have hcw : ContinuousWithinAt γ (Icc 0 r) u := hcont u ⟨hu0, hur.le⟩
    have hnext : ∀ᶠ v in 𝓝[Icc 0 r] u, γ v ∈ φ.source ∧ ‖φ (γ v) - φ q‖ < ρ := by
      refine Filter.Eventually.and (hcw.preimage_mem_nhdsWithin
        ((isOpen_extChartAt_source q).mem_nhds husrc)) ?_
      have hc : ContinuousWithinAt (fun v => ‖φ (γ v) - φ q‖) (Icc 0 r) u :=
        (((continuousAt_extChartAt' husrc).comp_continuousWithinAt hcw).sub
          continuousWithinAt_const).norm
      exact hc.eventually (eventually_lt_nhds hlt)
    have hnext' : ∀ᶠ v in 𝓝[≥] u, v ∈ Icc 0 r ∧ γ v ∈ φ.source ∧ ‖φ (γ v) - φ q‖ < ρ := by
      have hle : 𝓝[≥] u ≤ 𝓝[Icc 0 r] u := by
        rw [← nhdsWithin_Icc_eq_nhdsGE hur]
        exact nhdsWithin_mono u (Icc_subset_Icc_left hu0)
      exact (Filter.Eventually.and eventually_mem_nhdsWithin hnext).filter_mono hle
    obtain ⟨u', hu', hsub⟩ := mem_nhdsGE_iff_exists_Icc_subset.1 hnext'
    refine mem_of_superset (Ioc_mem_nhdsGT hu') fun v hv => ?_
    have hQv : ∀ z ∈ Icc u v, (φ ∘ γ) z ∈ Q := fun z hz => by
      obtain ⟨-, hs, hd⟩ := hsub ⟨hz.1, hz.2.trans hv.2⟩
      exact ⟨by simpa [dist_eq_norm] using hd.le,
        extChartAt_target_subset_range q (φ.map_source hs)⟩
    have hmove := norm_image_sub_le_of_norm_deriv_le_segment' (C := B)
      (fun z hz => (hderiv z (hsub ⟨hz.1, hz.2.trans hv.2⟩).1
        (hsub ⟨hz.1, hz.2.trans hv.2⟩).2.1).mono fun x hx => (hsub ⟨hx.1, hx.2.trans hv.2⟩).1)
      (fun z hz => hbound _ (hQv z (Ico_subset_Icc_self hz))) v ⟨hv.1.le, le_rfl⟩
    refine ⟨⟨(φ ∘ γ) v, hQv v ⟨hv.1.le, le_rfl⟩, φ.left_inv (hsub ⟨hv.1.le, hv.2⟩).2.1⟩, ?_⟩
    calc ‖φ (γ v) - φ y‖ ≤ ‖φ (γ v) - φ (γ u)‖ + ‖φ (γ u) - φ y‖ :=
          norm_sub_le_norm_sub_add_norm_sub ..
      _ ≤ B * v := by simp only [comp_apply] at hmove; linarith
  refine ⟨fun u hu => ⟨(hCQ _ (hall hu).1).2.1, (hCQ _ (hall hu).1).1⟩,
    (continuousOn_extChartAt q).comp hcont fun u hu => (hCQ _ (hall hu).1).1, fun u hu => ?_,
    fun u hu => (hQ (hCQ _ (hall (Ico_subset_Icc_self hu)).1).2.2).1⟩
  exact (hderiv u (Ico_subset_Icc_self hu)
    (hCQ _ (hall (Ico_subset_Icc_self hu)).1).1).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hu)

/-- **Curves starting nearby stay nearby.** -/
theorem exists_eventually_curve_mem
    (hw : ContMDiff I I.tangent 1 fun x => (⟨x, w x⟩ : TangentBundle I M)) (q : M) {O : Set M}
    (hO : O ∈ 𝓝 q) :
    ∃ δ > (0 : ℝ), ∀ᶠ y in 𝓝 q, ∀ (r : ℝ) (γ : ℝ → M), r ≤ δ →
      IsMIntegralCurveOn γ w (Icc 0 r) → γ 0 = y → ∀ u ∈ Icc 0 r, γ u ∈ O := by
  obtain ⟨V, K, S, δ, hδ, -, h⟩ := exists_chart_stay hw q hO
  exact ⟨δ, hδ, h.mono fun y hy r γ hr hγ h0 u hu => ((hy r γ hr hγ h0).1 u hu).1⟩

/-- **The end point depends continuously on the starting point**, for a uniform time. -/
theorem exists_eventually_curve_endpoint_mem
    (hw : ContMDiff I I.tangent 1 fun x => (⟨x, w x⟩ : TangentBundle I M)) (q : M) :
    ∃ δ > (0 : ℝ), ∀ (r : ℝ) (c : ℝ → M), 0 ≤ r → r ≤ δ → IsMIntegralCurveOn c w (Icc 0 r) →
      c 0 = q → ∀ O ∈ 𝓝 (c r), ∀ᶠ y in 𝓝 q, ∀ γ : ℝ → M, IsMIntegralCurveOn γ w (Icc 0 r) →
        γ 0 = y → γ r ∈ O := by
  obtain ⟨V, K, S, δ, hδ, hlip, h⟩ := exists_chart_stay hw q (univ_mem (f := 𝓝 q))
  refine ⟨δ, hδ, fun r c hr0 hr hc hc0 O hO => ?_⟩
  set φ := extChartAt I q with hφ
  obtain ⟨hcm, hcc, hcd, hcS⟩ := h.self_of_nhds r c hr hc hc0
  have hcr := (hcm r ⟨hr0, le_rfl⟩).2
  obtain ⟨ε, hε, hball⟩ : ∃ ε > 0, Metric.ball (φ (c r)) ε ∩ range I ⊆ φ.symm ⁻¹' O := by
    refine Metric.mem_nhdsWithin_iff.1 ?_
    refine (continuousAt_extChartAt_symm' hcr).continuousWithinAt.preimage_mem_nhdsWithin ?_
    rwa [φ.left_inv hcr]
  have hev : ∀ᶠ y in 𝓝 q, dist (φ (c 0)) (φ y) < ε * Real.exp (-(K * r)) := by
    have hc' : ContinuousAt (fun y => dist (φ (c 0)) (φ y)) q :=
      continuousAt_const.dist (continuousAt_extChartAt q)
    refine hc'.eventually (eventually_lt_nhds ?_)
    show dist (φ (c 0)) (φ q) < _
    rw [hc0, dist_self]
    positivity
  filter_upwards [h, hev] with y hy hd γ hγ hγ0
  obtain ⟨hγm, hγc, hγd, hγS⟩ := hy r γ hr hγ hγ0
  have hle := dist_le_of_trajectories_ODE_of_mem (v := fun _ => V) (s := fun _ => S) (K := K)
    (fun _ _ => hlip) hcc hcd hcS hγc hγd hγS (δ := dist (φ (c 0)) (φ y))
    (by simp [hγ0]) r ⟨hr0, le_rfl⟩
  simp only [comp_apply, sub_zero] at hle
  have hlt : dist (φ (γ r)) (φ (c r)) < ε := by
    rw [dist_comm]
    refine hle.trans_lt ?_
    calc dist (φ (c 0)) (φ y) * Real.exp (K * r)
        < ε * Real.exp (-(K * r)) * Real.exp (K * r) :=
          mul_lt_mul_of_pos_right hd (Real.exp_pos _)
      _ = ε := by rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have := hball ⟨hlt, extChartAt_target_subset_range q
    (φ.map_source (hγm r ⟨hr0, le_rfl⟩).2)⟩
  rwa [mem_preimage, φ.left_inv (hγm r ⟨hr0, le_rfl⟩).2] at this

end Manifold
