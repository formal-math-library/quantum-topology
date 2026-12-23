/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Manifold.DifferentialForm.Basic
import Canon.Manifold.SmoothFormTopology
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# One-forms along a curve depend continuously on the form

If one-forms converge in the smooth topology, their values on the velocities of a smooth curve
converge uniformly on compact sets of times.

## Main result

* `Manifold.eventually_forall_norm_velocity_sub_lt`
-/

open Bundle Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A form read in a chart has on the coordinates of vectors the value of the form on them. -/
theorem formInChartB_extChartAt {k : ℕ} (η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V)
    {x₀ x : M} (hx : x ∈ (extChartAt I x₀).source) (v : Fin k → TangentSpace I x) :
    formInChartB I x₀ η (extChartAt I x₀ x) (fun i => tangentCoordChange I x x₀ x (v i)) =
      η x v := by
  have key : ∀ y : M, y = x → (η y fun i => tangentCoordChange I x₀ y y
      (tangentCoordChange I x x₀ x (v i))) = η x v := by
    rintro y rfl
    refine congrArg (η y) (funext fun i => ?_)
    have hy := mem_extChartAt_source (I := I) y
    exact (tangentCoordChange_comp (v := @id E (v i)) ⟨⟨hy, hx⟩, hy⟩).trans
      (tangentCoordChange_self hy)
  exact key _ ((extChartAt I x₀).left_inv hx)

/-- Forms near a form in the smooth topology are uniformly near it on compact sets of a chart. -/
theorem eventually_forall_norm_formInChartB_sub_lt {k : ℕ}
    (η₀ : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V) (x₀ : M) {K : Set E} (hK : IsCompact K)
    (hKs : K ⊆ (extChartAt I x₀).target) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ η in @nhds _ (smoothFormTopology I M V k) η₀, ∀ z ∈ K,
      ‖formInChartB I x₀ η z - formInChartB I x₀ η₀ z‖ < ε := by
  let := smoothFormTopology I M V k
  have h1 : Continuous fun η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V =>
      UniformOnFun.ofFun {K | IsCompact K ∧ K ⊆ (extChartAt I x₀).target}
        (iteratedFDerivWithin ℝ 0 (formInChartB I x₀ η) (extChartAt I x₀).target) :=
    continuous_iInf_dom (i := x₀) (continuous_iInf_dom (i := 0) continuous_induced_dom)
  have h2 := UniformOnFun.tendsto_iff_tendstoUniformlyOn.1 (h1.tendsto η₀) K ⟨hK, hKs⟩
  have h3 := (Metric.tendstoUniformlyOn_iff
    (α := ContinuousMultilinearMap ℝ (fun _ : Fin 0 => E) (E [⋀^Fin k]→L[ℝ] V))).1 h2 ε hε
  filter_upwards [h3] with η hη z hz
  have h4 : dist (iteratedFDerivWithin ℝ 0 (formInChartB I x₀ η₀) (extChartAt I x₀).target z)
    (iteratedFDerivWithin ℝ 0 (formInChartB I x₀ η) (extChartAt I x₀).target z) < ε := hη z hz
  rw [iteratedFDerivWithin_zero_eq_comp, iteratedFDerivWithin_zero_eq_comp, Function.comp_apply,
    Function.comp_apply, LinearIsometryEquiv.dist_map, dist_comm, dist_eq_norm] at h4
  exact h4

/-- **One-forms along a curve.**  Forms near a form in the smooth topology are uniformly near it on
the velocities of a smooth curve at the times of a compact set. -/
theorem eventually_forall_norm_velocity_sub_lt {c : ℝ → M} (hc : ContMDiff 𝓘(ℝ, ℝ) I ∞ c)
    (η₀ : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] V) {K : Set ℝ} (hK : IsCompact K) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ η in @nhds _ (smoothFormTopology I M V 1) η₀, ∀ t ∈ K,
      ‖η (c t) ![mfderiv 𝓘(ℝ, ℝ) I c t (1 : ℝ)] -
        η₀ (c t) ![mfderiv 𝓘(ℝ, ℝ) I c t (1 : ℝ)]‖ < ε := by
  refine hK.induction_on (p := fun S => ∀ᶠ η in @nhds _ (smoothFormTopology I M V 1) η₀, ∀ t ∈ S,
      ‖η (c t) ![mfderiv 𝓘(ℝ, ℝ) I c t (1 : ℝ)] -
        η₀ (c t) ![mfderiv 𝓘(ℝ, ℝ) I c t (1 : ℝ)]‖ < ε)
    (by simp) (fun s s' hs h' => h'.mono fun i hi p hp => hi p (hs hp))
    (fun s s' hs hs' => (hs.and hs').mono fun i hi p hp => hp.elim (hi.1 p) (hi.2 p))
    fun t₀ _ => ?_
  set x₀ := c t₀ with hx₀
  -- the velocities in the chart
  set w : ℝ → E := fun t => tangentCoordChange I (c t) x₀ (c t) (mfderiv 𝓘(ℝ, ℝ) I c t (1 : ℝ))
    with hw
  have hO : IsOpen (c ⁻¹' (extChartAt I x₀).source) :=
    (isOpen_extChartAt_source x₀).preimage hc.continuous
  have hwc : ContinuousOn w (c ⁻¹' (extChartAt I x₀).source) := by
    have h1 : Continuous fun t : ℝ =>
        (⟨c t, mfderiv 𝓘(ℝ, ℝ) I c t (1 : ℝ)⟩ : TangentBundle I M) :=
      (hc.continuous_tangentMap (by simp)).comp
        (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).symm.continuous |>.comp
          (f := fun t : ℝ => (t, (1 : ℝ))) (by fun_prop)
    have h2 := (trivializationAt E (TangentSpace I) x₀).continuousOn.comp h1.continuousOn
      (s := c ⁻¹' (extChartAt I x₀).source) fun t ht => by
        rw [Trivialization.mem_source, TangentBundle.trivializationAt_baseSet,
          ← extChartAt_source I]
        exact ht
    exact continuous_snd.comp_continuousOn h2
  obtain ⟨r, hr, hrO⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (hO.mem_nhds (mem_extChartAt_source (I := I) x₀))
  obtain ⟨C, hC⟩ := (isCompact_closedBall t₀ r).exists_bound_of_continuousOn (hwc.mono hrO)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC t₀ (Metric.mem_closedBall_self hr.le))
  refine ⟨Metric.closedBall t₀ r, mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds t₀ hr), ?_⟩
  filter_upwards [eventually_forall_norm_formInChartB_sub_lt η₀ x₀
    ((isCompact_closedBall t₀ r).image_of_continuousOn
      ((continuousOn_extChartAt x₀).comp hc.continuous.continuousOn hrO))
    (image_subset_iff.2 fun t ht => (extChartAt I x₀).map_source (hrO ht))
    (ε := ε / (C + 1)) (by positivity)] with η hη t ht
  have h1 := hη _ (mem_image_of_mem _ ht)
  have hv : ∀ η' : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] V,
      η' (c t) ![mfderiv 𝓘(ℝ, ℝ) I c t (1 : ℝ)] =
        formInChartB I x₀ η' (extChartAt I x₀ (c t)) ![w t] := fun η' => by
    refine (formInChartB_extChartAt η' (hrO ht) ![mfderiv 𝓘(ℝ, ℝ) I c t (1 : ℝ)]).symm.trans
      (congrArg _ (funext fun i => ?_))
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rfl
  rw [hv, hv, ← ContinuousAlternatingMap.sub_apply]
  refine (ContinuousAlternatingMap.le_opNorm _ _).trans_lt ?_
  rw [Fin.prod_univ_one]
  calc _ ≤ ε / (C + 1) * C := mul_le_mul h1.le (hC t ht) (norm_nonneg _) (by positivity)
    _ < ε := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith

end Manifold
