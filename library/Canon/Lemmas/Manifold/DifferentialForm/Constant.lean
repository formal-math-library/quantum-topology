/-
Closed functions on a connected manifold are constant; forms above the dimension vanish; one-forms
on the line have primitives.
-/
import Canon.Lemmas.Manifold.DifferentialForm.ChartIndependence
import Canon.Lemmas.Manifold.DifferentialForm.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Constant functions, forms above the dimension, primitives on the line

A form of degree zero on a manifold is a function (`Manifold.eq_constOfIsEmpty`).  This file
proves that a smooth function whose exterior derivative vanishes is locally constant
(`Manifold.eventually_eq_of_extDeriv_eq_zero`), hence constant on a connected manifold
(`Manifold.eq_of_extDeriv_eq_zero`), that constant functions are smooth with zero exterior
derivative, that every form of degree larger than the dimension of the manifold vanishes
(`Manifold.eq_zero_of_finrank_lt`), and that every smooth one-form on the real line is the
exterior derivative of its primitive (`Manifold.extDeriv_primitive`).
-/

open Set Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [IsManifold I ∞ M] in
/-- A form of degree zero is the form of the function of its values. -/
theorem eq_constOfIsEmpty (η : (x : M) → TangentSpace I x [⋀^Fin 0]→L[ℝ] V) :
    η = fun x => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I x) (Fin 0)
      (η x ![]) := by
  funext x
  ext v
  have hv : v = ![] := Subsingleton.elim _ _
  rw [hv]
  rfl

/-- A smooth function whose exterior derivative vanishes is locally constant: near every point
the form of degree zero takes the value it has at that point. -/
theorem eventually_eq_of_extDeriv_eq_zero {η : (x : M) → TangentSpace I x [⋀^Fin 0]→L[ℝ] V}
    (hη : IsSmoothForm I η) (hd : extDeriv I η = 0) (x₀ : M) :
    ∀ᶠ y in 𝓝 x₀, η y ![] = η x₀ ![] := by
  set ηc : E → E [⋀^Fin 0]→L[ℝ] V := formInChartB I x₀ η with hηc
  set z₀ : E := extChartAt I x₀ x₀ with hz₀
  -- the derivative of the form read in the chart vanishes on the image of the chart
  have hder : ∀ z ∈ (extChartAt I x₀).target, fderivWithin ℝ ηc (range I) z = 0 := by
    intro z hz
    have h1 : extDerivWithin ηc (range I) z = 0 := by
      rw [← formInChart_extDeriv hη x₀ hz, hd, formInChart_zero]
      rfl
    ext v w
    have h2 := congrArg (fun F : E [⋀^Fin 1]→L[ℝ] V => F ![v]) h1
    have hw : w = Fin.removeNth (0 : Fin 1) ![v] := Subsingleton.elim _ _
    simpa [extDerivWithin, ContinuousAlternatingMap.alternatizeUncurryFin_apply, hw] using h2
  -- a convex neighbourhood of the coordinates of `x₀` inside the image of the chart
  obtain ⟨ε, hε, hball⟩ : ∃ ε > 0, Metric.ball z₀ ε ∩ range I ⊆ (extChartAt I x₀).target :=
    Metric.mem_nhdsWithin_iff.mp (extChartAt_target_mem_nhdsWithin x₀)
  set S : Set E := Metric.ball z₀ ε ∩ range I with hS
  have hSconv : Convex ℝ S := (convex_ball _ _).inter I.convex_range
  have hz₀S : z₀ ∈ S := ⟨Metric.mem_ball_self hε, mem_range_self _⟩
  have hdiff : DifferentiableOn ℝ ηc S := fun z hz =>
    (hη.differentiableWithinAt_of_mem_target x₀ (hball hz)).mono inter_subset_right
  have hder' : ∀ z ∈ S, fderivWithin ℝ ηc S z = 0 := by
    intro z hz
    have hu : UniqueDiffWithinAt ℝ S z := by
      rw [hS, inter_comm]
      exact (I.uniqueDiffOn z hz.2).inter (Metric.isOpen_ball.mem_nhds hz.1)
    rw [fderivWithin_subset inter_subset_right hu
      (hη.differentiableWithinAt_of_mem_target x₀ (hball hz)), hder z (hball hz)]
  have hconst : ∀ z ∈ S, ηc z = ηc z₀ := fun z hz =>
    hSconv.is_const_of_fderivWithin_eq_zero hdiff hder' hz hz₀S
  -- transfer to the manifold
  have hU : (extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' Metric.ball z₀ ε ∈ 𝓝 x₀ :=
    Filter.inter_mem (extChartAt_source_mem_nhds x₀)
      ((continuousAt_extChartAt' (mem_extChartAt_source x₀)).preimage_mem_nhds
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε)))
  filter_upwards [hU] with y hy
  have hyS : extChartAt I x₀ y ∈ S := ⟨hy.2, mem_range_self _⟩
  have key : ∀ p ∈ (extChartAt I x₀).source, ηc (extChartAt I x₀ p) ![] = η p ![] := by
    intro p hp
    rw [hηc, formInChart_apply, (extChartAt I x₀).left_inv hp]
    congr 1
    exact Subsingleton.elim _ _
  rw [← key y hy.1, ← key x₀ (mem_extChartAt_source x₀), hconst _ hyS]

/-- On a connected manifold, a smooth function whose exterior derivative vanishes is constant. -/
theorem eq_of_extDeriv_eq_zero [PreconnectedSpace M]
    {η : (x : M) → TangentSpace I x [⋀^Fin 0]→L[ℝ] V}
    (hη : IsSmoothForm I η) (hd : extDeriv I η = 0) (x y : M) : η x ![] = η y ![] := by
  have hloc : IsLocallyConstant fun p : M => η p ![] :=
    (IsLocallyConstant.iff_eventually_eq _).mpr fun p =>
      eventually_eq_of_extDeriv_eq_zero hη hd p
  exact hloc.apply_eq_of_preconnectedSpace x y

/-- The form of degree zero given by a constant function is smooth. -/
theorem isSmoothForm_constOfIsEmpty_const (c : V) :
    IsSmoothForm I
      (fun x : M => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I x) (Fin 0) c) :=
  (isSmoothForm_constOfIsEmpty_iff fun _ : M => c).mpr contMDiff_const

/-- The exterior derivative of a constant function vanishes. -/
theorem extDeriv_constOfIsEmpty_const (c : V) :
    extDeriv I (fun x : M =>
      ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I x) (Fin 0) c) = 0 := by
  funext x
  change extDerivWithin (formInChartB I x
    (fun x : M => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I x) (Fin 0) c))
      (range I) (extChartAt I x x) = 0
  rw [formInChart_constOfIsEmpty]
  ext v
  simp [extDerivWithin, ContinuousAlternatingMap.alternatizeUncurryFin_apply]

/-- On a vector space of dimension less than `k`, every alternating map of `k` variables
vanishes. -/
theorem _root_.ContinuousAlternatingMap.eq_zero_of_finrank_lt [FiniteDimensional ℝ E] {k : ℕ}
    (hk : Module.finrank ℝ E < k) (a : E [⋀^Fin k]→L[ℝ] V) : a = 0 := by
  ext v
  have hdep : ¬ LinearIndependent ℝ v := by
    intro h
    have := h.fintype_card_le_finrank
    simp at this
    exact hk.not_ge this
  exact a.toAlternatingMap.map_linearDependent v hdep

omit [IsManifold I ∞ M] in
/-- On a manifold of dimension less than `k`, every form of degree `k` vanishes. -/
theorem eq_zero_of_finrank_lt [FiniteDimensional ℝ E] {k : ℕ} (hk : Module.finrank ℝ E < k)
    (η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V) : η = 0 := by
  funext x
  exact ContinuousAlternatingMap.eq_zero_of_finrank_lt (E := E) hk (η x)

/-! ### Primitives on the real line -/

/-- The coefficient of a smooth one-form on the real line is a smooth function. -/
theorem IsSmoothForm.contDiff_apply_one
    {η : (x : ℝ) → TangentSpace 𝓘(ℝ, ℝ) x [⋀^Fin 1]→L[ℝ] V} (hη : IsSmoothForm 𝓘(ℝ, ℝ) η) :
    ContDiff ℝ ∞ fun s : ℝ => η s ![(1 : ℝ)] :=
  (ContinuousAlternatingMap.apply ℝ ℝ V ![(1 : ℝ)]).contDiff.comp
    ((isSmoothForm_self_iff (E := ℝ) (V := V) (k := 1) η).mp hη)

/-- A one-form on the real line is determined by its coefficient. -/
theorem apply_eq_smul_apply_one (η : (x : ℝ) → TangentSpace 𝓘(ℝ, ℝ) x [⋀^Fin 1]→L[ℝ] V)
    (s v : ℝ) : η s ![v] = v • η s ![(1 : ℝ)] := by
  have h := (show ℝ [⋀^Fin 1]→L[ℝ] V from η s).map_update_smul ![(1 : ℝ)] 0 v 1
  have h1 : Function.update ![(1 : ℝ)] 0 (v • (1 : ℝ)) = ![v] := by
    funext i
    fin_cases i
    simp
  have h2 : Function.update ![(1 : ℝ)] 0 (1 : ℝ) = ![(1 : ℝ)] := by
    funext i
    fin_cases i
    simp
  rw [h1, h2] at h
  exact h

/-- Every smooth one-form on the real line is the exterior derivative of a smooth function, its
primitive `t ↦ ∫ s in 0..t, η s 1`. -/
theorem extDeriv_primitive [CompleteSpace V]
    {η : (x : ℝ) → TangentSpace 𝓘(ℝ, ℝ) x [⋀^Fin 1]→L[ℝ] V} (hη : IsSmoothForm 𝓘(ℝ, ℝ) η) :
    ContDiff ℝ ∞ (fun t : ℝ => ∫ s in (0 : ℝ)..t, η s ![(1 : ℝ)]) ∧
      extDeriv 𝓘(ℝ, ℝ) (fun t : ℝ => ContinuousAlternatingMap.constOfIsEmpty ℝ
        (TangentSpace 𝓘(ℝ, ℝ) t) (Fin 0) (∫ s in (0 : ℝ)..t, η s ![(1 : ℝ)])) = η := by
  have hg : ContDiff ℝ ∞ fun s : ℝ => η s ![(1 : ℝ)] := hη.contDiff_apply_one
  have hder : ∀ t : ℝ, HasDerivAt (fun t : ℝ => ∫ s in (0 : ℝ)..t, η s ![(1 : ℝ)])
      (η t ![(1 : ℝ)]) t := fun t =>
    (hg.continuous.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hF : ContDiff ℝ ∞ (fun t : ℝ => ∫ s in (0 : ℝ)..t, η s ![(1 : ℝ)]) := by
    rw [contDiff_infty_iff_deriv]
    refine ⟨fun t => (hder t).differentiableAt, ?_⟩
    have : deriv (fun t : ℝ => ∫ s in (0 : ℝ)..t, η s ![(1 : ℝ)]) = fun s : ℝ => η s ![(1 : ℝ)] :=
      funext fun t => (hder t).deriv
    rw [this]
    exact hg
  refine ⟨hF, ?_⟩
  funext t
  refine ContinuousAlternatingMap.ext fun v => ?_
  have hv : v = ![v 0] := by
    funext i
    fin_cases i
    rfl
  rw [hv, extDeriv_constOfIsEmpty_apply _ t
    (hF.contMDiff.mdifferentiableAt (by simp)) (v 0), mfderiv_eq_fderiv]
  change fderiv ℝ (fun t : ℝ => ∫ s in (0 : ℝ)..t, η s ![(1 : ℝ)]) t (v 0) = η t ![v 0]
  rw [(hder t).hasFDerivAt.fderiv, apply_eq_smul_apply_one η t (v 0)]
  rfl

/-- The primitive of a one-form on the real line takes its values in every complemented
subspace that contains the values of the form: here for a continuous linear map `P` fixing the
values of the form. -/
theorem primitive_map_eq [CompleteSpace V]
    {η : (x : ℝ) → TangentSpace 𝓘(ℝ, ℝ) x [⋀^Fin 1]→L[ℝ] V} (hη : IsSmoothForm 𝓘(ℝ, ℝ) η)
    (P : V →L[ℝ] V) (hP : ∀ s : ℝ, P (η s ![(1 : ℝ)]) = η s ![(1 : ℝ)]) (t : ℝ) :
    P (∫ s in (0 : ℝ)..t, η s ![(1 : ℝ)]) = ∫ s in (0 : ℝ)..t, η s ![(1 : ℝ)] := by
  rw [← P.intervalIntegral_comp_comm (hη.contDiff_apply_one.continuous.intervalIntegrable 0 t)]
  exact intervalIntegral.integral_congr fun s _ => hP s

end Manifold
