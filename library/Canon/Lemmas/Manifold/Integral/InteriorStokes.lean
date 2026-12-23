/-
Stokes' theorem for forms that vanish near the boundary.
-/
import Canon.Lemmas.Manifold.BoundaryTangentFlow
import Canon.Lemmas.Manifold.DifferentialForm.Leibniz
import Canon.Lemmas.Manifold.DifferentialForm.LocalSmooth
import Canon.Lemmas.Manifold.Integral.SupportParametrization
import Canon.Lemmas.Manifold.Integral.VectorSpaceStokes
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Stokes' theorem for forms that vanish near the boundary

* `Manifold.integral_extDeriv_eq_zero_of_forall_mem_interior`: on a compact oriented manifold, the
  integral of the exterior derivative of a smooth form of degree one less than the dimension is
  zero when the coordinates of the support are interior to the images of the charts.
* `Manifold.integral_extDeriv_eq_zero`: on a closed manifold this holds of every such form.
* `Manifold.integral_extDeriv_eq_zero_of_eventually_zero`: on a manifold with boundary it holds of
  a form that vanishes near the boundary.
-/

open scoped Manifold ContDiff Topology
open Module MeasureTheory Set Function Filter

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}

/-- Stokes' theorem for a form with support in one chart, interior to the image of that chart. -/
theorem integral_extDeriv_eq_zero_of_subset_source [CompleteSpace F]
    (o : Orientation I M) (hk : k + 1 = finrank ℝ E)
    {η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] F} (hη : IsSmoothForm I η) {c : M}
    {K : Set M} (hK : IsCompact K) (hKc : K ⊆ (extChartAt I c).source)
    (hKi : ∀ x ∈ K, extChartAt I c x ∈ interior (extChartAt I c).target) (h0 : ∀ x ∉ K, η x = 0) :
    integral I o (extDeriv I η) = 0 := by
  set e := extChartAt I c
  set U := interior e.target
  have hUt : U ⊆ e.target := interior_subset
  have hKU : e '' K ⊆ U := image_subset_iff.2 hKi
  have hC : IsCompact (e '' K) := hK.image_of_continuousOn ((continuousOn_extChartAt c).mono hKc)
  have hrange : ∀ z ∈ U, range I ∈ 𝓝 z := fun z hz =>
    mem_of_superset (mem_interior_iff_mem_nhds.1 hz) (extChartAt_target_subset_range c)
  have hsrc : ∀ z ∈ U, e.symm z ∈ (chartAt H c).source := fun z hz => by
    rw [← extChartAt_source I c]
    exact e.map_target (hUt hz)
  have hg : ∀ z ∈ U, MDifferentiableAt 𝓘(ℝ, E) I e.symm z :=
    fun z hz => (mdifferentiableWithinAt_extChartAt_symm (hUt hz)).mdifferentiableAt (hrange z hz)
  have hDg : ∀ z ∈ U, mfderiv 𝓘(ℝ, E) I e.symm z =
      tangentCoordChange I c (e.symm z) (e.symm z) := fun z hz => by
    have h := mfderivWithin_extChartAt_symm_eq_tangentCoordChange (I := I) (hsrc z hz)
    rw [e.right_inv (hUt hz)] at h
    rw [← h, mfderivWithin_of_mem_nhds (hrange z hz)]
  have hd0 : ∀ x ∉ K, extDeriv I η x = 0 := fun x hx => by
    rw [extDeriv_congr_of_eqOn hK.isClosed.isOpen_compl (η' := 0) h0 hx]
    have h := Manifold.extDeriv_smul (I := I) (0 : ℝ)
      (0 : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] F)
    rw [zero_smul, zero_smul] at h
    exact congrFun h x
  rw [integral_eq_setIntegral_of_null I o hη.extDeriv.continuousInCharts hk
    (finBasis ℝ _) isOpen_interior.measurableSet hg (e.symm.injOn.mono hUt) fun x => ?_]
  swap
  · refine measure_mono_null (fun y hy => ?_) measure_empty
    refine hy.2.2 ?_
    have hyK : (extChartAt I x).symm y ∈ K := by
      by_contra h
      exact hy.2.1 (hd0 _ h)
    exact ⟨_, hKU ⟨_, hyK, rfl⟩, e.left_inv (hKc hyK)⟩
  set ε : E → ℝ := fun z =>
    frameSign (o.toFun (e.symm z)) (chartFrame I c (e.symm z))
  set β := formInChartB I c η
  set γ := U.indicator fun z => ε z • β z
  have hβ0 : ∀ z ∈ e.target, z ∉ e '' K → β z = 0 := fun z hz hzC => by
    have : e.symm z ∉ K := fun h => hzC ⟨_, h, e.right_inv hz⟩
    show ContinuousAlternatingMap.compContinuousLinearMap (η (e.symm z)) _ = 0
    rw [h0 _ this]
    rfl
  have hγ0 : ∀ z ∉ e '' K, γ z = 0 := fun z hz => by
    by_cases hzU : z ∈ U
    · show U.indicator _ z = 0
      rw [indicator_of_mem hzU, hβ0 z (hUt hzU) hz, smul_zero]
    · exact indicator_of_notMem hzU _
  have hloc : ∀ z ∈ U, γ =ᶠ[𝓝 z] fun y => ε z • β y := fun z hz => by
    have h1 : ContinuousAt e.symm z := (hg z hz).continuousAt
    have h2 := frameSign_chartFrame_eventuallyEq I o (e.map_target (hUt hz))
    filter_upwards [h1.eventually h2, isOpen_interior.mem_nhds hz] with y hy hyU
    show U.indicator _ y = _
    rw [indicator_of_mem hyU]
    exact congrArg (· • β y) hy
  have hγ : ContDiff ℝ ∞ γ := by
    refine contDiff_iff_contDiffAt.2 fun z => ?_
    by_cases hz : z ∈ U
    · exact (((hη c).contDiffAt (mem_interior_iff_mem_nhds.1 hz)).const_smul (ε z)
        ).congr_of_eventuallyEq (hloc z hz)
    · have hzC : z ∉ e '' K := fun h => hz (hKU h)
      exact contDiffAt_const.congr_of_eventuallyEq
        (eventually_of_mem (hC.isClosed.isOpen_compl.mem_nhds hzC) hγ0)
  have hγs : HasCompactSupport γ := HasCompactSupport.intro hC hγ0
  set v : Fin (k + 1) → E :=
    fun i => finBasis ℝ _ (Fin.cast hk i)
  have hval : ∀ z ∈ U, ε z • extDeriv I η (e.symm z) (fun i =>
      tangentCoordChange I c (e.symm z) (e.symm z) (v i)) = _root_.extDeriv γ z v := by
    intro z hz
    have hβ : DifferentiableAt ℝ β z :=
      ((hη c).contDiffAt (mem_interior_iff_mem_nhds.1 hz)).differentiableAt (by simp)
    have h1 : _root_.extDeriv γ z = ε z • _root_.extDeriv β z := by
      rw [(hloc z hz).extDeriv_eq]
      simp only [_root_.extDeriv]
      erw [fderiv_const_smul hβ (ε z)]
      exact map_smul (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ
        (E) F) (ε z) (fderiv ℝ β z)
    rw [h1, ContinuousAlternatingMap.smul_apply]
    congr 1
    have h2 := congrArg (fun f : E [⋀^Fin (k + 1)]→L[ℝ] F => f v)
      (formInChart_extDeriv hη c (hUt hz))
    refine h2.trans ?_
    show extDerivWithin β (range I) z v = _
    rw [extDerivWithin, fderivWithin_of_mem_nhds (hrange z hz)]
    rfl
  rw [setIntegral_congr_fun isOpen_interior.measurableSet
    (g := fun z => _root_.extDeriv γ z v) fun z hz => ?_]
  · rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_]
    · exact integral_extDeriv_apply_eq_zero (hγ.of_le (by simp)) hγs v
    · have hev : γ =ᶠ[𝓝 z] fun _ => 0 :=
        eventually_of_mem (hC.isClosed.isOpen_compl.mem_nhds fun h => hz (hKU h)) hγ0
      rw [hev.extDeriv_eq]
      simp [_root_.extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  · rw [hDg z hz]
    exact hval z hz

/-- **Stokes' theorem for forms with interior support.**  If the coordinates of the closure of the
set where `η` is nonzero are interior to the images of the charts, then `∫ dη = 0`. -/
theorem integral_extDeriv_eq_zero_of_forall_mem_interior [CompleteSpace F]
    (o : Orientation I M) (hk : k + 1 = finrank ℝ E)
    {η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] F} (hη : IsSmoothForm I η)
    (hb : ∀ c : M, ∀ x ∈ (extChartAt I c).source ∩ closure {y : M | η y ≠ 0},
      extChartAt I c x ∈ interior (extChartAt I c).target) :
    integral I o (extDeriv I η) = 0 := by
  classical
  set ρ := (chartPartition I M).1
  have hsub : ρ.toPartitionOfUnity.IsSubordinate fun c : M => (extChartAt I c).source :=
    chartPartition_isSubordinate I
  set S := (ρ.locallyFinite.finite_nonempty_of_compact).toFinset
  set ζ : M → (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] F := fun c x => ρ c x • η x
  have hζ : ∀ c, IsSmoothForm I (ζ c) := fun c =>
    IsSmoothForm.bilinear_comp (ContinuousLinearMap.lsmul ℝ ℝ) (ρ c).contMDiff hη
  have hsupp : IsClosed (closure {x : M | η x ≠ 0}) := isClosed_closure
  have hone : ∀ c, integral I o (extDeriv I (ζ c)) = 0 := fun c => by
    refine integral_extDeriv_eq_zero_of_subset_source o hk (hζ c) (c := c)
      (((isClosed_tsupport (ρ c)).inter hsupp).isCompact) (inter_subset_left.trans (hsub c))
      (fun x hx => hb c x ⟨hsub c hx.1, hx.2⟩) fun x hx => ?_
    by_cases h1 : ρ c x = 0
    · show ρ c x • η x = 0
      rw [h1, zero_smul]
    · have h2 : η x = 0 := by
        by_contra h2
        exact hx ⟨subset_tsupport _ h1, subset_closure h2⟩
      show ρ c x • η x = 0
      rw [h2, smul_zero]
  have hsum : ∀ T : Finset M, IsSmoothForm I (∑ c ∈ T, ζ c) ∧
      integral I o (extDeriv I (∑ c ∈ T, ζ c)) = 0 := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      refine ⟨by simpa using isSmoothForm_zero, ?_⟩
      have h := Manifold.extDeriv_smul (I := I) (0 : ℝ)
        (0 : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] F)
      rw [zero_smul, zero_smul] at h
      rw [Finset.sum_empty, h]
      rw [Manifold.integral, dif_pos hk]
      refine finsum_eq_zero_of_forall_eq_zero fun c => ?_
      refine setIntegral_eq_zero_of_forall_eq_zero fun y _ => ?_
      exact smul_zero _
    | insert c T hc ih =>
      rw [Finset.sum_insert hc]
      refine ⟨(hζ c).add ih.1, ?_⟩
      have h : extDeriv I (ζ c + ∑ d ∈ T, ζ d) =
          fun x => extDeriv I (ζ c) x + extDeriv I (∑ d ∈ T, ζ d) x :=
        funext fun x => extDeriv_add_apply ((hζ c).differentiableWithinAt x)
          (ih.1.differentiableWithinAt x)
      rw [h, integral_add_of_continuousInCharts I o (hζ c).extDeriv.continuousInCharts
        ih.1.extDeriv.continuousInCharts hk, hone c, ih.2,
        add_zero]
  have htot : η = ∑ c ∈ S, ζ c := by
    funext x
    rw [Finset.sum_apply]
    show η x = ∑ c ∈ S, ρ c x • η x
    have hone' : ∑ᶠ c, ρ c x = 1 := ρ.sum_eq_one (mem_univ x)
    rw [← Finset.sum_smul, ← finsum_eq_sum_of_support_subset (s := S) _ (fun c hc =>
      (Set.Finite.mem_toFinset _).2 ⟨x, hc⟩), hone', one_smul]
  rw [htot]
  exact (hsum S).2

/-- **Stokes' theorem on a closed manifold.** -/
theorem integral_extDeriv_eq_zero [CompleteSpace F] [I.Boundaryless] (o : Orientation I M)
    (hk : k + 1 = finrank ℝ E)
    {η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] F} (hη : IsSmoothForm I η) :
    integral I o (extDeriv I η) = 0 :=
  integral_extDeriv_eq_zero_of_forall_mem_interior o hk hη fun c x hx => by
    rw [(isOpen_extChartAt_target c).interior_eq]
    exact (extChartAt I c).map_source hx.1

section HalfSpace

variable {n : ℕ} [NeZero n] {N : Type*} [TopologicalSpace N] [T2Space N] [CompactSpace N]
  [ChartedSpace (EuclideanHalfSpace n) N] [IsManifold (𝓡∂ n) ∞ N]

omit [T2Space N] [CompactSpace N] in
/-- The coordinates of a point off the boundary are interior to the image of the chart. -/
theorem mem_interior_target {c x : N} (hx : x ∈ (extChartAt (𝓡∂ n) c).source)
    (hxb : x ∉ (𝓡∂ n).boundary N) :
    extChartAt (𝓡∂ n) c x ∈ interior (extChartAt (𝓡∂ n) c).target := by
  have h0 : extChartAt (𝓡∂ n) c x 0 ≠ 0 := fun h =>
    hxb ((isBoundaryPoint_iff_extChartAt_apply_zero hx).2 h)
  have hr : range (𝓡∂ n) ∈ 𝓝 (extChartAt (𝓡∂ n) c x) := by
    rw [← mem_interior_iff_mem_nhds, interior_range_modelWithCornersEuclideanHalfSpace]
    exact lt_of_le_of_ne (zero_le_extChartAt_apply_zero c x) (Ne.symm h0)
  rw [mem_interior_iff_mem_nhds, ← nhdsWithin_eq_nhds.2 hr]
  exact extChartAt_target_mem_nhdsWithin' hx

/-- **Stokes' theorem for forms that vanish near the boundary.** -/
theorem integral_extDeriv_eq_zero_of_eventually_zero [CompleteSpace F]
    (o : Orientation (𝓡∂ n) N) (hk : k + 1 = n)
    {η : (x : N) → TangentSpace (𝓡∂ n) x [⋀^Fin k]→L[ℝ] F} (hη : IsSmoothForm (𝓡∂ n) η)
    (hb : ∀ x ∈ (𝓡∂ n).boundary N, ∀ᶠ y in 𝓝 x, η y = 0) :
    integral (𝓡∂ n) o (extDeriv (𝓡∂ n) η) = 0 := by
  refine integral_extDeriv_eq_zero_of_forall_mem_interior o
    (by rw [finrank_euclideanSpace_fin, hk]) hη fun c x hx => mem_interior_target hx.1 fun hxb => ?_
  obtain ⟨y, hy, hy'⟩ := mem_closure_iff_nhds.1 hx.2 _ (hb x hxb)
  exact hy' hy

end HalfSpace

end Manifold
