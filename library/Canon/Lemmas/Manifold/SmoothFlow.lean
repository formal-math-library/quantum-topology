/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/Geometry/Manifold/IntegralCurve/ExistUnique.lean
  Copyright (c) 2023 Winston Yin. Authors: Winston Yin
Mathlib/Geometry/Manifold/IntegralCurve/UniformTime.lean
  Copyright (c) 2023 Winston Yin. Authors: Winston Yin
-/
import Canon.Lemmas.Analysis.SmoothFlow
import Canon.Lemmas.Manifold.IntegralCurve.Compact

/-!
# The flow of a compactly supported vector field on a manifold with boundary

A smooth vector field `v` on a Hausdorff manifold `M`, possibly with boundary, which vanishes
outside a compact set `K` of interior points has a global flow `Θ : ℝ → M → M`: a one-parameter
group of maps, smooth in time and point together, whose orbits are the integral curves of `v`.

## Method

* *Constancy.*  An integral curve is constant as long as it is in an open set on which the field
  vanishes (`Manifold.eq_of_isMIntegralCurveOn_Ioo_of_eq_zero`).  Hence an integral curve which
  starts outside `K` is constant and one which starts in `K` stays in `K`, and integral curves on
  open intervals are determined by one value
  (`Manifold.eqOn_of_isMIntegralCurveOn_Ioo_of_eq_zero`), although Mathlib's uniqueness theorem
  is only available at interior points.
* *Uniform time.*  Mathlib's uniform time lemma is stated for manifolds without boundary, where
  the boundary is only used through the uniqueness of integral curves;
  `Manifold.exists_isMIntegralCurve_of_isMIntegralCurveOn_of_eqOn` is the same lemma with
  uniqueness as a hypothesis.
* *Local flows.*  In the chart at an interior point the field is a smooth map on an open subset
  of the model vector space; multiplied by a bump function it is a compactly supported smooth
  field, whose flow is smooth in time and point (`SmoothFlow.exists_contDiff_flow`).  For a short
  time and near the point this flow stays where the bump function is `1`, so read on the manifold
  it is a smooth local flow of `v` (`Manifold.exists_local_flow`).
* *Globalisation.*  By compactness of `K` the local flows exist for a uniform time `ε`, which
  gives global integral curves and smoothness of `Θ` on `(-ε, ε) × M`; the group law
  `Θ (t, x) = Θ (t - s, Θ (s, x))` then gives smoothness for all times.

## Main result

* `Manifold.exists_contMDiff_flow`: the global smooth flow.
-/

open scoped Topology Manifold ContDiff
open Set Function

namespace Manifold

section Constant

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {v : (x : M) → TangentSpace I x} {γ γ' : ℝ → M} {a b t₀ : ℝ}

/-- An integral curve is constant near a time at which it is at a point near which the vector
field vanishes. -/
theorem eventually_eq_of_isMIntegralCurveAt_of_eventually_eq_zero
    (hγ : IsMIntegralCurveAt γ v t₀) (h0 : ∀ᶠ x in 𝓝 (γ t₀), v x = 0) :
    ∀ᶠ t in 𝓝 t₀, γ t = γ t₀ := by
  have h1 : ∀ᶠ t in 𝓝 t₀, γ t ∈ (extChartAt I (γ t₀)).source :=
    hγ.continuousAt (extChartAt_source_mem_nhds (γ t₀))
  have h2 := hγ.eventually_hasDerivAt
  have h3 : ∀ᶠ t in 𝓝 t₀, v (γ t) = 0 := hγ.continuousAt.eventually h0
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and (h2.and h3))
  have hd : ∀ t ∈ Metric.ball t₀ ε, HasDerivAt (extChartAt I (γ t₀) ∘ γ) 0 t := by
    intro t ht
    obtain ⟨-, ht2, ht3⟩ := hball t ht
    rw [ht3] at ht2
    exact ht2.congr_deriv (ContinuousLinearMap.map_zero _)
  have hconst : ∀ t ∈ Metric.ball t₀ ε,
      (extChartAt I (γ t₀) ∘ γ) t = (extChartAt I (γ t₀) ∘ γ) t₀ := fun t ht =>
    Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball t₀ ε).isPreconnected
      (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt)
      (fun s hs => (hd s hs).deriv) ht (Metric.mem_ball_self hε)
  filter_upwards [Metric.ball_mem_nhds t₀ hε] with t ht
  exact (extChartAt I (γ t₀)).injOn (hball t ht).1 (mem_extChartAt_source (γ t₀)) (hconst t ht)

variable [T2Space M]

/-- An integral curve on an open interval which meets an open set where the vector field
vanishes is constant. -/
theorem eq_of_isMIntegralCurveOn_Ioo_of_eq_zero (hγ : IsMIntegralCurveOn γ v (Ioo a b))
    (ht₀ : t₀ ∈ Ioo a b) {U : Set M} (hU : IsOpen U) (hv0 : ∀ x ∈ U, v x = 0) (hx : γ t₀ ∈ U)
    {t : ℝ} (ht : t ∈ Ioo a b) : γ t = γ t₀ := by
  suffices hsub : Ioo a b ⊆ {t | γ t = γ t₀} ∩ Ioo a b from (hsub ht).1
  refine isPreconnected_Ioo.subset_of_closure_inter_subset ?_ ⟨t₀, ht₀, rfl, ht₀⟩ ?_
  · rw [isOpen_iff_mem_nhds]
    rintro t₁ ⟨ht₁, ht₁'⟩
    have hmem := Ioo_mem_nhds ht₁'.1 ht₁'.2
    have hev := eventually_eq_of_isMIntegralCurveAt_of_eventually_eq_zero
      (hγ.isMIntegralCurveAt hmem)
      (Filter.eventually_of_mem (hU.mem_nhds (by rw [ht₁]; exact hx)) hv0)
    filter_upwards [hev, hmem] with s hs hs'
    exact ⟨hs.trans ht₁, hs'⟩
  · rintro s ⟨hs, hs'⟩
    refine ⟨?_, hs'⟩
    have hc : ContinuousAt γ s :=
      (hγ.continuousWithinAt hs').continuousAt (Ioo_mem_nhds hs'.1 hs'.2)
    have h1 := mem_closure_image hc hs
    have h2 : γ '' ({t | γ t = γ t₀} ∩ Ioo a b) ⊆ {γ t₀} := by
      rintro _ ⟨r, ⟨hr, -⟩, rfl⟩
      exact hr
    exact (closure_minimal h2 isClosed_singleton) h1

/-- An integral curve on an open interval of a vector field vanishing off a closed set `K`
which is in `K` at some time is in `K` at all times. -/
theorem mem_of_isMIntegralCurveOn_Ioo_of_eq_zero {K : Set M} (hK : IsClosed K)
    (hsupp : ∀ x, x ∉ K → v x = 0) (hγ : IsMIntegralCurveOn γ v (Ioo a b)) (ht₀ : t₀ ∈ Ioo a b)
    (hx : γ t₀ ∈ K) {t : ℝ} (ht : t ∈ Ioo a b) : γ t ∈ K := by
  by_contra hxt
  have h := eq_of_isMIntegralCurveOn_Ioo_of_eq_zero hγ ht hK.isOpen_compl hsupp hxt ht₀
  exact hxt (h ▸ hx)

/-- Uniqueness of integral curves on open intervals for a `C¹` vector field which vanishes off
a closed set of interior points (the manifold may have boundary). -/
theorem eqOn_of_isMIntegralCurveOn_Ioo_of_eq_zero {K : Set M}
    (hv : ContMDiff I I.tangent 1 (fun x => (⟨x, v x⟩ : TangentBundle I M))) (hK : IsClosed K)
    (hKint : ∀ x ∈ K, I.IsInteriorPoint x) (hsupp : ∀ x, x ∉ K → v x = 0)
    (ht₀ : t₀ ∈ Ioo a b) (hγ : IsMIntegralCurveOn γ v (Ioo a b))
    (hγ' : IsMIntegralCurveOn γ' v (Ioo a b)) (h : γ t₀ = γ' t₀) : EqOn γ γ' (Ioo a b) := by
  by_cases hx : γ t₀ ∈ K
  · exact isMIntegralCurveOn_Ioo_eqOn_of_contMDiff ht₀
      (fun t ht => hKint _ (mem_of_isMIntegralCurveOn_Ioo_of_eq_zero hK hsupp hγ ht₀ hx ht))
      hv hγ hγ' h
  · intro t ht
    rw [eq_of_isMIntegralCurveOn_Ioo_of_eq_zero hγ ht₀ hK.isOpen_compl hsupp hx ht,
      eq_of_isMIntegralCurveOn_Ioo_of_eq_zero hγ' ht₀ hK.isOpen_compl hsupp (h ▸ hx) ht, h]

end Constant

section UniformTime

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {v : (x : M) → TangentSpace I x} {γ γ' : ℝ → M}

/-- If integral curves of `v` on open intervals are determined by one value, then a point which
is the starting point of integral curves on all intervals `(-a, a)` is the starting point of a
global integral curve. -/
theorem exists_isMIntegralCurve_of_forall_exists_isMIntegralCurveOn_Ioo
    (huniq : ∀ (γ γ' : ℝ → M) (a b t₀ : ℝ), t₀ ∈ Ioo a b → IsMIntegralCurveOn γ v (Ioo a b) →
      IsMIntegralCurveOn γ' v (Ioo a b) → γ t₀ = γ' t₀ → EqOn γ γ' (Ioo a b)) {x : M}
    (h : ∀ a : ℝ, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurveOn γ v (Ioo (-a) a)) :
    ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ v := by
  choose γ hγx hγ using h
  have key : ∀ {a a' : ℝ}, 0 < a' → a' ≤ a → EqOn (γ a') (γ a) (Ioo (-a') a') :=
    fun {a a'} hpos hle => huniq _ _ _ _ 0 ⟨neg_lt_zero.mpr hpos, hpos⟩ (hγ a')
      ((hγ a).mono (Ioo_subset_Ioo (by linarith) hle)) (by rw [hγx a, hγx a'])
  refine ⟨fun t ↦ γ (|t| + 1) t, hγx (|0| + 1), fun t => ?_⟩
  have ht : t ∈ Ioo (-(|t| + 1)) (|t| + 1) := by
    rw [mem_Ioo, ← abs_lt]
    exact lt_add_one _
  apply HasMFDerivAt.congr_of_eventuallyEq (f := γ (|t| + 1))
  · exact (hγ (|t| + 1) _ ht).hasMFDerivAt (Ioo_mem_nhds ht.1 ht.2)
  · rw [Filter.eventuallyEq_iff_exists_mem]
    refine ⟨Ioo (-(|t| + 1)) (|t| + 1), Ioo_mem_nhds ht.1 ht.2, fun s hs => ?_⟩
    by_cases hlt : |s| + 1 ≤ |t| + 1
    · exact key (by positivity) hlt (abs_lt.mp (lt_add_one _))
    · exact (key (by positivity) (le_of_not_ge hlt) hs).symm

/-- Two integral curves on overlapping open intervals which agree at a common time patch to an
integral curve on the union, if integral curves on open intervals are determined by one
value. -/
theorem isMIntegralCurveOn_piecewise_of_eqOn
    (huniq : ∀ (γ γ' : ℝ → M) (a b t₀ : ℝ), t₀ ∈ Ioo a b → IsMIntegralCurveOn γ v (Ioo a b) →
      IsMIntegralCurveOn γ' v (Ioo a b) → γ t₀ = γ' t₀ → EqOn γ γ' (Ioo a b))
    {a b a' b' t₀ : ℝ} (hγ : IsMIntegralCurveOn γ v (Ioo a b))
    (hγ' : IsMIntegralCurveOn γ' v (Ioo a' b')) (ht₀ : t₀ ∈ Ioo a b ∩ Ioo a' b')
    (h : γ t₀ = γ' t₀) :
    IsMIntegralCurveOn (piecewise (Ioo a b) γ γ') v (Ioo a b ∪ Ioo a' b') := by
  have heq : EqOn (piecewise (Ioo a b) γ γ') γ' (Ioo a' b') := by
    intro t ht
    by_cases hmem : t ∈ Ioo a b
    · rw [piecewise, if_pos hmem]
      exact huniq _ _ _ _ t₀ ⟨max_lt ht₀.1.1 ht₀.2.1, lt_min ht₀.1.2 ht₀.2.2⟩
        (hγ.mono (Ioo_subset_Ioo (le_max_left ..) (min_le_left ..)))
        (hγ'.mono (Ioo_subset_Ioo (le_max_right ..) (min_le_right ..))) h
        ⟨max_lt hmem.1 ht.1, lt_min hmem.2 ht.2⟩
    · rw [piecewise, if_neg hmem]
  intro t ht
  by_cases hmem : t ∈ Ioo a b
  · rw [piecewise, if_pos hmem]
    apply hγ t hmem |>.hasMFDerivAt (Ioo_mem_nhds hmem.1 hmem.2) |>.hasMFDerivWithinAt
      (s := Ioo a b ∪ Ioo a' b') |>.congr_of_eventuallyEq _ (by rw [piecewise, if_pos hmem])
    rw [Filter.eventuallyEq_iff_exists_mem]
    refine ⟨Ioo a b, ?_, fun _ ht' ↦ by rw [piecewise, if_pos ht']⟩
    rw [(isOpen_Ioo.union isOpen_Ioo).nhdsWithin_eq ht]
    exact Ioo_mem_nhds hmem.1 hmem.2
  · have ht' := ht
    rw [mem_union, or_iff_not_imp_left] at ht
    rw [piecewise, if_neg hmem]
    apply hγ' t (ht hmem) |>.hasMFDerivAt (Ioo_mem_nhds (ht hmem).1 (ht hmem).2)
      |>.hasMFDerivWithinAt (s := Ioo a b ∪ Ioo a' b')
      |>.congr_of_eventuallyEq _ (by rw [piecewise, if_neg hmem])
    rw [Filter.eventuallyEq_iff_exists_mem]
    refine ⟨Ioo a' b', ?_, heq⟩
    rw [(isOpen_Ioo.union isOpen_Ioo).nhdsWithin_eq ht']
    exact Ioo_mem_nhds (ht hmem).1 (ht hmem).2

/-- **Uniform time lemma**, for a vector field whose integral curves on open intervals are
determined by one value (no assumption on the boundary of the manifold): if every point is the
starting point of an integral curve defined on `(-ε, ε)`, then every point is the starting point
of a global integral curve. -/
theorem exists_isMIntegralCurve_of_isMIntegralCurveOn_of_eqOn
    (huniq : ∀ (γ γ' : ℝ → M) (a b t₀ : ℝ), t₀ ∈ Ioo a b → IsMIntegralCurveOn γ v (Ioo a b) →
      IsMIntegralCurveOn γ' v (Ioo a b) → γ t₀ = γ' t₀ → EqOn γ γ' (Ioo a b))
    {ε : ℝ} (hε : 0 < ε)
    (h : ∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurveOn γ v (Ioo (-ε) ε)) (x : M) :
    ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ v := by
  let s := { a | ∃ γ, γ 0 = x ∧ IsMIntegralCurveOn γ v (Ioo (-a) a) }
  suffices hbdd : ¬BddAbove s by
    rw [not_bddAbove_iff] at hbdd
    refine exists_isMIntegralCurve_of_forall_exists_isMIntegralCurveOn_Ioo huniq fun a => ?_
    obtain ⟨y, ⟨γ, hγ1, hγ2⟩, hlt⟩ := hbdd a
    exact ⟨γ, hγ1, hγ2.mono <| Ioo_subset_Ioo (neg_le_neg hlt.le) hlt.le⟩
  intro hbdd
  set asup := sSup s with hasup
  obtain ⟨a, ha, hlt⟩ := Real.add_neg_lt_sSup (⟨ε, h x⟩ : Set.Nonempty s) (ε := - (ε / 2))
    (by rw [neg_lt, neg_zero]; exact half_pos hε)
  rw [← hasup, ← sub_eq_add_neg] at hlt
  obtain ⟨γ, h0, hγ⟩ := ha
  obtain ⟨γ1_aux, h1_aux, hγ1⟩ := h (γ (-(asup - ε / 2)))
  rw [← isMIntegralCurveOn_comp_add (dt := asup - ε / 2)] at hγ1
  set γ1 := γ1_aux ∘ (· + (asup - ε / 2)) with γ1_def
  have heq1 : γ1 (-(asup - ε / 2)) = γ (-(asup - ε / 2)) := by simp [γ1_def, h1_aux]
  obtain ⟨γ2_aux, h2_aux, hγ2⟩ := h (γ (asup - ε / 2))
  rw [← isMIntegralCurveOn_comp_sub (dt := asup - ε / 2)] at hγ2
  set γ2 := γ2_aux ∘ (· - (asup - ε / 2)) with γ2_def
  have heq2 : γ2 (asup - ε / 2) = γ (asup - ε / 2) := by simp [γ2_def, h2_aux]
  simp_rw [Set.mem_Ioo, ← sub_lt_iff_lt_add, ← lt_sub_iff_add_lt, ← Set.mem_Ioo] at hγ1
  simp_rw [Set.mem_Ioo, lt_sub_iff_add_lt, sub_lt_iff_lt_add, ← Set.mem_Ioo] at hγ2
  have hεle : ε ≤ asup := le_csSup hbdd (h x)
  set γ_ext : ℝ → M := piecewise (Ioo (-(asup + ε / 2)) a)
    (piecewise (Ioo (-a) a) γ γ1) γ2 with γ_ext_def
  have heq_ext : γ_ext 0 = x := by
    rw [γ_ext_def, piecewise, if_pos ⟨by linarith, by linarith⟩, piecewise,
      if_pos ⟨by linarith, by linarith⟩, h0]
  suffices hext : IsMIntegralCurveOn γ_ext v (Ioo (-(asup + ε / 2)) (asup + ε / 2)) from
    (not_lt.mpr <| le_csSup hbdd ⟨γ_ext, heq_ext, hext⟩) <| lt_add_of_pos_right asup (half_pos hε)
  apply (isMIntegralCurveOn_piecewise_of_eqOn (t₀ := asup - ε / 2) huniq _ hγ2
      ⟨⟨by linarith, hlt⟩, ⟨by linarith, by linarith⟩⟩
      (by rw [piecewise, if_pos ⟨by linarith, hlt⟩, ← heq2])).mono
    (Ioo_subset_Ioo_union_Ioo le_rfl (by linarith) (by linarith))
  exact (isMIntegralCurveOn_piecewise_of_eqOn (t₀ := -(asup - ε / 2)) huniq hγ hγ1
      ⟨⟨neg_lt_neg hlt, by linarith⟩, ⟨by linarith, by linarith⟩⟩ heq1.symm).mono
    (union_comm _ _ ▸ Ioo_subset_Ioo_union_Ioo (by linarith) (by linarith) le_rfl)

end UniformTime


section Local

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {v : (x : M) → TangentSpace I x}

set_option backward.isDefEq.respectTransparency false in
/-- A curve in the model vector space which stays in the interior of the target of the chart at
`x₀` and solves there the differential equation of the vector field `v` read in this chart is,
read on the manifold, an integral curve of `v`. -/
theorem isMIntegralCurveOn_extChartAt_symm_comp [IsManifold I 1 M] {x₀ : M} {f : ℝ → E}
    {s : Set ℝ}
    (hf : ∀ t ∈ s, HasDerivAt f (tangentCoordChange I ((extChartAt I x₀).symm (f t)) x₀
        ((extChartAt I x₀).symm (f t)) (v ((extChartAt I x₀).symm (f t)))) t ∧
      f t ∈ interior (extChartAt I x₀).target) :
    IsMIntegralCurveOn ((extChartAt I x₀).symm ∘ f) v s := by
  intro t ht
  let xₜ : M := (extChartAt I x₀).symm (f t)
  have h := (hf t ht).1
  have hf3 : f t ∈ interior (extChartAt I x₀).target := (hf t ht).2
  have hf3' := mem_of_mem_of_subset hf3 interior_subset
  have hft1 := mem_preimage.mp <|
    mem_of_mem_of_subset hf3' (extChartAt I x₀).target_subset_preimage_source
  have hft2 := mem_extChartAt_source (I := I) xₜ
  apply HasMFDerivAt.hasMFDerivWithinAt
  refine ⟨(continuousAt_extChartAt_symm'' hf3').comp h.continuousAt,
    HasDerivWithinAt.hasFDerivWithinAt ?_⟩
  simp only [mfld_simps, hasDerivWithinAt_univ]
  change HasDerivAt ((extChartAt I xₜ ∘ (extChartAt I x₀).symm) ∘ f) (v xₜ) t
  rw [← tangentCoordChange_self (I := I) (x := xₜ) (z := xₜ) (v := v xₜ) hft2,
    ← tangentCoordChange_comp (x := x₀) ⟨⟨hft2, hft1⟩, hft2⟩]
  apply HasFDerivAt.comp_hasDerivAt _ _ h
  apply HasFDerivWithinAt.hasFDerivAt (s := range I) _ <|
    mem_nhds_iff.mpr ⟨interior (extChartAt I x₀).target,
      subset_trans interior_subset (extChartAt_target_subset_range ..),
      isOpen_interior, hf3⟩
  rw [← (extChartAt I x₀).right_inv hf3']
  exact hasFDerivWithinAt_tangentCoordChange ⟨hft1, hft2⟩

set_option backward.isDefEq.respectTransparency false in
/-- A smooth vector field, read in the chart at `x₀`, is smooth at the interior points of the
target of this chart. -/
theorem contDiffAt_tangentCoordChange_extChartAt_symm [IsManifold I ∞ M]
    (hv : ContMDiff I I.tangent ∞ (fun x => (⟨x, v x⟩ : TangentBundle I M))) (x₀ : M) {y : E}
    (hy : y ∈ interior (extChartAt I x₀).target) :
    ContDiffAt ℝ ∞ (fun z : E => tangentCoordChange I ((extChartAt I x₀).symm z) x₀
      ((extChartAt I x₀).symm z) (v ((extChartAt I x₀).symm z))) y := by
  have hy' : y ∈ (extChartAt I x₀).target := interior_subset hy
  have hsrc : (extChartAt I x₀).symm y ∈ (chartAt H x₀).source := by
    rw [← extChartAt_source I]
    exact (extChartAt I x₀).map_target hy'
  have h := hv ((extChartAt I x₀).symm y)
  rw [contMDiffAt_iff_of_mem_source (x := x₀) (y := (⟨x₀, 0⟩ : TangentBundle I M)) hsrc
    (by rw [TangentBundle.mem_chart_source_iff]; exact hsrc)] at h
  have h2 := h.2
  rw [(extChartAt I x₀).right_inv hy'] at h2
  have hr : range I ∈ 𝓝 y := Filter.mem_of_superset (isOpen_interior.mem_nhds hy)
    (interior_subset.trans (extChartAt_target_subset_range x₀))
  exact (h2.contDiffAt hr).snd

/-- **Local flow.**  Near an interior point `x₀` a smooth vector field has a local flow which is
smooth in time and initial point: there are an open neighbourhood `U` of `x₀`, a time `δ > 0` and
a map `θ` such that for every `x ∈ U` the curve `t ↦ θ t x` is an integral curve on `(-δ, δ)`
starting at `x`, and `(t, x) ↦ θ t x` is smooth at every point of `(-δ, δ) × U`. -/
theorem exists_local_flow [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    (hv : ContMDiff I I.tangent ∞ (fun x => (⟨x, v x⟩ : TangentBundle I M))) {x₀ : M}
    (hx₀ : I.IsInteriorPoint x₀) :
    ∃ U : Set M, IsOpen U ∧ x₀ ∈ U ∧ ∃ δ > (0 : ℝ), ∃ θ : ℝ → M → M,
      (∀ x ∈ U, θ 0 x = x) ∧
      (∀ x ∈ U, IsMIntegralCurveOn (fun t => θ t x) v (Ioo (-δ) δ)) ∧
      ∀ t ∈ Ioo (-δ) δ, ∀ x ∈ U,
        ContMDiffAt (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => θ p.1 p.2) (t, x) := by
  set φ := extChartAt I x₀ with hφ
  set c := φ x₀ with hc
  have hcO : c ∈ interior φ.target := (I.isInteriorPoint_iff).mp hx₀
  set v' : E → E := fun z => tangentCoordChange I (φ.symm z) x₀ (φ.symm z) (v (φ.symm z))
    with hv'
  have hv'c : ∀ y ∈ interior φ.target, ContDiffAt ℝ ∞ v' y := fun y hy =>
    contDiffAt_tangentCoordChange_extChartAt_symm hv x₀ hy
  obtain ⟨r, hr, hrO⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (isOpen_interior.mem_nhds hcO)
  let χ : ContDiffBump c := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  set w : E → E := fun y => χ y • v' y with hw
  have hwc : ContDiff ℝ ∞ w := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ Metric.closedBall c r
    · exact χ.contDiffAt.smul (hv'c y (hrO hy))
    · have hy' : y ∉ tsupport χ := by
        rw [χ.tsupport_eq]
        exact hy
      have h0 : w =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hy'] with z hz
        simp [hw, hz]
      exact contDiffAt_const.congr_of_eventuallyEq h0
  have hws : HasCompactSupport w := χ.hasCompactSupport.smul_right
  obtain ⟨Φ, hΦc, hΦ0, hΦd, -, -⟩ := SmoothFlow.exists_contDiff_flow hwc hws
  have hnhds : (fun p : ℝ × E => Φ p.1 p.2) ⁻¹' Metric.ball c (r / 2) ∈ 𝓝 ((0 : ℝ), c) :=
    hΦc.continuous.continuousAt.preimage_mem_nhds
      (by simp only [hΦ0]; exact Metric.ball_mem_nhds c (half_pos hr))
  obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.1 hnhds
  have hball : ∀ t ∈ Ioo (-δ) δ, ∀ y ∈ Metric.ball c δ, Φ t y ∈ Metric.ball c (r / 2) := by
    intro t ht y hy
    have hmem : ((t, y) : ℝ × E) ∈ Metric.ball ((0 : ℝ), c) δ := by
      rw [← ball_prod_same]
      exact ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]; exact ht, hy⟩
    exact hδsub hmem
  have hint : ∀ t ∈ Ioo (-δ) δ, ∀ y ∈ Metric.ball c δ, Φ t y ∈ interior φ.target :=
    fun t ht y hy => hrO (Metric.closedBall_subset_closedBall (by linarith)
      (Metric.ball_subset_closedBall (hball t ht y hy)))
  refine ⟨φ.source ∩ φ ⁻¹' Metric.ball c δ,
    (continuousOn_extChartAt x₀).isOpen_inter_preimage (isOpen_extChartAt_source x₀)
      Metric.isOpen_ball,
    ⟨mem_extChartAt_source x₀, Metric.mem_ball_self hδ⟩, δ, hδ,
    fun t x => φ.symm (Φ t (φ x)), ?_, ?_, ?_⟩
  · rintro x ⟨hxs, -⟩
    simp only [hΦ0]
    exact φ.left_inv hxs
  · rintro x ⟨hxs, hxb⟩
    refine isMIntegralCurveOn_extChartAt_symm_comp (f := fun t => Φ t (φ x)) fun t ht => ?_
    have hb := hball t ht _ hxb
    have h1 : χ (Φ t (φ x)) = 1 := χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hb)
    refine ⟨?_, hint t ht _ hxb⟩
    have hd := hΦd t (φ x)
    simp only [hw, h1, one_smul] at hd
    exact hd
  · rintro t ht x ⟨hxs, hxb⟩
    have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ × E) ∞ (fun p : ℝ × M => (p.1, φ p.2))
        (t, x) :=
      contMDiffAt_fst.prodMk_space ((contMDiffAt_extChartAt'
        (by rwa [← extChartAt_source I])).comp (t, x) contMDiffAt_snd)
    have h2 : ContMDiffAt 𝓘(ℝ, ℝ × E) 𝓘(ℝ, E) ∞ (fun p : ℝ × E => Φ p.1 p.2) (t, φ x) :=
      hΦc.contMDiff.contMDiffAt
    have h3 : ContMDiffAt 𝓘(ℝ, E) I ∞ φ.symm (Φ t (φ x)) :=
      (contMDiffOn_extChartAt_symm x₀).contMDiffAt (Filter.mem_of_superset
        (isOpen_interior.mem_nhds (hint t ht _ hxb)) interior_subset)
    exact h3.comp (t, x) (h2.comp (t, x) h1)

end Local

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- **Global flow.**  A smooth vector field `v` on a Hausdorff manifold, possibly with
boundary, which vanishes outside a compact set `K` of interior points has a flow `Θ` defined for
all times: `(t, x) ↦ Θ t x` is smooth, `Θ 0` is the identity, every curve `t ↦ Θ t x` is an
integral curve of `v`, `Θ (s + t) = Θ s ∘ Θ t`, the points outside `K` are fixed, `K` is mapped
into itself, and every integral curve of `v` on an open interval around `0` is an orbit of
`Θ`. -/
theorem exists_contMDiff_flow {v : (x : M) → TangentSpace I x}
    (hv : ContMDiff I I.tangent ∞ (fun x => (⟨x, v x⟩ : TangentBundle I M)))
    {K : Set M} (hK : IsCompact K) (hKint : ∀ x ∈ K, I.IsInteriorPoint x)
    (hsupp : ∀ x, x ∉ K → v x = 0) :
    ∃ Θ : ℝ → M → M,
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => Θ p.1 p.2) ∧
      (∀ x, Θ 0 x = x) ∧
      (∀ x, IsMIntegralCurve (fun t => Θ t x) v) ∧
      (∀ s t x, Θ (s + t) x = Θ s (Θ t x)) ∧
      (∀ t x, x ∉ K → Θ t x = x) ∧
      (∀ t x, x ∈ K → Θ t x ∈ K) ∧
      ∀ (γ : ℝ → M) (a b : ℝ), 0 ∈ Set.Ioo a b → IsMIntegralCurveOn γ v (Set.Ioo a b) →
        ∀ t ∈ Set.Ioo a b, γ t = Θ t (γ 0) := by
  have hKc : IsClosed K := hK.isClosed
  have hv1 : ContMDiff I I.tangent 1 (fun x => (⟨x, v x⟩ : TangentBundle I M)) :=
    hv.of_le (by norm_num)
  have huniq : ∀ (γ γ' : ℝ → M) (a b t₀ : ℝ), t₀ ∈ Ioo a b → IsMIntegralCurveOn γ v (Ioo a b) →
      IsMIntegralCurveOn γ' v (Ioo a b) → γ t₀ = γ' t₀ → EqOn γ γ' (Ioo a b) :=
    fun γ γ' a b t₀ ht₀ hγ hγ' h =>
      eqOn_of_isMIntegralCurveOn_Ioo_of_eq_zero hv1 hKc hKint hsupp ht₀ hγ hγ' h
  -- local flows with a uniform time on the compact set `K`
  have hunif : ∃ ε > (0 : ℝ), ∀ x ∈ K, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ ∃ θ : ℝ → M → M,
      (∀ y ∈ U, θ 0 y = y) ∧ (∀ y ∈ U, IsMIntegralCurveOn (fun t => θ t y) v (Ioo (-ε) ε)) ∧
      ∀ t ∈ Ioo (-ε) ε, ∀ y ∈ U,
        ContMDiffAt (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => θ p.1 p.2) (t, y) := by
    refine hK.induction_on (p := fun S => ∃ ε > (0 : ℝ), ∀ x ∈ S, ∃ U : Set M, IsOpen U ∧
      x ∈ U ∧ ∃ θ : ℝ → M → M, (∀ y ∈ U, θ 0 y = y) ∧
      (∀ y ∈ U, IsMIntegralCurveOn (fun t => θ t y) v (Ioo (-ε) ε)) ∧
      ∀ t ∈ Ioo (-ε) ε, ∀ y ∈ U,
        ContMDiffAt (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => θ p.1 p.2) (t, y))
      ⟨1, one_pos, fun x hx => (notMem_empty x hx).elim⟩ ?_ ?_ ?_
    · rintro S T hST ⟨ε, hε, h⟩
      exact ⟨ε, hε, fun x hx => h x (hST hx)⟩
    · rintro S T ⟨ε₁, hε₁, h₁⟩ ⟨ε₂, hε₂, h₂⟩
      have hsub₁ : Ioo (-min ε₁ ε₂) (min ε₁ ε₂) ⊆ Ioo (-ε₁) ε₁ :=
        Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _)
      have hsub₂ : Ioo (-min ε₁ ε₂) (min ε₁ ε₂) ⊆ Ioo (-ε₂) ε₂ :=
        Ioo_subset_Ioo (neg_le_neg (min_le_right _ _)) (min_le_right _ _)
      refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, ?_⟩
      rintro x (hx | hx)
      · obtain ⟨U, hU, hxU, θ, hθ0, hθ, hθs⟩ := h₁ x hx
        exact ⟨U, hU, hxU, θ, hθ0, fun y hy => (hθ y hy).mono hsub₁,
          fun t ht y hy => hθs t (hsub₁ ht) y hy⟩
      · obtain ⟨U, hU, hxU, θ, hθ0, hθ, hθs⟩ := h₂ x hx
        exact ⟨U, hU, hxU, θ, hθ0, fun y hy => (hθ y hy).mono hsub₂,
          fun t ht y hy => hθs t (hsub₂ ht) y hy⟩
    · intro x hx
      obtain ⟨U, hU, hxU, δ, hδ, θ, hθ0, hθ, hθs⟩ := exists_local_flow hv (hKint x hx)
      exact ⟨U, mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hxU), δ, hδ,
        fun y hy => ⟨U, hU, hy, θ, hθ0, hθ, hθs⟩⟩
  obtain ⟨ε, hε, hloc⟩ := hunif
  -- global integral curves
  have hex : ∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurveOn γ v (Ioo (-ε) ε) := by
    intro x
    by_cases hx : x ∈ K
    · obtain ⟨U, -, hxU, θ, hθ0, hθ, -⟩ := hloc x hx
      exact ⟨fun t => θ t x, hθ0 x hxU, hθ x hxU⟩
    · exact ⟨fun _ => x, rfl, (isMIntegralCurve_const (hsupp x hx)).isMIntegralCurveOn _⟩
  choose Γ hΓ0 hΓ using fun x =>
    exists_isMIntegralCurve_of_isMIntegralCurveOn_of_eqOn huniq hε hex x
  have hglob : ∀ (γ : ℝ → M) (a b : ℝ), 0 ∈ Ioo a b → IsMIntegralCurveOn γ v (Ioo a b) →
      ∀ t ∈ Ioo a b, γ t = Γ (γ 0) t := fun γ a b h0 hγ t ht =>
    huniq γ (Γ (γ 0)) a b 0 h0 hγ ((hΓ (γ 0)).isMIntegralCurveOn _) (hΓ0 (γ 0)).symm ht
  have hglob' : ∀ γ : ℝ → M, IsMIntegralCurve γ v → ∀ t, γ t = Γ (γ 0) t := fun γ hγ t =>
    hglob γ (-(|t| + 1)) (|t| + 1) ⟨by linarith [abs_nonneg t], by linarith [abs_nonneg t]⟩
      (hγ.isMIntegralCurveOn _) t (abs_lt.1 (lt_add_one _))
  have hadd : ∀ s t x, Γ x (s + t) = Γ (Γ x t) s := by
    intro s t x
    have h := hglob' _ ((hΓ x).comp_add t) s
    simpa using h
  have hoff : ∀ t x, x ∉ K → Γ x t = x := fun t x hx =>
    (hglob' _ (isMIntegralCurve_const (hsupp x hx)) t).symm
  -- smoothness for small times
  have hsm0 : ∀ t ∈ Ioo (-ε) ε, ∀ x,
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => Γ p.2 p.1) (t, x) := by
    intro t ht x
    by_cases hx : x ∈ K
    · obtain ⟨U, hU, hxU, θ, hθ0, hθ, hθs⟩ := hloc x hx
      refine (hθs t ht x hxU).congr_of_eventuallyEq ?_
      filter_upwards [prod_mem_nhds (isOpen_Ioo.mem_nhds ht) (hU.mem_nhds hxU)] with p hp
      have h := hglob (fun t => θ t p.2) _ _ ⟨neg_lt_zero.2 hε, hε⟩ (hθ p.2 hp.2) p.1 hp.1
      simp only [hθ0 p.2 hp.2] at h
      exact h.symm
    · refine contMDiffAt_snd.congr_of_eventuallyEq ?_
      filter_upwards [prod_mem_nhds Filter.univ_mem (hKc.isOpen_compl.mem_nhds hx)] with p hp
      exact hoff p.1 p.2 hp.2
  -- smoothness for all times
  have hsm : ∀ n : ℕ, ∀ t x, |t| < (n + 1) * ε →
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => Γ p.2 p.1) (t, x) := by
    intro n
    induction n with
    | zero =>
      intro t x ht
      rw [Nat.cast_zero, zero_add, one_mul] at ht
      exact hsm0 t (abs_lt.1 ht) x
    | succ n ih =>
      intro t x ht
      set s : ℝ := t * ((n + 1) / (n + 2)) with hs
      have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hs1 : |s| < (n + 1) * ε := by
        rw [hs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (n + 1) / (n + 2))]
        have h1 : |t| * ((n + 1) / (n + 2)) < ((n + 1 : ℕ) + 1) * ε * ((n + 1) / (n + 2)) :=
          mul_lt_mul_of_pos_right ht (by positivity)
        have h2 : ((n + 1 : ℕ) + 1) * ε * (((n : ℝ) + 1) / (n + 2)) = (n + 1) * ε := by
          push_cast
          field_simp
          ring
        linarith
      have hs2 : |t - s| < ε := by
        have h1 : t - s = t / (n + 2) := by
          rw [hs]
          field_simp
          ring
        rw [h1, abs_div, abs_of_pos hn, div_lt_iff₀ hn]
        have h2 : ((n + 1 : ℕ) + 1 : ℝ) * ε = ε * (n + 2) := by
          push_cast
          ring
        linarith
      have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => Γ p.2 s) (t, x) :=
        (ih s x hs1).comp (t, x) (contMDiffAt_const.prodMk contMDiffAt_snd)
      have h2 : ContMDiffAt (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞
          (fun p : ℝ × M => (p.1 - s, Γ p.2 s)) (t, x) :=
        (((contDiff_id.sub contDiff_const).contMDiff.contMDiffAt (x := t)).comp (t, x)
          contMDiffAt_fst).prodMk h1
      have h3 := (hsm0 (t - s) (abs_lt.1 hs2) (Γ x s)).comp (t, x) h2
      refine h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun p => ?_)
      have h4 := hadd (p.1 - s) s p.2
      rw [sub_add_cancel] at h4
      exact h4
  refine ⟨fun t x => Γ x t, ?_, hΓ0, hΓ, hadd, hoff, ?_, ?_⟩
  · rintro ⟨t, x⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (|t| / ε)
    refine hsm n t x ?_
    rw [div_lt_iff₀ hε] at hn
    nlinarith
  · intro t x hx
    have h := mem_of_isMIntegralCurveOn_Ioo_of_eq_zero hKc hsupp
      ((hΓ x).isMIntegralCurveOn (Ioo (-(|t| + 1)) (|t| + 1)))
      (t₀ := 0) ⟨by linarith [abs_nonneg t], by linarith [abs_nonneg t]⟩
      (by rw [hΓ0]; exact hx) (abs_lt.1 (lt_add_one |t|))
    exact h
  · intro γ a b h0 hγ t ht
    exact hglob γ a b h0 hγ t ht

end Manifold
