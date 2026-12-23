/-
Closed one-forms extend across a set near which they have smooth primitives.
-/
import Canon.Lemmas.Manifold.DifferentialForm.LocalSmooth
import Canon.Lemmas.Manifold.Propagator.FormsOn
import Canon.Lemmas.Manifold.Propagator.ZeroForms

/-!
# Extension of closed one-forms across a thin set

If near every point of a set `K` with empty interior a one-form is the differential of a function
smooth also at `K`, it extends across `K` to a closed smooth form.

## Main results

* `Manifold.zeroForm`: a function as a form of degree zero.
* `Manifold.IsSmoothFormOn.eq_of_mem_closure`: forms agreeing on a set agree at its limit points.
* `Manifold.exists_extend_across`: the extension.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable (I) in
/-- A function as a form of degree zero. -/
def zeroForm (g : M → ℝ) (x : M) : TangentSpace I x [⋀^Fin 0]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I x) (Fin 0) (g x)

omit [I.Boundaryless] in
/-- A function smooth at the points of a set gives a form smooth there. -/
theorem isSmoothFormOn_zeroForm {g : M → ℝ} {U : Set M}
    (hg : ∀ x ∈ U, ContMDiffAt I 𝓘(ℝ) ∞ g x) : IsSmoothFormOn I U (zeroForm I g) := by
  intro x hx
  have h := (contMDiffAt_iff.1 (hg x hx)).2
  have h' : ContDiffWithinAt ℝ ∞ (g ∘ (extChartAt I x).symm) (range I) (extChartAt I x x) := by
    simpa [Function.comp_def, chartAt_self_eq] using h
  exact ((ContinuousAlternatingMap.constOfIsEmptyLIE ℝ E ℝ (Fin 0)).contDiff
    (n := ∞)).comp_contDiffWithinAt h'

omit [I.Boundaryless] in
/-- The differential of a function. -/
theorem extDeriv_zeroForm_apply {g : M → ℝ} {x : M} (hg : ContMDiffAt I 𝓘(ℝ) ∞ g x)
    (v : TangentSpace I x) : extDeriv I (zeroForm I g) x ![v] = mfderiv I 𝓘(ℝ) g x v :=
  extDeriv_constOfIsEmpty_apply g x (hg.mdifferentiableAt (by simp)) v

omit [I.Boundaryless] in
/-- Read in the chart at a point a form has there its own value. -/
theorem formInChartB_self {k : ℕ} (η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) (x : M)
    (v : Fin k → E) : formInChartB I x η (extChartAt I x x) v = η x v := by
  rw [formInChart_apply, extChartAt_to_inv]
  exact congrArg (η x) (funext fun i => tangentCoordChange_self (mem_extChartAt_source x))

/-- Two forms smooth at a point which agree on a set agree there if it is a limit point. -/
theorem IsSmoothFormOn.eq_of_mem_closure {k : ℕ} {U S : Set M}
    {η η' : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ} (h : IsSmoothFormOn I U η)
    (h' : IsSmoothFormOn I U η') (heq : ∀ y ∈ S, η y = η' y) {x : M} (hx : x ∈ U)
    (hxS : x ∈ closure S) : η x = η' x := by
  set φ := extChartAt I x
  have hev : ∀ᶠ y in 𝓝[S] x, formInChartB I x η (φ y) = formInChartB I x η' (φ y) := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (extChartAt_source_mem_nhds (I := I) x)] with y hy hys
    ext v
    rw [formInChart_apply, formInChart_apply, φ.left_inv hys, heq y hy]
  have := mem_closure_iff_nhdsWithin_neBot.1 hxS
  have hc : ∀ {ζ : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ}, IsSmoothFormOn I U ζ →
      Tendsto (fun y => formInChartB I x ζ (φ y)) (𝓝[S] x) (𝓝 (formInChartB I x ζ (φ x))) :=
    fun hζ => by
      have h1 := (hζ x hx).continuousWithinAt
      rw [ModelWithCorners.Boundaryless.range_eq_univ, continuousWithinAt_univ] at h1
      exact (h1.tendsto.comp (continuousAt_extChartAt x)).mono_left nhdsWithin_le_nhds
  have he := tendsto_nhds_unique_of_eventuallyEq (hc h) (hc h') hev
  refine ContinuousAlternatingMap.ext fun v => ?_
  have := congrArg (fun a : E [⋀^Fin k]→L[ℝ] ℝ => a v) he
  exact ((formInChartB_self η x v).symm.trans this).trans (formInChartB_self η' x v)

open Classical in
/-- A closed one-form which near each point of `K` is the differential of a function smooth also
at `K` extends across `K` to a closed smooth form. -/
theorem exists_extend_across {U K : Set M} (hU : IsOpen U) (hK : IsClosed K)
    (hdense : ∀ k ∈ K, k ∈ closure Kᶜ)
    {ν : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ} (hν : IsSmoothFormOn I (U \ K) ν)
    (hd : ∀ x ∈ U \ K, extDeriv I ν x = 0)
    (hloc : ∀ k ∈ K ∩ U, ∃ (V : Set M) (g : M → ℝ), IsOpen V ∧ k ∈ V ∧
      (∀ y ∈ V, ContMDiffAt I 𝓘(ℝ) ∞ g y) ∧ ∀ y ∈ V \ K, extDeriv I (zeroForm I g) y = ν y) :
    ∃ ν' : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ, IsSmoothFormOn I U ν' ∧
      (∀ x ∈ U, extDeriv I ν' x = 0) ∧ ∀ x ∈ U \ K, ν' x = ν x := by
  choose V g hV hkV hg hgν using hloc
  let ν' : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ := fun x =>
    if hx : x ∈ K ∩ U then extDeriv I (zeroForm I (g x hx)) x else ν x
  have hoff : ∀ x ∈ U \ K, ν' x = ν x := fun x hx => dif_neg fun h => hx.2 h.1
  have hnear : ∀ k hk, ∀ y ∈ V k hk ∩ U, ν' y = extDeriv I (zeroForm I (g k hk)) y := by
    intro k hk y hy
    by_cases hyK : y ∈ K
    · have hy' : y ∈ K ∩ U := ⟨hyK, hy.2⟩
      simp only [ν', dif_pos hy']
      set W := V y hy' ∩ V k hk ∩ U
      have hW : IsOpen W := ((hV _ _).inter (hV _ _)).inter hU
      have hyW : y ∈ W := ⟨⟨hkV _ _, hy.1⟩, hy.2⟩
      refine (((isSmoothFormOn_zeroForm (hg y hy')).mono fun z (hz : z ∈ W) => hz.1.1).extDeriv
        hW).eq_of_mem_closure (((isSmoothFormOn_zeroForm (hg k hk)).mono
          fun z (hz : z ∈ W) => hz.1.2).extDeriv hW) (S := W \ K) (fun z hz => ?_) hyW ?_
      · rw [hgν y hy' z ⟨hz.1.1.1, hz.2⟩, hgν k hk z ⟨hz.1.1.2, hz.2⟩]
      · rw [sdiff_eq]
        exact hW.inter_closure ⟨hyW, hdense y hyK⟩
    · rw [hoff y ⟨hy.2, hyK⟩, hgν k hk y ⟨hy.1, hyK⟩]
  have hzs : ∀ k hk, IsSmoothFormOn I (V k hk ∩ U) (zeroForm I (g k hk)) := fun k hk =>
    (isSmoothFormOn_zeroForm (hg k hk)).mono inter_subset_left
  refine ⟨ν', fun x hx => ?_, fun x hx => ?_, hoff⟩
  · by_cases hxK : x ∈ K
    · have hx' : x ∈ K ∩ U := ⟨hxK, hx⟩
      exact ((hzs x hx').extDeriv ((hV x hx').inter hU)).congr ((hV x hx').inter hU)
        (hnear x hx') x ⟨hkV x hx', hx⟩
    · exact hν.congr (hU.sdiff hK) hoff x ⟨hx, hxK⟩
  · by_cases hxK : x ∈ K
    · have hx' : x ∈ K ∩ U := ⟨hxK, hx⟩
      rw [extDeriv_congr_of_eqOn ((hV x hx').inter hU) (hnear x hx') ⟨hkV x hx', hx⟩]
      exact extDeriv_extDeriv_apply ((hV x hx').inter hU) (hzs x hx') ⟨hkV x hx', hx⟩
    · rw [extDeriv_congr_of_eqOn (hU.sdiff hK) hoff ⟨hx, hxK⟩]
      exact hd x ⟨hx, hxK⟩

end Manifold

end
