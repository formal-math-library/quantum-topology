/-
Symplectic forms over the real or complex numbers are smooth and closed in every chart.
-/
import Canon.Lemmas.Manifold.PoissonLieAlgebra

/-!
# Symplectic forms in charts

A field of 2-forms on a manifold over `ℝ` or `ℂ` is symplectic if in the chart at each point it is
smooth and closed at that point, and it is nondegenerate.  The expressions in two charts are
pullbacks of each other, so it is then smooth and closed in every chart of the maximal atlas.

## Main definition

* `Manifold.twoFormIn I σ e`: the expression of a field of 2-forms in the chart `e`.

## Main result

* `Manifold.isSymplecticOver_iff_forall_chart`: symplectic forms are the nondegenerate fields that
  are smooth and closed in every chart.
-/

open Filter Topology Set
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The pullback of a 2-form along a linear map is smooth in both. -/
theorem contDiff_twoForm_compContinuousLinearMap {n : ℕ∞ω} :
    ContDiff 𝕜 n fun p : (E [⋀^Fin 2]→L[𝕜] 𝕜) × (E →L[𝕜] E) =>
      p.1.compContinuousLinearMap p.2 := by
  have h : (fun p : (E [⋀^Fin 2]→L[𝕜] 𝕜) × (E →L[𝕜] E) => p.1.compContinuousLinearMap p.2) =
      fun p => (2 : 𝕜)⁻¹ • ContinuousAlternatingMap.alternatizeUncurryFinCLM 𝕜 E 𝕜
        ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := 𝕜) (E := E) (F := 𝕜)
          (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap.comp
            (((ContinuousLinearMap.compL 𝕜 E E 𝕜).flip p.2).comp
              ((twoFormFlat p.1).comp p.2))) := by
    funext p
    ext v
    have h2 : p.1 ![p.2 (v 1), p.2 (v 0)] = -p.1 ![p.2 (v 0), p.2 (v 1)] := by
      rw [← twoFormFlat_apply, twoFormFlat_swap, twoFormFlat_apply]
    have h3 : (p.2 ∘ v : Fin 2 → E) = ![p.2 (v 0), p.2 (v 1)] := by
      funext i; fin_cases i <;> rfl
    have h4 : Fin.tail v 0 = v 1 := rfl
    have h5 : Fin.removeNth 1 v 0 = v 0 := rfl
    simp [ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_two,
      twoFormFlat_apply, h2, h3, h4, h5]
    ring
  rw [h]
  fun_prop

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {σ : ∀ x : M, TangentSpace I x [⋀^Fin 2]→L[𝕜] 𝕜}

variable (I σ) in
/-- The expression of a field of 2-forms in a chart of the maximal atlas. -/
def twoFormIn (e : OpenPartialHomeomorph M H) : E → E [⋀^Fin 2]→L[𝕜] 𝕜 := fun y =>
  (σ ((e.extend I).symm y)).compContinuousLinearMap
    (mfderivWithin 𝓘(𝕜, E) I (e.extend I).symm (range I) y)

/-- The expression of a field of 2-forms in a chart is the pullback of its expression in another
chart. -/
theorem twoFormIn_eq_compContinuousLinearMap {e : OpenPartialHomeomorph M H}
    (he : e ∈ IsManifold.maximalAtlas I ∞ M) {x : M} {z : E}
    (hz : z ∈ (I.extendCoordChange e (chartAt H x)).source) :
    twoFormIn I σ e z =
      (chartTwoForm I σ x (I.extendCoordChange e (chartAt H x) z)).compContinuousLinearMap
        (fderivWithin 𝕜 (I.extendCoordChange e (chartAt H x)) (range I) z) := by
  set φ := I.extendCoordChange e (chartAt H x) with hφ
  have hzr : z ∈ range I := by
    have h1 : z ∈ (e.extend I).target := hz.1
    exact e.extend_target_subset_range h1
  have hc : ContDiffWithinAt 𝕜 ∞ φ (range I) z :=
    I.contDiffWithinAt_extendCoordChange he (IsManifold.chart_mem_maximalAtlas x) hz
  have hev : (e.extend I).symm =ᶠ[𝓝[range I] z] (extChartAt I x).symm ∘ φ := by
    filter_upwards [I.extendCoordChange_source_mem_nhdsWithin hz] with y hy
    exact ((extChartAt I x).left_inv hy.2).symm
  have hd : (mfderivWithin 𝓘(𝕜, E) I (e.extend I).symm (range I) z : E →L[𝕜] E) =
      (mfderivWithin 𝓘(𝕜, E) I (extChartAt I x).symm (range I) (φ z)).comp
        (fderivWithin 𝕜 φ (range I) z) :=
    (hev.mfderivWithin_eq (hev.self_of_nhdsWithin hzr)).trans ((mfderivWithin_comp z
      (mdifferentiableWithinAt_extChartAt_symm (φ.map_source hz).1)
      (hc.differentiableWithinAt (by simp)).mdifferentiableWithinAt (fun _ _ => mem_range_self _)
      (I.uniqueMDiffOn z hzr)).trans (by rw [mfderivWithin_eq_fderivWithin]; rfl))
  have h0 : (e.extend I).symm z = (extChartAt I x).symm (φ z) := hev.self_of_nhdsWithin hzr
  have h1 := @congrArg M (E [⋀^Fin 2]→L[𝕜] 𝕜) _ _ (fun p => σ p) h0
  exact (congrArg₂ (fun (α : E [⋀^Fin 2]→L[𝕜] 𝕜) (L : E →L[𝕜] E) => α.compContinuousLinearMap L)
    h1 hd).trans rfl

/-- **A symplectic form is smooth and closed in every chart.** -/
theorem isSymplecticOver_iff_forall_chart :
    IsSymplecticOver I σ ↔ (∀ e ∈ IsManifold.maximalAtlas I ∞ M,
      ContDiffOn 𝕜 ∞ (twoFormIn I σ e) (e.extend I).target ∧
        ∀ y ∈ (e.extend I).target, extDerivWithin (twoFormIn I σ e) (range I) y = 0) ∧
      ∀ x (v : TangentSpace I x), (∀ w, σ x ![v, w] = 0) → v = 0 := by
  constructor
  · refine fun h => ⟨fun e he => ?_, h.nondegenerate⟩
    have key : ∀ y ∈ (e.extend I).target,
        ContDiffWithinAt 𝕜 ∞ (twoFormIn I σ e) (range I) y ∧
          extDerivWithin (twoFormIn I σ e) (range I) y = 0 := by
      intro y hy
      set x := (e.extend I).symm y with hx
      have hyr : y ∈ range I := e.extend_target_subset_range hy
      have hs : y ∈ (I.extendCoordChange e (chartAt H x)).source := ⟨hy, mem_extChartAt_source x⟩
      have hc : ContDiffWithinAt 𝕜 ∞ (I.extendCoordChange e (chartAt H x)) (range I) y :=
        I.contDiffWithinAt_extendCoordChange he (IsManifold.chart_mem_maximalAtlas x) hs
      have hev : twoFormIn I σ e =ᶠ[𝓝[range I] y] fun z =>
          (chartTwoForm I σ x (I.extendCoordChange e (chartAt H x) z)).compContinuousLinearMap
            (fderivWithin 𝕜 (I.extendCoordChange e (chartAt H x)) (range I) z) := by
        filter_upwards [I.extendCoordChange_source_mem_nhdsWithin hs] with z hz
        exact twoFormIn_eq_compContinuousLinearMap he hz
      have hm : MapsTo (I.extendCoordChange e (chartAt H x)) (range I) (range I) :=
        fun _ _ => mem_range_self _
      constructor
      · refine ContDiffWithinAt.congr_of_eventuallyEq ?_ hev (hev.self_of_nhdsWithin hyr)
        exact contDiff_twoForm_compContinuousLinearMap.comp_contDiffWithinAt
          (((h.contDiffWithinAt x).comp y hc hm).prodMk
            (hc.fderivWithin_right I.uniqueDiffOn (by simp) hyr))
      · have hd : DifferentiableWithinAt 𝕜 (chartTwoForm I σ x) (range I)
            (I.extendCoordChange e (chartAt H x) y) :=
          (h.contDiffWithinAt x).differentiableWithinAt (by simp)
        have h0 : extDerivWithin (chartTwoForm I σ x) (range I)
            (I.extendCoordChange e (chartAt H x) y) = 0 := h.closed x
        have h2 : minSmoothness 𝕜 2 ≤ ∞ :=
          minSmoothness_of_isRCLikeNormedField.trans_le (WithTop.coe_le_coe.2 le_top)
        rw [hev.extDerivWithin_eq_of_mem hyr, extDerivWithin_pullback hd hc h2 I.uniqueDiffOn
          (I.range_subset_closure_interior hyr) hyr hm, h0]
        rfl
    exact ⟨fun y hy => (key y hy).1.mono e.extend_target_subset_range, fun y hy => (key y hy).2⟩
  · exact fun ⟨h, hn⟩ => ⟨fun x => ((h _ (IsManifold.chart_mem_maximalAtlas x)).1 _
      (mem_extChartAt_target x)).mono_of_mem_nhdsWithin (extChartAt_target_mem_nhdsWithin x),
      fun x => (h _ (IsManifold.chart_mem_maximalAtlas x)).2 _ (mem_extChartAt_target x), hn⟩

end Manifold
