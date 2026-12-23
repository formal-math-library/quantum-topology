/-
Coordinates of the points of a pair and products of forms of the points.
-/
import Canon.FieldTheory.BVBFV.GaugeFixing
import Canon.Lemmas.Manifold.LocalCohomology.ChartForm
import Canon.Lemmas.Manifold.LocalCohomology.ExternalWedge
import Canon.Lemmas.Manifold.Propagator.FormsOn
import Canon.Manifold.Orientation.Prod

/-!
# Products of forms of the points in charts

On a compact manifold with boundary a chart on a compact subset of its domain extends to a smooth
map to the model space, a constant form in a chart cut off in its domain is smooth, and the
external product of constant forms in charts is a constant form in the chart of the pair.

## Main results

* `QuantisationTheory.BVBFV.exists_globalCoordinate`
* `QuantisationTheory.BVBFV.isSmoothForm_smul_chartForm`
* `QuantisationTheory.BVBFV.externalWedge_chartForm`
-/

open Set Filter Module
open scoped Manifold ContDiff Topology
open Manifold Manifold.LocalCohomology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {P : _root_.BVBFV.PolarisedManifold n}

/-- A chart on a compact subset of its domain extends to a smooth map of the manifold. -/
theorem exists_globalCoordinate (c : P.M) {K : Set P.M} (hK : IsCompact K)
    (hKc : K ⊆ (extChartAt (𝓡∂ (n + 1)) c).source) :
    ∃ Z : P.M → EuclideanSpace ℝ (Fin (n + 1)),
      ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ∞ Z ∧
        ∀ x ∈ K, Z x = extChartAt (𝓡∂ (n + 1)) c x := by
  obtain ⟨L, hL, hKL, hLc⟩ := exists_compact_between hK (isOpen_extChartAt_source c) hKc
  obtain ⟨χ, h1, h0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (𝓡∂ (n + 1)) (n := (⊤ : ℕ∞)) hK.isClosed hKL
  refine ⟨fun x => χ x • extChartAt (𝓡∂ (n + 1)) c x, contMDiff_of_tsupport fun x hx => ?_,
    fun x hx => by simp only [h1.self_of_nhdsSet x hx, one_smul]⟩
  have hsupp : Function.support (fun y => χ y • extChartAt (𝓡∂ (n + 1)) c y) ⊆ L := fun y hy =>
    by_contra fun hyL => hy (by simp [h0 y hyL])
  have hxL : x ∈ L := closure_minimal hsupp hL.isClosed hx
  exact χ.contMDiff.contMDiffAt.smul (contMDiffOn_extChartAt.contMDiffAt
    ((chartAt _ c).open_source.mem_nhds
      (extChartAt_source (𝓡∂ (n + 1)) c ▸ hLc hxL)))

/-- A constant form in a chart, cut off in its domain, is smooth. -/
theorem isSmoothForm_smul_chartForm (c : P.M) {ρ : P.M → ℝ}
    (hρ : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ ρ)
    (hs : tsupport ρ ⊆ (extChartAt (𝓡∂ (n + 1)) c).source) {q : ℕ}
    (α : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin q]→L[ℝ] ℝ) :
    IsSmoothForm (𝓡∂ (n + 1)) (fun x => ρ x • chartForm (𝓡∂ (n + 1)) c (fun _ => α) x) := by
  refine IsSmoothFormOn.isSmoothForm (IsSmoothFormOn.fun_smul (W := univ)
    (U := (extChartAt (𝓡∂ (n + 1)) c).source) (fun x hx => ?_) hρ hs)
  exact contDiffWithinAt_chartForm hx.2 contDiffWithinAt_const

/-- An external product of constant forms in charts is the constant product in the chart of the
pair. -/
theorem externalWedge_chartForm (c e x y : P.M) (hx : x ∈ (extChartAt (𝓡∂ (n + 1)) c).source)
    (hy : y ∈ (extChartAt (𝓡∂ (n + 1)) e).source) {p q : ℕ}
    (α : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin p]→L[ℝ] ℝ)
    (β : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin q]→L[ℝ] ℝ) :
    externalWedge (chartForm (𝓡∂ (n + 1)) c fun _ => α) (chartForm (𝓡∂ (n + 1)) e fun _ => β)
        (x, y) =
      chartForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (c, e) (fun _ => wedgeAt
        (α.compContinuousLinearMap (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin (n + 1)))
          (EuclideanSpace ℝ (Fin (n + 1)))))
        (β.compContinuousLinearMap (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin (n + 1)))
          (EuclideanSpace ℝ (Fin (n + 1)))))) (x, y) := by
  set T := tangentCoordChange ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (x, y) (c, e) (x, y) with hT
  have hTp : T = (tangentCoordChange (𝓡∂ (n + 1)) x c x).prodMap
      (tangentCoordChange (𝓡∂ (n + 1)) y e y) :=
    tangentCoordChange_prod (p := (x, y)) (q := (c, e)) (z := (x, y))
      ⟨mem_extChartAt_source x, hx⟩ ⟨mem_extChartAt_source y, hy⟩
  refine Eq.trans ?_ (WedgeAlgebra.wedgeAt_compContinuousLinearMap _ _ T)
  show wedgeAt (E := EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)))
    (pullback _ (𝓡∂ (n + 1)) Prod.fst (chartForm (𝓡∂ (n + 1)) c fun _ => α) (x, y))
    (pullback _ (𝓡∂ (n + 1)) Prod.snd (chartForm (𝓡∂ (n + 1)) e fun _ => β) (x, y)) = _
  simp only [pullback, mfderiv_fst, mfderiv_snd]
  refine congrArg₂ (fun A B => wedgeAt A B) ?_ ?_ <;>
    · refine ContinuousAlternatingMap.ext fun v => ?_
      rw [hTp]
      rfl

end QuantisationTheory.BVBFV
