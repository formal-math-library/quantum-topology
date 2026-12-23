/-
The seam parametrised by the horizontal coordinates of a chart of the second piece.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.CrossPropagator.FlatComposite
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.CrossSmooth
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# The seam in a chart of the second piece

In the chart of the second piece at a seam point the seam is the boundary hyperplane, so its
horizontal coordinates parametrise the seam near the point.

## Main definitions

* `QuantisationTheory.BVBFV.seamCoordinate`: the horizontal coordinates of seam points.

## Main results

* `QuantisationTheory.BVBFV.exists_seamParametrisation`: the parametrisation.

This file contains lemmas and auxiliary definitions only.
-/

open Module Set Filter Function
open QuantisationTheory.BVBFV.CrossPropagator
open scoped Manifold ContDiff Topology
open _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P)

/-- In any chart a boundary point has height zero. -/
theorem extChartAt_incl_zero {Q : PolarisedManifold n} {x₀ : Q.M} {z : Q.N}
    (hz : Q.incl z ∈ (extChartAt (𝓡∂ (n + 1)) x₀).source) :
    extChartAt (𝓡∂ (n + 1)) x₀ (Q.incl z) 0 = 0 := by
  have hr : 0 ≤ extChartAt (𝓡∂ (n + 1)) x₀ (Q.incl z) 0 := by
    have := extChartAt_target_subset_range x₀ ((extChartAt (𝓡∂ (n + 1)) x₀).map_source hz)
    rwa [range_modelWithCornersEuclideanHalfSpace] at this
  refine le_antisymm (not_lt.1 fun hpos => ?_) hr
  refine symm_ne_incl (u := extChartAt (𝓡∂ (n + 1)) x₀ (Q.incl z))
    ⟨(extChartAt (𝓡∂ (n + 1)) x₀).map_source hz, ?_⟩ z ((extChartAt (𝓡∂ (n + 1)) x₀).left_inv hz)
  rwa [interior_range_modelWithCornersEuclideanHalfSpace]

/-- A vector of height zero is its horizontal part. -/
theorem seamInclusion_horizontal {v : PointVector n} (hv : v 0 = 0) :
    seamInclusion (horizontal v) = v := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [hv]

/-- The horizontal coordinates, in the chart of the second piece at `s₀`, of the seam point with
coordinates `z` in the chart of the seam at `s₀`. -/
def seamCoordinate (s₀ : G.S) (z : SeamVector n) : SeamVector n :=
  horizontal (extChartAt (𝓡∂ (n + 1)) (seamPointSnd G s₀)
    (seamPointSnd G ((extChartAt (𝓡 n) s₀).symm z)))

/-- The differential of the seam in the second piece is injective. -/
theorem injective_seamTangentSnd (s : G.S) : Injective (seamTangentSnd G s) := by
  obtain ⟨L, hL, -⟩ := G.seam₂_spec.2.2.1 s
  have hd : mfderiv (𝓡 n) (𝓡∂ (n + 1)) (P₂.incl ∘ G.seam₂) s =
      (mfderiv (𝓡 n) (𝓡∂ (n + 1)) P₂.incl (G.seam₂ s)).comp (mfderiv (𝓡 n) (𝓡 n) G.seam₂ s) :=
    mfderiv_comp s ((P₂.smooth_incl _).mdifferentiableAt (by simp))
      ((G.seam₂_spec.1 s).mdifferentiableAt (by simp))
  intro v w hvw
  have h' : mfderiv (𝓡 n) (𝓡∂ (n + 1)) (P₂.incl ∘ G.seam₂) s v =
      mfderiv (𝓡 n) (𝓡∂ (n + 1)) (P₂.incl ∘ G.seam₂) s w := hvw
  rw [hd] at h'
  exact L.injective ((hL v).trans ((P₂.incl_spec.2.2 _ h').trans (hL w).symm))

/-- **The seam in the chart of the second piece at a seam point.** -/
theorem exists_seamParametrisation (s₀ : G.S) :
    ∃ (ψ : SeamVector n → SeamVector n) (W : Set (SeamVector n)),
      IsOpen W ∧ seamCoordinate G s₀ (extChartAt (𝓡 n) s₀ s₀) ∈ W ∧ ContDiffOn ℝ ∞ ψ W ∧
        MapsTo ψ W (extChartAt (𝓡 n) s₀).target ∧ InjOn ψ W ∧ IsOpen (ψ '' W) ∧
          ψ (seamCoordinate G s₀ (extChartAt (𝓡 n) s₀ s₀)) = extChartAt (𝓡 n) s₀ s₀ ∧
            ∀ a ∈ W, Injective (fderiv ℝ ψ a) ∧
              seamPointSnd G ((extChartAt (𝓡 n) s₀).symm (ψ a)) ∈
                  (extChartAt (𝓡∂ (n + 1)) (seamPointSnd G s₀)).source ∧
                extChartAt (𝓡∂ (n + 1)) (seamPointSnd G s₀)
                    (seamPointSnd G ((extChartAt (𝓡 n) s₀).symm (ψ a))) = seamInclusion a := by
  set x₀ := seamPointSnd G s₀
  set z₀ := extChartAt (𝓡 n) s₀ s₀ with hz₀
  set T := (extChartAt (𝓡 n) s₀).target ∩ (extChartAt (𝓡 n) s₀).symm ⁻¹'
    (seamPointSnd G ⁻¹' (extChartAt (𝓡∂ (n + 1)) x₀).source) with hT
  have hTo : IsOpen T := (continuousOn_extChartAt_symm s₀).isOpen_inter_preimage
    (isOpen_extChartAt_target s₀)
    ((isOpen_extChartAt_source x₀).preimage (contMDiff_seamPointSnd G).continuous)
  have hz₀T : z₀ ∈ T := ⟨(extChartAt (𝓡 n) s₀).map_source (mem_extChartAt_source s₀), by
    simp only [mem_preimage, hz₀, extChartAt_to_inv]
    exact mem_extChartAt_source x₀⟩
  set h : SeamVector n → PointVector n := fun z =>
    extChartAt (𝓡∂ (n + 1)) x₀ (seamPointSnd G ((extChartAt (𝓡 n) s₀).symm z)) with hh
  have hhs : ContDiffOn ℝ ∞ h T :=
    (contMDiff_iff.1 (contMDiff_seamPointSnd G)).2 s₀ x₀
  have hh0 : ∀ z ∈ T, h z 0 = 0 := fun z hz => extChartAt_incl_zero hz.2
  set τ := seamCoordinate G s₀ with hτ
  have hτs : ContDiffOn ℝ ∞ τ T := horizontal.contDiff.comp_contDiffOn hhs
  have hhd : HasFDerivAt h (seamTangentSnd G s₀) z₀ := by
    have hm := ((contMDiff_seamPointSnd G).mdifferentiableAt (by simp) (x := s₀)).hasMFDerivAt.2
    exact hm.hasFDerivAt (by rw [ModelWithCorners.range_eq_univ]; exact univ_mem)
  have hinj : Injective (horizontal.comp (seamTangentSnd G s₀)) := by
    intro v w hvw
    have hzero : ∀ u, seamTangentSnd G s₀ u 0 = 0 := fun u => by
      have h1 := ((EuclideanSpace.proj (0 : Fin (n + 1)) :
        PointVector n →L[ℝ] ℝ).hasFDerivAt.comp z₀ hhd).congr_of_eventuallyEq
        (f₁ := fun _ : SeamVector n => (0 : ℝ))
        (eventually_of_mem (hTo.mem_nhds hz₀T) fun z hz => (hh0 z hz).symm)
      exact (DFunLike.congr_fun (h1.unique (hasFDerivAt_const 0 z₀)) u :)
    refine injective_seamTangentSnd G s₀ ?_
    rw [← seamInclusion_horizontal (hzero v), ← seamInclusion_horizontal (hzero w)]
    exact congrArg seamInclusion hvw
  let A := (LinearEquiv.ofInjectiveEndo (horizontal.comp (seamTangentSnd G s₀)).toLinearMap
    hinj).toContinuousLinearEquiv
  have hA : HasFDerivAt τ (A : SeamVector n →L[ℝ] SeamVector n) z₀ :=
    horizontal.hasFDerivAt.comp z₀ hhd
  have hat : ContDiffAt ℝ ∞ τ z₀ := hτs.contDiffAt (hTo.mem_nhds hz₀T)
  set e := hat.toOpenPartialHomeomorph τ hA (by simp) with he
  have hec : (e : SeamVector n → SeamVector n) = τ :=
    hat.toOpenPartialHomeomorph_coe hA (by simp)
  have hze : z₀ ∈ e.source := hat.mem_toOpenPartialHomeomorph_source hA (by simp)
  set V := e.source ∩ (T ∩ {z | (fderiv ℝ τ z).det ≠ 0}) with hV
  have hdet : IsOpen (T ∩ {z | (fderiv ℝ τ z).det ≠ 0}) :=
    (ContinuousLinearMap.continuous_det.comp_continuousOn
      (hτs.continuousOn_fderiv_of_isOpen hTo (by simp))).isOpen_inter_preimage hTo
        isOpen_compl_singleton
  have hVo : IsOpen V := e.open_source.inter hdet
  have hz₀V : z₀ ∈ V := ⟨hze, hz₀T, by
    show (fderiv ℝ τ z₀).det ≠ 0
    rw [hA.fderiv]
    exact (LinearEquiv.isUnit_det' A.toLinearEquiv).ne_zero⟩
  have hWo : IsOpen (e '' V) := e.isOpen_image_of_subset_source hVo inter_subset_left
  have hkey : ∀ a ∈ e '' V, e.symm a ∈ V ∧ τ (e.symm a) = a ∧ a ∈ e.target := by
    rintro _ ⟨z, hz, rfl⟩
    rw [e.left_inv hz.1]
    exact ⟨hz, (congrFun hec z).symm, e.map_source hz.1⟩
  have hψ : ∀ a ∈ e '' V, ContDiffAt ℝ ∞ e.symm a ∧ Injective (fderiv ℝ e.symm a) := fun a ha => by
    obtain ⟨hV', hval, htgt⟩ := hkey a ha
    have hd : HasFDerivAt τ (fderiv ℝ τ (e.symm a)) (e.symm a) :=
      ((hτs.contDiffAt (hTo.mem_nhds hV'.2.1)).differentiableAt (by simp)).hasFDerivAt
    let B := (LinearMap.equivOfDetNeZero (fderiv ℝ τ (e.symm a)).toLinearMap
      hV'.2.2).toContinuousLinearEquiv
    have hB : HasFDerivAt e (B : SeamVector n →L[ℝ] SeamVector n) (e.symm a) := by
      rw [hec]; exact hd
    refine ⟨e.contDiffAt_symm htgt hB (by rw [hec]; exact hτs.contDiffAt (hTo.mem_nhds hV'.2.1)),
      ?_⟩
    rw [(e.hasFDerivAt_symm htgt hB).fderiv]
    exact B.symm.injective
  refine ⟨e.symm, e '' V, hWo, ⟨z₀, hz₀V, congrFun hec z₀⟩,
    fun a ha => (hψ a ha).1.contDiffWithinAt, fun a ha => (hkey a ha).1.2.1.1, ?_, ?_, ?_,
    fun a ha => ⟨(hψ a ha).2, (hkey a ha).1.2.1.2, ?_⟩⟩
  · intro a ha b hb hab
    rw [← (hkey a ha).2.1, hab, (hkey b hb).2.1]
  · rw [show e.symm '' (e '' V) = V from e.toPartialEquiv.symm_image_image_of_subset_source
      inter_subset_left]
    exact hVo
  · rw [← congrFun hec z₀]
    exact e.left_inv hze
  · exact (seamInclusion_horizontal (hh0 _ (hkey a ha).1.2.1)).symm.trans
      (congrArg seamInclusion (hkey a ha).2.1)

end QuantisationTheory.BVBFV

end
