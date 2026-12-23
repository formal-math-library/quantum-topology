/-
Charts, interior points and factors for forms carried across a seam.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.OperatorSide.CutEdgeProduct
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.PointFunction
import Canon.Lemmas.Manifold.InteriorInfinite
import Canon.Lemmas.Manifold.Propagator.FormsOn
import Canon.Lemmas.Manifold.DifferentialForm.Leibniz
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.CrossSmooth
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.SeamFibreBoundary

/-!
# Preparations for the differential of a representative carried across a seam

Forms smooth on an open set that agree at its interior points agree on it, a chart at a point off
a closed set has coordinates in a relatively open part of the half-space, and three factors pulled
back from the two factors of a product split on vectors of the two factors.

## Main results

* `QuantisationTheory.BVBFV.eq_of_eq_interior`: agreement at interior points suffices.
* `QuantisationTheory.BVBFV.exists_isOpen_coordinates`: the coordinates off a closed set.
* `QuantisationTheory.BVBFV.wedgeValue_fst_pair`: the split of three factors.
-/

open Set Filter
open scoped Manifold ContDiff Topology
open _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

section Chart

variable {n : ℕ} {P : PolarisedManifold n}

/-- The coordinates of the half-space are those of non-negative first coordinate. -/
theorem range_pointModel :
    range (𝓡∂ (n + 1)) = {u : PointVector n | 0 ≤ EuclideanSpace.proj (0 : Fin (n + 1)) u} :=
  range_modelWithCornersEuclideanHalfSpace (n + 1)

/-- The coordinates at a point off a closed set of the points off it. -/
theorem exists_isOpen_coordinates {A : Set P.M} (hA : IsClosed A) {x₀ : P.M} (hx : x₀ ∉ A) :
    ∃ O : Set (PointVector n), IsOpen O ∧ extChartAt (𝓡∂ (n + 1)) x₀ x₀ ∈ O ∧
      O ∩ range (𝓡∂ (n + 1)) ⊆
        (extChartAt (𝓡∂ (n + 1)) x₀).target ∩ (extChartAt (𝓡∂ (n + 1)) x₀).symm ⁻¹' Aᶜ := by
  set c := chartAt (EuclideanHalfSpace (n + 1)) x₀
  refine ⟨(𝓡∂ (n + 1)).symm ⁻¹' (c.target ∩ c.symm ⁻¹' Aᶜ),
    (c.isOpen_inter_preimage_symm hA.isOpen_compl).preimage (𝓡∂ (n + 1)).continuous_symm, ?_,
    fun u hu => ⟨?_, hu.1.2⟩⟩
  · refine ⟨?_, ?_⟩
    · have h := mem_extChartAt_target (I := 𝓡∂ (n + 1)) x₀
      rw [extChartAt_target] at h
      exact h.1
    · show (extChartAt (𝓡∂ (n + 1)) x₀).symm (extChartAt (𝓡∂ (n + 1)) x₀ x₀) ∈ Aᶜ
      rwa [extChartAt_to_inv]
  · rw [extChartAt_target]
    exact ⟨hu.1.1, hu.2⟩

/-- The coordinates of an interior point in a chart are interior. -/
theorem mem_interiorTarget {x₀ x : P.M} (hx : x ∈ (extChartAt (𝓡∂ (n + 1)) x₀).source)
    (hi : (𝓡∂ (n + 1)).IsInteriorPoint x) :
    extChartAt (𝓡∂ (n + 1)) x₀ x ∈ interiorTarget x₀ := by
  refine ⟨(extChartAt (𝓡∂ (n + 1)) x₀).map_source hx, ?_⟩
  rw [extChartAt_source] at hx
  exact interior_mono (extChartAt_target_subset_range x₀)
    ((ModelWithCorners.isInteriorPoint_iff_of_mem_atlas (n := (∞ : ℕ∞ω)) (by simp)
      (chart_mem_atlas _ x₀) hx).1 hi)

/-- **Agreement at interior points suffices** for forms smooth on an open set. -/
theorem eq_of_eq_interior {k : ℕ} {U : Set P.M} (hU : IsOpen U)
    {η η' : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin k]→L[ℝ] ℝ}
    (h : Manifold.IsSmoothFormOn (𝓡∂ (n + 1)) U η)
    (h' : Manifold.IsSmoothFormOn (𝓡∂ (n + 1)) U η')
    (he : ∀ x ∈ U, (𝓡∂ (n + 1)).IsInteriorPoint x → η x = η' x) {x : P.M} (hx : x ∈ U) :
    η x = η' x := by
  set e := extChartAt (𝓡∂ (n + 1)) x
  have hN : interior (range (𝓡∂ (n + 1))) ∩ (e.target ∩ e.symm ⁻¹' U) ∈
      𝓝[interior (range (𝓡∂ (n + 1)))] (e x) := by
    refine inter_mem self_mem_nhdsWithin (nhdsWithin_mono _ interior_subset ?_)
    refine inter_mem (extChartAt_target_mem_nhdsWithin x) (mem_nhdsWithin_of_mem_nhds ?_)
    refine (continuousAt_extChartAt_symm x).preimage_mem_nhds (hU.mem_nhds ?_)
    rwa [extChartAt_to_inv]
  have hne : (𝓝[interior (range (𝓡∂ (n + 1)))] (e x)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.1
      ((𝓡∂ (n + 1)).range_subset_closure_interior (mem_range_self _))
  have hv : ∀ u ∈ interior (range (𝓡∂ (n + 1))) ∩ (e.target ∩ e.symm ⁻¹' U),
      Manifold.formInChartB (𝓡∂ (n + 1)) x η u = Manifold.formInChartB (𝓡∂ (n + 1)) x η' u := by
    intro u hu
    have hint : (𝓡∂ (n + 1)).IsInteriorPoint (e.symm u) := by
      have hsrc := e.map_target hu.2.1
      rw [extChartAt_source] at hsrc
      rw [ModelWithCorners.isInteriorPoint_iff_of_mem_atlas (n := (∞ : ℕ∞ω)) (by simp)
        (chart_mem_atlas _ x) hsrc]
      show e (e.symm u) ∈ _
      rw [e.right_inv hu.2.1]
      exact interior_maximal inter_subset_left (isOpen_interiorTarget x) ⟨hu.2.1, hu.1⟩
    exact congrArg (fun a : PointVector n [⋀^Fin k]→L[ℝ] ℝ => a.compContinuousLinearMap
      (tangentCoordChange (𝓡∂ (n + 1)) x (e.symm u) (e.symm u))) (he _ hu.2.2 hint)
  have hd := tendsto_nhds_unique_of_eventuallyEq
    ((h x hx).continuousWithinAt.mono interior_subset).tendsto
    ((h' x hx).continuousWithinAt.mono interior_subset).tendsto (eventually_of_mem hN hv)
  exact ContinuousAlternatingMap.ext fun v => (Manifold.formInChart_self x η v).symm.trans
    ((congrArg (fun a : PointVector n [⋀^Fin k]→L[ℝ] ℝ => a v) hd).trans
      (Manifold.formInChart_self x η' v))

end Chart

/-- Three factors pulled back from the two factors of a product, the first from the first. -/
theorem wedgeValue_fst_pair {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {k p q N r : ℕ} (hr : k = N → p + q = r)
    (a : V [⋀^Fin k]→L[ℝ] ℝ) (b : W [⋀^Fin p]→L[ℝ] ℝ) (c : W [⋀^Fin q]→L[ℝ] ℝ)
    (v : Fin N → V) (w : Fin r → W) :
    wedgeValue [HomForm.comp ⟨k, a⟩ (ContinuousLinearMap.fst ℝ V W),
        HomForm.comp ⟨p, b⟩ (ContinuousLinearMap.snd ℝ V W),
        HomForm.comp ⟨q, c⟩ (ContinuousLinearMap.snd ℝ V W)] (pairFrame v w) =
      if h : k = N then a (v ∘ Fin.cast h) * wedgeValue [⟨p, b⟩, ⟨q, c⟩] w else 0 := by
  split
  · next h =>
    subst h
    refine (wedgeValue_fst_snd [⟨k, a⟩] [⟨p, b⟩, ⟨q, c⟩] (by simp [degreeSum])
      (by simpa [degreeSum] using hr rfl) v w).trans ?_
    rw [wedgeValue_singleton_apply]
    rfl
  · next h => exact wedgeValue_cons_fst_eq_zero a [⟨p, b⟩, ⟨q, c⟩] v w h

end QuantisationTheory.BVBFV
