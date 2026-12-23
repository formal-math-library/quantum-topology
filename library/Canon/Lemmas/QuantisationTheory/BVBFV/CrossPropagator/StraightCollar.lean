/-
Straight coordinates of a collar at a seam point.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.CrossPropagator.ChartPairs
import Canon.Lemmas.QuantisationTheory.BVBFV.CrossPropagator.GermKernel
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.SquashPair

/-!
# Straight coordinates of a collar

A collar gives coordinates near every point of a chart of the seam in which a point is its height
and the chart of the seam at its foot.

## Main results

* `QuantisationTheory.BVBFV.CrossPropagator.exists_straightCollar`
-/

open Metric Set Filter Function
open scoped Manifold ContDiff Topology
open BVBFV
open QuantisationTheory.BVBFV.SeamRegularisation

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.CrossPropagator

variable {n : ℕ} {P : PolarisedManifold n} {S : Type} [TopologicalSpace S]
  [ChartedSpace (SeamVector n) S] [IsManifold (𝓡 n) ∞ S] {seam : S → P.M} {V : Set P.M}
  {B : S × ℝ → P.M} {p : P.M → S} {t : P.M → ℝ} {δ : ℝ}

/-- **Coordinates straight for the collar** exist near every point of a chart of the seam. -/
theorem exists_straightCollar (hC : IsSeamCollar (k := n) seam V B p t δ) (s₀ : S)
    {a₀ : SeamVector n} (ha₀ : a₀ ∈ (extChartAt (𝓡 n) s₀).target) :
    ∃ (y₀ : P.M) (τ : OpenPartialHomeomorph (PointVector n) (PointVector n)),
      seamInclusion a₀ ∈ τ.target ∧ ContDiffOn ℝ ∞ τ.symm τ.target ∧
      (∀ u ∈ τ.target, Injective (fderiv ℝ τ.symm u)) ∧
      MapsTo τ.symm τ.target (interior (extChartAt (𝓡∂ (n + 1)) y₀).target) ∧
      ∀ u ∈ τ.target, horizontal u ∈ (extChartAt (𝓡 n) s₀).target ∧ |u 0| < δ ∧
        (extChartAt (𝓡∂ (n + 1)) y₀).symm (τ.symm u) =
          B ((extChartAt (𝓡 n) s₀).symm (horizontal u), u 0) ∧
        (extChartAt (𝓡∂ (n + 1)) y₀).symm (τ.symm u) ∈ V ∧
        t ((extChartAt (𝓡∂ (n + 1)) y₀).symm (τ.symm u)) = u 0 := by
  set I := 𝓡∂ (n + 1)
  set e₀ := extChartAt (𝓡 n) s₀
  set w := seamInclusion a₀
  set y₀ := B (e₀.symm a₀, (0 : ℝ))
  set φ := extChartAt I y₀
  set p0 : PointVector n →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin (n + 1))
  set c : PointVector n → P.M := fun u => B (e₀.symm (horizontal u), u 0)
  set D : Set (PointVector n) := horizontal ⁻¹' e₀.target ∩ p0 ⁻¹' Ioo (-δ) δ
  have hD : IsOpen D := ((isOpen_extChartAt_target s₀).preimage horizontal.continuous).inter
    (isOpen_Ioo.preimage p0.continuous)
  have hc : ContMDiffOn 𝓘(ℝ, PointVector n) I ∞ c D :=
    hC.contMDiffOn_param.comp
      (((contMDiffOn_extChartAt_symm s₀).comp horizontal.contDiff.contMDiff.contMDiffOn
        fun u hu => hu.1).prodMk p0.contDiff.contMDiff.contMDiffOn)
      fun u hu => ⟨mem_univ _, hu.2⟩
  have hcp : ∀ u ∈ D, c u ∈ V ∧ p (c u) = e₀.symm (horizontal u) ∧ t (c u) = u 0 := fun u hu =>
    hC.param_mem _ ⟨mem_univ _, hu.2⟩
  have hwD : w ∈ D := ⟨by
    show horizontal w ∈ e₀.target
    simpa [w, horizontal_seamInclusion] using ha₀, by
    show w 0 ∈ Ioo (-δ) δ
    simp [w, hC.pos]⟩
  have hcw : c w = y₀ := by simp [c, w, y₀, horizontal_seamInclusion]
  -- the inverse
  set T₀ : Set (PointVector n) :=
    interior φ.target ∩ φ.symm ⁻¹' (V ∩ p ⁻¹' e₀.source)
  have hVs : IsOpen (V ∩ p ⁻¹' e₀.source) :=
    hC.contMDiffOn_retraction.continuousOn.isOpen_inter_preimage hC.isOpen
      (isOpen_extChartAt_source s₀)
  have hT₀ : IsOpen T₀ := ((continuousOn_extChartAt_symm y₀).mono
    interior_subset).isOpen_inter_preimage isOpen_interior hVs
  set g : PointVector n → PointVector n := fun y =>
    t (φ.symm y) • normalVector + seamInclusion (e₀ (p (φ.symm y)))
  have hg : ContDiffOn ℝ ∞ g T₀ := by
    have h1 : ContDiffOn ℝ ∞ (fun y => t (φ.symm y)) T₀ :=
      (hC.contMDiff_height.comp_contMDiffOn ((contMDiffOn_extChartAt_symm y₀).mono
        fun y hy => interior_subset hy.1)).contDiffOn
    have h2 : ContDiffOn ℝ ∞ (fun y => e₀ (p (φ.symm y))) T₀ :=
      ((contMDiffOn_extChartAt (I := 𝓡 n) (x := s₀)).comp
        (hC.contMDiffOn_retraction.comp ((contMDiffOn_extChartAt_symm y₀).mono
          fun y hy => interior_subset hy.1) fun y hy => hy.2.1)
        fun y hy => by
          have h := hy.2.2
          rwa [mem_preimage, extChartAt_source] at h).contDiffOn
    exact (h1.smul contDiffOn_const).add (seamInclusion.contDiff.comp_contDiffOn h2)
  -- its domain
  set U : Set (PointVector n) := D ∩ c ⁻¹' (φ.source ∩ φ ⁻¹' interior φ.target)
  have hU : IsOpen U := hc.continuousOn.isOpen_inter_preimage hD
    ((continuousOn_extChartAt y₀).isOpen_inter_preimage (isOpen_extChartAt_source y₀)
      isOpen_interior)
  have hψ : ContDiffOn ℝ ∞ (φ ∘ c) U :=
    ((contMDiffOn_extChartAt (I := I) (x := y₀)).comp (hc.mono inter_subset_left) fun u hu => by
      have h := hu.2.1
      rwa [extChartAt_source] at h).contDiffOn
  have hcU : ∀ u ∈ U, φ.symm (φ (c u)) = c u := fun u hu => φ.left_inv hu.2.1
  have hfwd : ∀ u ∈ U, φ (c u) ∈ T₀ ∧ g (φ (c u)) = u := fun u hu => by
    obtain ⟨h1, h2, h3⟩ := hcp u hu.1
    refine ⟨⟨hu.2.2, ?_⟩, ?_⟩
    · rw [mem_preimage, hcU u hu]
      exact ⟨h1, by rw [mem_preimage, h2]; exact e₀.map_target hu.1.1⟩
    · show t (φ.symm (φ (c u))) • normalVector + seamInclusion (e₀ (p (φ.symm (φ (c u))))) = u
      rw [hcU u hu, h3, h2, e₀.right_inv hu.1.1]
      exact (eq_height_add_horizontal u).symm
  have hbwd : ∀ y ∈ T₀, g y ∈ U ∧ φ (c (g y)) = y := fun y hy => by
    have hh : horizontal (g y) = e₀ (p (φ.symm y)) := by
      simp [g, horizontal_normalVector, horizontal_seamInclusion]
    have h0 : g y 0 = t (φ.symm y) := by simp [g, normalVector]
    obtain ⟨h1, h2⟩ := hC.param_inverse _ hy.2.1
    have hgc : c (g y) = φ.symm y := by
      show B (e₀.symm (horizontal (g y)), g y 0) = _
      rw [hh, h0, e₀.left_inv hy.2.2, h2]
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · show horizontal (g y) ∈ e₀.target
      rw [hh]
      exact e₀.map_source hy.2.2
    · show g y 0 ∈ Ioo (-δ) δ
      rw [h0]
      exact abs_lt.1 h1
    · rw [mem_preimage, hgc]
      refine ⟨φ.map_target (interior_subset hy.1), ?_⟩
      rw [mem_preimage, φ.right_inv (interior_subset hy.1)]
      exact hy.1
    · rw [hgc, φ.right_inv (interior_subset hy.1)]
  let τ : OpenPartialHomeomorph (PointVector n) (PointVector n) :=
    { toFun := g
      invFun := φ ∘ c
      source := T₀
      target := U
      map_source' := fun y hy => (hbwd y hy).1
      map_target' := fun u hu => (hfwd u hu).1
      left_inv' := fun y hy => (hbwd y hy).2
      right_inv' := fun u hu => (hfwd u hu).2
      open_source := hT₀
      open_target := hU
      continuousOn_toFun := hg.continuousOn
      continuousOn_invFun := hψ.continuousOn }
  refine ⟨y₀, τ, ?_, hψ, fun u hu => ?_, fun u hu => hu.2.2, fun u hu => ?_⟩
  · refine ⟨hwD, ?_⟩
    rw [mem_preimage, hcw]
    refine ⟨mem_extChartAt_source y₀, ?_⟩
    show φ y₀ ∈ interior φ.target
    exact ModelWithCorners.isInteriorPoint_iff.1 (hC.isInteriorPoint y₀ (hcw ▸ (hcp w hwD).1))
  · have h1 : HasFDerivAt (φ ∘ c) (fderiv ℝ (φ ∘ c) u) u :=
      ((hψ.contDiffAt (hU.mem_nhds hu)).differentiableAt (by simp)).hasFDerivAt
    have h2 : HasFDerivAt g (fderiv ℝ g (φ (c u))) (φ (c u)) :=
      ((hg.contDiffAt (hT₀.mem_nhds (hfwd u hu).1)).differentiableAt (by simp)).hasFDerivAt
    have h3 : HasFDerivAt (id : PointVector n → PointVector n)
        ((fderiv ℝ g (φ (c u))).comp (fderiv ℝ (φ ∘ c) u)) u :=
      (h2.comp u h1 (g := g)).congr_of_eventuallyEq (f₁ := id)
        (eventually_of_mem (hU.mem_nhds hu) fun z hz => ((hfwd z hz).2).symm)
    have h4 := h3.unique (hasFDerivAt_id u)
    intro v v' hv
    have h5 := DFunLike.congr_fun h4
    have h6 : (fderiv ℝ g (φ (c u))).comp (fderiv ℝ (φ ∘ c) u) v =
        (fderiv ℝ g (φ (c u))).comp (fderiv ℝ (φ ∘ c) u) v' :=
      congrArg (fderiv ℝ g (φ (c u))) hv
    rw [h5, h5] at h6
    exact h6
  · obtain ⟨h1, -, h3⟩ := hcp u hu.1
    have h4 : φ.symm ((φ ∘ c) u) = c u := hcU u hu
    refine ⟨hu.1.1, abs_lt.2 hu.1.2, h4, ?_, ?_⟩
    · show φ.symm ((φ ∘ c) u) ∈ V
      rw [h4]
      exact h1
    · show t (φ.symm ((φ ∘ c) u)) = u 0
      rw [h4, h3]

end QuantisationTheory.BVBFV.CrossPropagator

end
