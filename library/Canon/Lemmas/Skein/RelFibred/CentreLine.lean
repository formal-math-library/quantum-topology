/-
The centre line of a collar of a surface is a graph over the inward coordinate.
-/
import Canon.Lemmas.Skein.RelFibred.ThinClean
import Canon.Lemmas.Surface.SmoothRelMulticurveGraph
import Canon.Lemmas.Brouwer.InvarianceOfDimension
import Canon.Lemmas.Manifold.BoundaryLevelSet
import Canon.Lemmas.Manifold.PointsInto

/-!
# The centre line of a collar as a graph

Let `χ` be smooth local coordinates of a surface `F` with values in the closed half-plane whose
image contains the half disc of radius `2`.  The *centre line* of the collar of `χ` is the curve
`σ ↦ χ⁻¹ (σ, 0)`, `σ ≥ 0`: it starts at the boundary point `z = χ⁻¹ (0, 0)` and leaves the
boundary transversally.  Read in the preferred chart at `z`, whose first coordinate is the
inward one, it is therefore near `z` the graph of a smooth function of the first coordinate.

## Main results

* `Skein.RelFibred.mfderiv_inwardCoord_eq_zero`: the differential of the inward coordinate of
  smooth half-plane coordinates vanishes on the vectors tangent to the boundary.
* `Skein.RelFibred.mfderivWithin_centreLine_notMem`: the centre line is transverse to the
  boundary at its starting point.
* `Skein.RelFibred.exists_contDiff_graph_centreLine`: near `z`, the points of the graph of a
  smooth function, in the preferred chart at `z`, lie on the centre line.
-/

open scoped Manifold ContDiff Topology
open Set

namespace Skein.RelFibred

open Skein.SurfaceDiagram

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {χ : OpenPartialHomeomorph F (EuclideanHalfSpace 2)}

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The inward coordinate of smooth half-plane coordinates is a smooth function on their
domain. -/
theorem contMDiffOn_inwardCoord (hχ : IsSmoothChart (𝓡∂ 2) χ) :
    ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (fun y => (χ y).1 0) χ.source :=
  (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contMDiff.comp_contMDiffOn
    (((𝓡∂ 2).contMDiff (n := ∞)).comp_contMDiffOn hχ.1)

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The differential of the inward coordinate of smooth half-plane coordinates vanishes on the
vectors tangent to the boundary. -/
theorem mfderiv_inwardCoord_eq_zero (hχ : IsSmoothChart (𝓡∂ 2) χ) {z : F} (hz : z ∈ χ.source)
    {v : TangentSpace (𝓡∂ 2) z} (hv : v ∈ Manifold.boundaryTangentSpace (𝓡∂ 2) z) :
    mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) (fun y => (χ y).1 0) z v = 0 := by
  have hle : Manifold.boundaryTangentSpace (𝓡∂ 2) z ≤
      LinearMap.ker (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) (fun y => (χ y).1 0) z).toLinearMap := by
    refine Submodule.span_le.2 ?_
    rintro w ⟨ε, hε, c, hc, hcb, rfl, rfl⟩
    have hmd : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 2) c 0 :=
      ((hc 0 ⟨by linarith, hε⟩).contMDiffAt (Ioo_mem_nhds (by linarith) hε)).mdifferentiableAt
        (by simp)
    have hfz : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℝ) (fun y => (χ y).1 0) (c 0) :=
      ((contMDiffOn_inwardCoord hχ (c 0) hz).contMDiffAt
        (χ.open_source.mem_nhds hz)).mdifferentiableAt (by simp)
    have h1 := mfderiv_comp (0 : ℝ) hfz hmd
    have h2 : (fun y => (χ y).1 0) ∘ c =ᶠ[𝓝 (0 : ℝ)] fun _ => (0 : ℝ) := by
      filter_upwards [hmd.continuousAt.preimage_mem_nhds (χ.open_source.mem_nhds hz),
        Ioo_mem_nhds (by linarith : -ε < 0) hε] with t ht1 ht2
      exact (Brouwer.isBoundaryPoint_halfSpace_iff χ ht1).1 (hcb t ht2)
    rw [h2.mfderiv_eq, mfderiv_const] at h1
    have h3 := congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) h1
    exact h3.symm
  exact hle hv

omit [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] in
/-- The points of the centre line `[0, 1] × {0}` lie in the half disc of radius `2`. -/
theorem norm_halfPoint_zero_lt {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) : ‖(halfPoint σ 0).1‖ < 2 :=
  norm_halfPoint_lt hσ.2 (by norm_num)

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The centre line of a collar is smooth. -/
theorem contMDiffOn_centreLine (hχ : IsSmoothChart (𝓡∂ 2) χ)
    (hball : {z : EuclideanHalfSpace 2 | ‖z.1‖ < 2} ⊆ χ.target) :
    ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (fun σ : ℝ => χ.symm (halfPoint σ 0)) (Icc 0 1) := by
  have h1 : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (fun σ : ℝ => halfPoint σ 0) (Icc 0 1) := by
    simp only [halfPoint_eq_pt]
    exact HalfPlaneBand.contMDiffOn_pt contDiffOn_id contDiffOn_const fun q hq => hq.1
  exact hχ.2.comp h1 fun σ hσ => hball (norm_halfPoint_zero_lt hσ)

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- **The centre line of a collar is transverse to the boundary** at its starting point. -/
theorem mfderivWithin_centreLine_notMem (hχ : IsSmoothChart (𝓡∂ 2) χ)
    (hball : {z : EuclideanHalfSpace 2 | ‖z.1‖ < 2} ⊆ χ.target) :
    mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun σ : ℝ => χ.symm (halfPoint σ 0)) (Icc 0 1) 0 (1 : ℝ) ∉
      Manifold.boundaryTangentSpace (𝓡∂ 2) (χ.symm (halfPoint 0 0)) := by
  intro hv
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hz : χ.symm (halfPoint 0 0) ∈ χ.source := χ.map_target (hball (norm_halfPoint_zero_lt h0))
  have hfz : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℝ) (fun y => (χ y).1 0) (χ.symm (halfPoint 0 0)) :=
    ((contMDiffOn_inwardCoord hχ _ hz).contMDiffAt
      (χ.open_source.mem_nhds hz)).mdifferentiableAt (by simp)
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc (0 : ℝ) 1) 0 :=
    (uniqueDiffOn_Icc zero_lt_one 0 h0).uniqueMDiffWithinAt
  have h1 := mfderiv_comp_mfderivWithin (0 : ℝ) hfz
    ((contMDiffOn_centreLine hχ hball 0 h0).mdifferentiableWithinAt (by simp)) hu
  have h2 : mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
      ((fun y => (χ y).1 0) ∘ fun σ : ℝ => χ.symm (halfPoint σ 0)) (Icc 0 1) 0 =
      ContinuousLinearMap.id ℝ ℝ := by
    have h3 : ∀ σ ∈ Icc (0 : ℝ) 1,
        ((fun y => (χ y).1 0) ∘ fun σ : ℝ => χ.symm (halfPoint σ 0)) σ = id σ := by
      intro σ hσ
      simp only [Function.comp_apply, id]
      rw [χ.right_inv (hball (norm_halfPoint_zero_lt hσ))]
      simp [halfPoint, hσ.1]
    rw [mfderivWithin_congr h3 (h3 0 h0)]
    exact mfderivWithin_id hu
  rw [h2] at h1
  have h4 : mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) (fun y => (χ y).1 0) (χ.symm (halfPoint 0 0))
      (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun σ : ℝ => χ.symm (halfPoint σ 0)) (Icc 0 1) 0
        (1 : ℝ)) = (1 : ℝ) := (DFunLike.congr_fun h1 (1 : ℝ)).symm
  rw [mfderiv_inwardCoord_eq_zero hχ hz hv] at h4
  exact (zero_ne_one : (0 : ℝ) ≠ 1) h4

/-- **The centre line of a collar is a graph over the inward coordinate.**  Let `χ` be smooth
half-plane coordinates of a surface whose image contains the half disc of radius `2`, and `z`
the point with the coordinates `(0, 0)`.  There is a smooth function `g` such that the points
near `z` which, read in the preferred chart at `z`, lie on the graph of `g` over the first
coordinate, have second `χ`-coordinate zero; the graph passes through `z`. -/
theorem exists_contDiff_graph_centreLine (hχ : IsSmoothChart (𝓡∂ 2) χ)
    (hball : {z : EuclideanHalfSpace 2 | ‖z.1‖ < 2} ⊆ χ.target) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧
      g 0 = extChartAt (𝓡∂ 2) (χ.symm (halfPoint 0 0)) (χ.symm (halfPoint 0 0)) 1 ∧
      ∀ᶠ y in 𝓝 (χ.symm (halfPoint 0 0)),
        extChartAt (𝓡∂ 2) (χ.symm (halfPoint 0 0)) y 1 =
          g (extChartAt (𝓡∂ 2) (χ.symm (halfPoint 0 0)) y 0) →
        y ∈ χ.source ∧ (χ y).1 1 = 0 := by
  set γ : ℝ → F := fun σ => χ.symm (halfPoint σ 0) with hγdef
  set z : F := χ.symm (halfPoint 0 0) with hzdef
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hmem : ∀ σ ∈ Icc (0 : ℝ) 1, halfPoint σ 0 ∈ χ.target := fun σ hσ =>
    hball (norm_halfPoint_zero_lt hσ)
  have hγ : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ (Icc 0 1) := contMDiffOn_centreLine hχ hball
  have hbd : ∀ σ ∈ Icc (0 : ℝ) 1, ((𝓡∂ 2).IsBoundaryPoint (γ σ) ↔ σ = 0) := by
    intro σ hσ
    rw [Brouwer.isBoundaryPoint_halfSpace_iff χ (χ.map_target (hmem σ hσ)),
      χ.right_inv (hmem σ hσ)]
    simp [halfPoint, hσ.1]
  have hzb : (𝓡∂ 2).IsBoundaryPoint (γ 0) := (hbd 0 h0).2 rfl
  obtain ⟨g, ε, hg, hε, hgraph⟩ := Surface.exists_contDiff_graph_of_transverse hγ h0 zero_lt_one
    hzb (mfderivWithin_centreLine_notMem hχ hball)
  have hzsrc : z ∈ (chartAt (EuclideanHalfSpace 2) z).source := mem_chart_source _ z
  have hz0 : extChartAt (𝓡∂ 2) z z 0 = 0 :=
    (Manifold.HalfSpace.isBoundaryPoint_iff_extChartAt_apply_zero hzsrc).1 hzb
  have hg0 : g 0 = extChartAt (𝓡∂ 2) z z 1 := by
    have h1 := hgraph 0 h0 (by simpa using hε)
    rw [show γ 0 = z from rfl, hz0] at h1
    exact h1.symm
  -- a short piece of the centre line inside the preferred chart at `z`
  have hnhds : γ ⁻¹' (chartAt (EuclideanHalfSpace 2) z).source ∈ 𝓝[Icc 0 1] (0 : ℝ) :=
    (hγ.continuousOn 0 h0).preimage_mem_nhdsWithin
      ((chartAt (EuclideanHalfSpace 2) z).open_source.mem_nhds hzsrc)
  obtain ⟨η, hη, hηsub⟩ := Metric.mem_nhdsWithin_iff.1 hnhds
  set t₁ : ℝ := min (min (ε / 2) (η / 2)) 1 with ht₁
  have ht₁0 : 0 < t₁ := lt_min (lt_min (half_pos hε) (half_pos hη)) zero_lt_one
  have ht₁ε : t₁ < ε := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (half_lt_self hε)
  have ht₁η : t₁ < η :=
    lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) (half_lt_self hη)
  have ht₁1 : t₁ ≤ 1 := min_le_right _ _
  have hsrc : ∀ t ∈ Icc 0 t₁, γ t ∈ (chartAt (EuclideanHalfSpace 2) z).source := by
    intro t ht
    refine hηsub ⟨?_, ht.1, ht.2.trans ht₁1⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    exact lt_of_le_of_lt ht.2 ht₁η
  have hc₀ : ContinuousOn (fun t => extChartAt (𝓡∂ 2) z (γ t) 0) (Icc 0 t₁) := by
    have h1 : ContinuousOn (fun t => extChartAt (𝓡∂ 2) z (γ t)) (Icc 0 t₁) :=
      (continuousOn_extChartAt (I := 𝓡∂ 2) z).comp
        (hγ.continuousOn.mono (Icc_subset_Icc_right ht₁1))
        fun t ht => by rw [extChartAt_source]; exact hsrc t ht
    exact ((EuclideanSpace.proj (0 : Fin 2) :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous.comp_continuousOn h1)
  have hnn : ∀ y : F, 0 ≤ extChartAt (𝓡∂ 2) z y 0 := fun y =>
    (chartAt (EuclideanHalfSpace 2) z y).2
  have hpos : 0 < extChartAt (𝓡∂ 2) z (γ t₁) 0 := by
    refine lt_of_le_of_ne (hnn _) fun h => ?_
    have h1 := (Manifold.HalfSpace.isBoundaryPoint_iff_extChartAt_apply_zero
      (hsrc t₁ ⟨ht₁0.le, le_rfl⟩)).2 h.symm
    exact ht₁0.ne' ((hbd t₁ ⟨ht₁0.le, ht₁1⟩).1 h1)
  have hivt := intermediate_value_Icc ht₁0.le hc₀
  refine ⟨g, hg, hg0, ?_⟩
  have hcont : ContinuousAt (fun y => extChartAt (𝓡∂ 2) z y 0) z :=
    (EuclideanSpace.proj (0 : Fin 2) :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous.continuousAt.comp
      (continuousAt_extChartAt (I := 𝓡∂ 2) z)
  have hlt : ∀ᶠ y in 𝓝 z, extChartAt (𝓡∂ 2) z y 0 < extChartAt (𝓡∂ 2) z (γ t₁) 0 :=
    hcont.eventually_lt continuousAt_const (by rw [hz0]; exact hpos)
  filter_upwards [hlt, (chartAt (EuclideanHalfSpace 2) z).open_source.mem_nhds hzsrc]
    with y hy hysrc hgr
  obtain ⟨t, ht, hty⟩ := hivt ⟨by
    change extChartAt (𝓡∂ 2) z (γ 0) 0 ≤ extChartAt (𝓡∂ 2) z y 0
    rw [show γ 0 = z from rfl, hz0]; exact hnn y, hy.le⟩
  simp only at hty
  have ht1 : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans ht₁1⟩
  have h1 := hgraph t ht1 (by
    rw [sub_zero, abs_of_nonneg ht.1]; exact lt_of_le_of_lt ht.2 ht₁ε)
  have h2 : extChartAt (𝓡∂ 2) z (γ t) = extChartAt (𝓡∂ 2) z y := by
    ext i
    fin_cases i
    · exact hty
    · change extChartAt (𝓡∂ 2) z (γ t) 1 = extChartAt (𝓡∂ 2) z y 1
      rw [h1, hgr, hty]
  have h3 : γ t = y := (extChartAt (𝓡∂ 2) z).injOn (by rw [extChartAt_source]; exact hsrc t ht)
    (by rw [extChartAt_source]; exact hysrc) h2
  rw [← h3]
  refine ⟨χ.map_target (hmem t ht1), ?_⟩
  rw [hγdef]
  simp only
  rw [χ.right_inv (hmem t ht1)]
  simp [halfPoint]

end Skein.RelFibred
