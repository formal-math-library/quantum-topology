/-
The quotient of a function that vanishes on the boundary by the height.
-/
import Canon.Lemmas.Analysis.Seeley.LocalExtension
import Canon.Lemmas.Manifold.BoundaryLevelSet

/-!
# Functions that vanish on the boundary

## Main result

* `Manifold.tendsto_inv_smul_boundary`: a smooth function that vanishes on the boundary of a
  manifold, divided by the height in a chart, tends to its inward derivative.
-/

open Asymptotics Filter Function Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace Manifold

variable {n : ℕ} [NeZero n] {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace n) W]
  [IsManifold (𝓡∂ n) ∞ W] {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
  [CompleteSpace G]

/-- A function that vanishes on the boundary, divided by the height in a chart, tends to its inward
derivative. -/
theorem tendsto_inv_smul_boundary {h : W → G} {p : W} (hp : (𝓡∂ n).IsBoundaryPoint p)
    (hh : ∀ᶠ w in 𝓝 p, ContMDiffAt (𝓡∂ n) 𝓘(ℝ, G) ∞ h w)
    (h0 : ∀ᶠ w in 𝓝 p, (𝓡∂ n).IsBoundaryPoint w → h w = 0) :
    Tendsto (fun w => (extChartAt (𝓡∂ n) p w 0)⁻¹ • h w)
      (𝓝[{w | ¬(𝓡∂ n).IsBoundaryPoint w}] p)
      (𝓝 (mfderiv (𝓡∂ n) 𝓘(ℝ, G) h p (EuclideanSpace.single 0 (1 : ℝ)))) := by
  set I := 𝓡∂ n
  let φ := extChartAt I p
  have hrange : range I = {y : EuclideanSpace ℝ (Fin n) | 0 ≤ y 0} :=
    range_modelWithCornersEuclideanHalfSpace n
  have hb {w : W} (hw : w ∈ φ.source) : I.IsBoundaryPoint w ↔ φ w 0 = 0 :=
    HalfSpace.isBoundaryPoint_iff_extChartAt_apply_zero (by rwa [← extChartAt_source I])
  have hsymm : Tendsto φ.symm (𝓝 (φ p)) (𝓝 p) := by
    have h1 := continuousAt_extChartAt_symm (I := I) p
    rwa [ContinuousAt, extChartAt_to_inv] at h1
  -- the function in the chart, extended across the boundary
  obtain ⟨U, hU, hhU⟩ : ∃ U ∈ 𝓝 (φ p), ∀ y ∈ U ∩ {y | 0 ≤ y 0}, y ∈ φ.target ∧
      ContMDiffAt I 𝓘(ℝ, G) ∞ h (φ.symm y) ∧ (I.IsBoundaryPoint (φ.symm y) → h (φ.symm y) = 0) := by
    rw [← hrange]
    have h1 : ∀ᶠ y in 𝓝[range I] φ p, y ∈ φ.target := extChartAt_target_mem_nhdsWithin p
    exact mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (h1.and
      ((hsymm.mono_left nhdsWithin_le_nhds).eventually (hh.and h0)))
  obtain ⟨f, O, hO, hcO, hf, hfh⟩ := SeeleyExtension.exists_contDiffOn_extension_halfSpace_nhds
    (EuclideanSpace.proj (0 : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (e := EuclideanSpace.single 0 1) (by simp) (a := 0) (x := φ p) (U := U) (f := h ∘ φ.symm)
    (fun y hy => contMDiffWithinAt_iff_contDiffWithinAt.1
      ((hhU y hy).2.1.comp_contMDiffWithinAt y ((contMDiffOn_extChartAt_symm p y (hhU y hy).1).mono
        fun z hz => (hhU z hz).1))) hU
  have hs : HasStrictFDerivAt f (fderiv ℝ f (φ p)) (φ p) :=
    (hf.contDiffAt (hO.mem_nhds hcO)).hasStrictFDerivAt (by simp)
  let e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single 0 1
  have hfd : fderiv ℝ f (φ p) e = mfderiv I 𝓘(ℝ, G) h p e := by
    have hc : φ p ∈ range I := mem_range_self _
    have h1 : f =ᶠ[𝓝[range I] φ p] h ∘ φ.symm := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hcO), self_mem_nhdsWithin] with z hz
        hz'
      exact hfh z hz (by rwa [hrange] at hz')
    rw [(hh.self_of_nhds.mdifferentiableAt (by simp)).mfderiv]
    change _ = fderivWithin ℝ (h ∘ φ.symm) (range I) (φ p) e
    rw [← h1.fderivWithin_eq_of_mem hc, hs.hasFDerivAt.differentiableAt.fderivWithin
      (I.uniqueDiffOn _ hc)]
  rw [← hfd]
  -- the point on the boundary under the point `w`
  let y (w : W) : EuclideanSpace ℝ (Fin n) := φ w - φ w 0 • e
  have hφ : Tendsto φ (𝓝 p) (𝓝 (φ p)) := continuousAt_extChartAt p
  have hy : Tendsto y (𝓝 p) (𝓝 (φ p)) := by
    have h1 : Continuous fun z : EuclideanSpace ℝ (Fin n) => z - z 0 • e := by fun_prop
    have h2 := (h1.tendsto (φ p)).comp hφ
    rwa [(hb (mem_extChartAt_source p)).1 hp, zero_smul, sub_zero] at h2
  have hy0 (w : W) : y w 0 = 0 := by simp [y, e]
  have h1 : (fun w => h w - φ w 0 • fderiv ℝ f (φ p) e) =o[𝓝 p] fun w => φ w 0 := by
    refine ((hs.isLittleO.comp_tendsto (hφ.prodMk_nhds hy)).trans_isBigO
      (.of_bound 1 (.of_forall fun w => ?_))).congr' ?_ .rfl
    · simp [y, e, norm_smul]
    · filter_upwards [extChartAt_source_mem_nhds (I := I) p, hφ.eventually (hO.mem_nhds hcO),
        hy.eventually (hO.mem_nhds hcO), hy.eventually hU] with w hw hwO hyO hyU
      have h2 := hhU _ ⟨hyU, (hy0 w).ge⟩
      have h3 : φ w ∈ range I := mem_range_self _
      rw [hrange] at h3
      have h4 : f (φ w) = h w := (hfh _ hwO h3).trans (congrArg h (φ.left_inv hw))
      have h5 : f (y w) = 0 := (hfh _ hyO (hy0 w).ge).trans
        (h2.2.2 ((hb (φ.map_target h2.1)).2 (by rw [φ.right_inv h2.1, hy0])))
      simp [h4, h5, y]
  have h2 := (h1.mono (nhdsWithin_le_nhds
    (s := {w | ¬I.IsBoundaryPoint w}))).tendsto_inv_smul_nhds_zero.add_const (fderiv ℝ f (φ p) e)
  rw [zero_add] at h2
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (extChartAt_source_mem_nhds (I := I) p)]
    with w hw hws
  rw [smul_sub, inv_smul_smul₀ ((hb hws).not.1 hw), sub_add_cancel]

end Manifold
