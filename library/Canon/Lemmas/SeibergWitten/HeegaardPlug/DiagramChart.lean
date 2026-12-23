/-
Charts at the basepoints of Heegaard diagrams.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Frames.System
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LevelSequence

/-!
# Charts at basepoints

The circles of a Heegaard diagram with analytic data do not meet a disc at the basepoint.  So its
surface has a chart with which a field of the plug can be built.

## Main result

* `SeibergWitten.HeegaardPlug.exists_isPlugDiagram`
-/

open FloerTheory.AbsoluteGrading HeegaardFloer Manifold Metric Set
open scoped ContDiff Topology

/-- In every neighbourhood of a point of a Riemann surface there is a disc at the point. -/
private theorem exists_disc {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [IsManifold 𝓘(ℂ) ω S] {z : S} {U : Set S} (hU : U ∈ 𝓝 z) :
    ∃ c ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, c.symm 0 = z ∧ closedBall 0 2 ⊆ c.target ∧
      c.symm '' closedBall 0 2 ⊆ U := by
  set e := chartAt ℂ z
  have hz : z ∈ e.source := mem_chart_source ℂ z
  have h1 : e.target ∩ e.symm ⁻¹' U ∈ 𝓝 (e z) := Filter.inter_mem (e.open_target.mem_nhds
    (e.map_source hz)) (e.continuousAt_symm (e.map_source hz) (by rwa [e.left_inv hz]))
  obtain ⟨r, hr, h2⟩ := nhds_basis_closedBall.mem_iff.1 h1
  have hr' : ((r / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (half_pos hr).ne'
  have h3 (w : ℂ) (hw : w ∈ closedBall 0 2) : ((r / 2 : ℝ) : ℂ) * w + e z ∈ closedBall (e z) r := by
    rw [mem_closedBall_iff_norm, add_sub_cancel_right, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (half_pos hr).le]
    linarith [mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hw) (half_pos hr).le]
  refine ⟨e.transHomeomorph (affineHomeomorph ((r / 2 : ℝ) : ℂ) (e z) hr').symm,
    OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ ?_, ?_,
    fun w hw => (h2 (h3 w hw)).1, ?_⟩
  · exact (contMDiff_iff_contDiff.2 ((contDiff_id.sub contDiff_const).div_const _) :
      ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω fun w => (w - e z) / ((r / 2 : ℝ) : ℂ)).comp_contMDiffOn
        contMDiffOn_chart
  · refine contMDiffOn_chart_symm.comp ?_ fun w hw => hw
    exact (contMDiff_iff_contDiff.2 ((contDiff_const.mul contDiff_id).add contDiff_const) :
      ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω fun w => ((r / 2 : ℝ) : ℂ) * w + e z).contMDiffOn
  · show e.symm (((r / 2 : ℝ) : ℂ) * 0 + e z) = z
    rw [mul_zero, zero_add, e.left_inv hz]
  · rintro _ ⟨w, hw, rfl⟩
    exact (h2 (h3 w hw)).2

namespace SeibergWitten.HeegaardPlug

/-- **Charts at basepoints**, for plugs of a Heegaard diagram with analytic data. -/
theorem exists_isPlugDiagram {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [T2Space Y]
    {o : Manifold.Orientation (𝓡 3) Y} (E : AnalyticDiagram o) :
    ∃ c : OpenPartialHomeomorph E.Surface ℂ, c.symm 0 = E.basepoint ∧
      ∀ T, 6 < T → Irrational T → IsPlugDiagram E.upper E.lower c T := by
  have hu := isPointedSystem_upper E
  have hl := isPointedSystem_lower E
  obtain ⟨h1, h2, h3⟩ := DiagramClasses.isCurveFamily_and_crosses E.isDiagram (a := E.lower)
    (b := E.upper) fun _ _ => ⟨rfl, rfl⟩
  obtain ⟨c, hc, h4, h5, h6⟩ := exists_disc
    ((hu.isClosed_iUnion.union hl.isClosed_iUnion).isOpen_compl.mem_nhds (x := E.basepoint) (by
      rw [mem_compl_iff, mem_union, mem_iUnion, mem_iUnion]
      exact not_or.2 ⟨not_exists.2 hu.notMem, not_exists.2 hl.notMem⟩))
  have h7 := disjoint_compl_right.mono_right h6
  have hs {a : Circle → E.Surface} (ha : IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ a) :
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => a (Circle.exp θ) :=
    ha.contMDiff.comp contMDiff_circleExp
  exact ⟨c, h4, fun T hT hT' => {
    isCurveFamily_lower := h2
    isCurveFamily_upper := h1
    crosses i j s t h := fun h8 => h3 j i t s h.symm (by
      rw [← neg_eq_zero, ← h8]
      simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]
      ring)
    contMDiff_lower i := hs (hu.isSmoothEmbedding i)
    contMDiff_upper i := hs (hl.isSmoothEmbedding i)
    isConnected_lower := hu.isConnected_compl
    isConnected_upper := hl.isConnected_compl
    mem_maximalAtlas := hc
    closedBall_subset := h5
    disjoint_lower i := h7.mono_left
      (subset_union_of_subset_left (subset_iUnion (fun i => range (E.upper i)) i) _)
    disjoint_upper i := h7.mono_left
      (subset_union_of_subset_right (subset_iUnion (fun i => range (E.lower i)) i) _)
    lt := hT
    irrational := hT' }⟩

end SeibergWitten.HeegaardPlug
