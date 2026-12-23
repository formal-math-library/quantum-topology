/-
Seifert surfaces in 3-manifolds as smooth surfaces with boundary, and their defining functions.
-/
import Canon.Lemmas.Supplements.SeifertMap.DefiningFunction
import Canon.Lemmas.Knot.SeifertSmoothDiscs
import Canon.Lemmas.Manifold.RegularCut
import Canon.Lemmas.Surface.TypeCompact
import Canon.Lemmas.Surface.TypeOrientable

/-!
# Defining functions of Seifert surfaces

The charts that flatten a Seifert surface onto a plane or a half-plane make it a smooth surface with
boundary.  It is orientable, so in an oriented manifold some smooth function vanishes on it with
nonzero differential at its points.

## Main results

* `Supplements.SeifertMap.exists_smoothStructure`: the structure of a smooth surface.
* `Supplements.SeifertMap.exists_surfaceFunction`: the function.
-/

open Function Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace Supplements.SeifertMap

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {F C : Set M}

/-- A chart in which a set is a half-plane, up to a translation by `r`, parametrises the set. -/
theorem exists_pieceChart {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    (he : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) (r : ℝ) {O : Set M} (hO : IsOpen O)
    (hF : ∀ y ∈ e.source ∩ O, y ∈ F ↔ e y 0 = 0 ∧ 0 ≤ e y 1 + r) :
    ∃ c : Manifold.PieceChart (𝓡∂ 2) (𝓡 3) F, c.source = e.source ∩ O := by
  set a : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 r
  have ha : ∀ y : EuclideanSpace ℝ (Fin 3), (Knot.planeProj y + a) 0 = y 1 + r := fun y => by
    simp [a, Knot.planeProj]
  have hc : ContDiff ℝ ∞ fun z => Knot.planeIncl (z - a) :=
    Knot.planeIncl.contDiff.comp (contDiff_id.sub contDiff_const)
  have hr : ∀ y ∈ e.source, e y 0 = 0 → Knot.planeIncl (Knot.planeProj (e y) + a - a) = e y :=
    fun y _ h => by rw [add_sub_cancel_right, Knot.planeIncl_planeProj h]
  refine ⟨{
    source := e.source ∩ O
    domain := (fun z => Knot.planeIncl (z - a)) ⁻¹' (e.target ∩ e.symm ⁻¹' O)
    coord := fun y => Knot.planeProj (e y) + a
    param := fun z => e.symm (Knot.planeIncl (z - a))
    isOpen_source := e.open_source.inter hO
    isOpen_domain := (e.isOpen_inter_preimage_symm hO).preimage hc.continuous
    contMDiffOn_coord := ((Knot.planeProj.contDiff.add contDiff_const).contMDiff.comp_contMDiffOn
      (contMDiffOn_of_mem_maximalAtlas he)).mono inter_subset_left
    contMDiffOn_param := (contMDiffOn_symm_of_mem_maximalAtlas he).comp hc.contMDiff.contMDiffOn
      fun _ h => h.1.1
    coord_mem := ?_
    param_mem := ?_
    param_coord := ?_
    coord_param := ?_ }, rfl⟩
  · rintro y ⟨hy, hyO⟩
    obtain ⟨h0, h1⟩ := (hF y hyO).1 hy
    refine ⟨?_, ?_⟩
    · rw [mem_preimage, hr y hyO.1 h0]
      exact ⟨e.map_source hyO.1, by rw [mem_preimage, e.left_inv hyO.1]; exact hyO.2⟩
    · rw [range_modelWithCornersEuclideanHalfSpace]
      exact h1.trans_eq (ha _).symm
  · rintro z ⟨hz, hzr⟩
    rw [range_modelWithCornersEuclideanHalfSpace] at hzr
    have hm := e.map_target hz.1
    refine ⟨(hF _ ⟨hm, hz.2⟩).2 ?_, hm, hz.2⟩
    rw [← ha, e.right_inv hz.1, Knot.planeProj_planeIncl, sub_add_cancel]
    exact ⟨Knot.planeIncl_apply_zero _, hzr⟩
  · rintro y ⟨hy, hyO⟩
    rw [hr y hyO.1 ((hF y hyO).1 hy).1, e.left_inv hyO.1]
  · rintro z ⟨hz, -⟩
    rw [e.right_inv hz.1, Knot.planeProj_planeIncl, sub_add_cancel]

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- A chart that carries a set onto part of another, carries exactly its points there. -/
theorem mem_iff_of_image_eq {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    {s : Set (EuclideanSpace ℝ (Fin 3))} (h : e '' (e.source ∩ F) = e.target ∩ s) {y : M}
    (hy : y ∈ e.source) : y ∈ F ↔ e y ∈ s := by
  refine ⟨fun hyF => (h.subset ⟨y, ⟨hy, hyF⟩, rfl⟩).2, fun hys => ?_⟩
  obtain ⟨z, ⟨hz, hzF⟩, hzy⟩ := h.superset ⟨e.map_source hy, hys⟩
  rwa [← e.injOn hz hy hzy]

/-- **Surfaces with boundary curve as manifolds.**  A subset of a 3-manifold that is a surface off a
curve and a surface with edge along the curve is a smooth surface with boundary, immersed by the
inclusion. -/
theorem exists_smoothStructure (hF : ∀ p ∈ F \ C, Knot.IsSurfaceAt F p)
    (hC : ∀ p ∈ C, Knot.IsSurfaceWithEdgeAt F C p) :
    ∃ (_ : ChartedSpace (EuclideanHalfSpace 2) F) (_ : IsManifold (𝓡∂ 2) ∞ F),
      ContMDiff (𝓡∂ 2) (𝓡 3) ∞ (Subtype.val : F → M) ∧
      ∀ x : F, Injective (mfderiv (𝓡∂ 2) (𝓡 3) (Subtype.val : F → M) x) := by
  have hc : ∀ x : F, ∃ c : Manifold.PieceChart (𝓡∂ 2) (𝓡 3) F, (x : M) ∈ c.source := fun x => by
    by_cases hx : (x : M) ∈ C
    · obtain ⟨e, he, hxe, h, -⟩ := hC _ hx
      obtain ⟨c, hc⟩ := exists_pieceChart (F := F) he 0 isOpen_univ fun y hy => by
        rw [add_zero]
        exact mem_iff_of_image_eq h hy.1
      exact ⟨c, hc.ge ⟨hxe, mem_univ _⟩⟩
    · obtain ⟨e, he, hxe, h⟩ := hF _ ⟨x.2, hx⟩
      have hcont : Continuous fun y : EuclideanSpace ℝ (Fin 3) => y 1 + (1 - e x 1) := by fun_prop
      obtain ⟨c, hc⟩ := exists_pieceChart he (1 - e x 1)
        (e.isOpen_inter_preimage (isOpen_lt continuous_const hcont)) fun y hy =>
          (mem_iff_of_image_eq h hy.1).trans (and_iff_left (le_of_lt hy.2.2)).symm
      exact ⟨c, hc.ge ⟨hxe, hxe, by simp⟩⟩
  exact ⟨Manifold.PieceChart.chartedSpace hc, Manifold.PieceChart.isManifold hc,
    Manifold.PieceChart.contMDiff_val hc, Manifold.PieceChart.injective_mfderiv_val hc⟩

/-- The first coordinate of a chart has nonzero differential. -/
theorem mfderiv_coord_ne_zero [IsManifold (𝓡 3) ∞ M]
    {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    (he : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) {y : M} (hy : y ∈ e.source) :
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => e y 0) y ≠ 0 := by
  let c : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have h1 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => e y 0) (e.symm (e y)) := by
    rw [e.left_inv hy]
    exact ((c.contMDiff.comp_contMDiffOn (contMDiffOn_of_mem_maximalAtlas he)).contMDiffAt
      (e.open_source.mem_nhds hy)).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt (𝓡 3) (𝓡 3) e.symm (e y) :=
    ((contMDiffOn_symm_of_mem_maximalAtlas he).contMDiffAt
      (e.open_target.mem_nhds (e.map_source hy))).mdifferentiableAt (by simp)
  have h3 : (fun y => e y 0) ∘ e.symm =ᶠ[𝓝 (e y)] c := by
    filter_upwards [e.open_target.mem_nhds (e.map_source hy)] with z hz
    exact congrFun (congrArg _ (e.right_inv hz)) 0
  intro h
  have h4 := mfderiv_comp (e y) h1 h2
  rw [h3.mfderiv_eq, e.left_inv hy, h, mfderiv_eq_fderiv, ContinuousLinearMap.fderiv] at h4
  have h5 : c (EuclideanSpace.single 0 1) = 0 := DFunLike.congr_fun h4 _
  simp [c] at h5

/-- **Defining functions of Seifert surfaces**: a Seifert surface of a knot in an oriented
3-manifold lies in the zeros of a smooth function with nonzero differential at its points. -/
theorem exists_surfaceFunction [IsManifold (𝓡 3) ∞ M] [T2Space M]
    (o : Manifold.Orientation (𝓡 3) M) {K : Knot.Link (𝓡 3) M 1} (hF : Knot.IsSeifertSurface K F) :
    ∃ u : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u ∧
      ∀ y ∈ F, u y = 0 ∧ mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u y ≠ 0 := by
  obtain ⟨⟨g, hg⟩, hF, hK⟩ := hF
  obtain ⟨_, _, hval, hinj⟩ := exists_smoothStructure hF hK
  have : IsManifold (𝓡∂ 2) 1 F := .of_le (n := ∞) (by simp)
  obtain ⟨oF⟩ := hg.isOrientable
  refine (exists_definingFunction (isCompact_iff_compactSpace.2 hg.compactSpace) oF o
    (hval.of_le (by simp)) hinj (by simp) fun x => ?_).imp fun u h =>
      ⟨h.1, fun y hy => h.2 ⟨y, hy⟩⟩
  have hc : ∃ e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M, (x : M) ∈ e.source ∧
      ∀ y ∈ e.source, y ∈ F → e y 0 = 0 := by
    by_cases hx : (x : M) ∈ K.carrier
    · obtain ⟨e, he, hxe, h, -⟩ := hK _ hx
      exact ⟨e, he, hxe, fun y hy hyF => ((mem_iff_of_image_eq h hy).1 hyF).1⟩
    · obtain ⟨e, he, hxe, h⟩ := hF _ ⟨x.2, hx⟩
      exact ⟨e, he, hxe, fun y hy hyF => (mem_iff_of_image_eq h hy).1 hyF⟩
  obtain ⟨e, he, hxe, h⟩ := hc
  exact ⟨fun y => e y 0, e.source, e.open_source.mem_nhds hxe,
    (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contMDiff.comp_contMDiffOn
      (contMDiffOn_of_mem_maximalAtlas he),
    fun y hy => ⟨h y hy y.2, mfderiv_coord_ne_zero he hy⟩⟩

end Supplements.SeifertMap
