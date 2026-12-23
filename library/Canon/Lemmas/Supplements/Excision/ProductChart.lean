/-
Charts of a four-manifold from charts of a three-manifold and the time.
-/
import Canon.Lemmas.InstantonFloer.Webs.CylinderModel
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.SphereBall

/-!
# Charts along the line times a three-manifold

A local diffeomorphism from Euclidean space has local inverses that are charts.  So a local
diffeomorphism of the line times a three-manifold into a four-manifold turns each chart of the
three-manifold into a chart of the four-manifold whose first coordinate is the time.

## Main results

* `Supplements.Excision.exists_mem_maximalAtlas_of_isLocalDiffeomorphAt`: local inverses.
* `Supplements.Excision.exists_productChart`: the chart with the time as first coordinate.
-/

open scoped Manifold ContDiff Topology
open Set InstantonWeb InstantonWeb.CylinderModel

namespace Supplements.Excision

/-- A local diffeomorphism from Euclidean space has local inverses that are charts; the origin of
the coordinates may be moved to any point `c`. -/
theorem exists_mem_maximalAtlas_of_isLocalDiffeomorphAt {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Coord n) M] [IsManifold (𝓡 n) ∞ M] {g : Coord n → M} {x : Coord n}
    (h : IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ g x) {O : Set (Coord n)} (hO : O ∈ 𝓝 x) (c : Coord n) :
    ∃ φ ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M, g x ∈ φ.source ∧
      ∀ y ∈ φ.source, φ y + c ∈ O ∧ g (φ y + c) = y := by
  obtain ⟨Φ, hx, hΦ⟩ := h
  let ψ := Φ.toOpenPartialHomeomorph.restrOpen (interior O) isOpen_interior
  let φ := ψ.symm.transHomeomorph (Homeomorph.subRight c)
  have hxψ : x ∈ ψ.source := ⟨hx, mem_interior_iff_mem_nhds.2 hO⟩
  have hg : ∀ v ∈ ψ.source, g v = ψ v := fun v hv => hΦ hv.1
  refine ⟨φ, φ.mem_maximalAtlas_of_contMDiffOn ?_ ?_, hg x hxψ ▸ ψ.map_source hxψ, fun y hy => ?_⟩
  · exact (contDiff_id.sub contDiff_const).contMDiff.comp_contMDiffOn
      (Φ.contMDiffOn_invFun.mono fun y hy => hy.1)
  · exact Φ.contMDiffOn_toFun.comp (contDiff_id.add contDiff_const).contMDiff.contMDiffOn
      fun v hv => hv.1
  · have hv : φ y + c = ψ.symm y := sub_add_cancel _ _
    have hm := ψ.map_target hy
    rw [hv]
    exact ⟨interior_subset hm.2, (hg _ hm).trans (ψ.right_inv hy)⟩

variable {Y W : Type*} [TopologicalSpace Y] [ChartedSpace (Coord 3) Y] [TopologicalSpace W]
  [ChartedSpace (Coord 4) W] [IsManifold (𝓡 4) ∞ W] {e : ℝ × Y → W} {t : ℝ} {y : Y}

/-- A local diffeomorphism `e` of the line times a three-manifold turns a chart `φ` of the
three-manifold into a chart of the four-manifold that reads off the time and the coordinates. -/
theorem exists_productChart (he : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) ∞ e (t, y))
    {φ : OpenPartialHomeomorph Y (Coord 3)} (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ Y)
    (hy : y ∈ φ.source) {O : Set (ℝ × Y)} (hO : O ∈ 𝓝 (t, y)) :
    ∃ ψ ∈ IsManifold.maximalAtlas (𝓡 4) ∞ W, e (t, y) ∈ ψ.source ∧
      ∀ m ∈ ψ.source, ∃ q ∈ O, q.2 ∈ φ.source ∧ e q = m ∧ ψ m = joinTime q.1 (φ q.2) := by
  have hs : IsLocalDiffeomorph (𝓡 4) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ splitTime :=
    (⟨splitTime.toEquiv, (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contMDiff.prodMk
      spaceProj.contMDiff, contDiff_joinTime.comp_contMDiff
        (contMDiff_fst.prodMk_space contMDiff_snd)⟩ :
      Coord 4 ≃ₘ^∞⟮𝓡 4, 𝓘(ℝ, ℝ).prod (𝓡 3)⟯ ℝ × Coord 3).isLocalDiffeomorph
  have hr : splitTime (joinTime t (φ y)) = (t, φ y) := splitTime.right_inv (t, φ y)
  have hp : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      (Prod.map id φ.symm) (t, φ y) :=
    IsLocalDiffeomorphAt.prodMap ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph t)
      (Manifold.isLocalDiffeomorphAt_chart_symm hφ (φ.map_source hy))
  have hpy : Prod.map id φ.symm (t, φ y) = (t, y) := Prod.ext rfl (φ.left_inv hy)
  have hg : IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞
      (e ∘ Prod.map id φ.symm ∘ splitTime) (joinTime t (φ y)) := by
    refine IsLocalDiffeomorphAt.comp (J := 𝓘(ℝ, ℝ).prod (𝓡 3)) _ _
      (IsLocalDiffeomorphAt.comp (J := 𝓘(ℝ, ℝ).prod (𝓡 3)) _ _ (hs _) ?_) ?_
    · rwa [hr]
    · rwa [Function.comp_apply, hr, hpy]
  have hO' : (Prod.map id φ.symm ∘ splitTime) ⁻¹' O ∩ splitTime ⁻¹' (univ ×ˢ φ.target) ∈
      𝓝 (joinTime t (φ y)) := by
    refine Filter.inter_mem (ContinuousAt.preimage_mem_nhds ?_ ?_)
      (splitTime.continuous.continuousAt.preimage_mem_nhds ?_)
    · refine ContinuousAt.comp ?_ splitTime.continuous.continuousAt
      rw [hr]
      exact hp.contMDiffAt.continuousAt
    · rwa [Function.comp_apply, hr, hpy]
    · rw [hr]
      exact prod_mem_nhds Filter.univ_mem (φ.open_target.mem_nhds (φ.map_source hy))
  obtain ⟨ψ, hψ, hmem, h⟩ := exists_mem_maximalAtlas_of_isLocalDiffeomorphAt hg hO' 0
  simp only [add_zero] at h
  rw [Function.comp_apply, Function.comp_apply, hr, hpy] at hmem
  refine ⟨ψ, hψ, hmem, fun m hm => ?_⟩
  obtain ⟨⟨h1, -, h2⟩, h3⟩ := h m hm
  refine ⟨_, h1, φ.map_target h2, h3, (splitTime.left_inv (ψ m)).symm.trans ?_⟩
  exact congrArg (joinTime (ψ m 0)) (φ.right_inv h2).symm

end Supplements.Excision
