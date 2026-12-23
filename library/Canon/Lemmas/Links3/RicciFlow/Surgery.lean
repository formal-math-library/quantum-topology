/-
The curvature of the surviving part of a surgery.
-/
import Canon.Lemmas.Links3.RicciFlow.ScalarCurvature
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Riemannian.Coordinate.Transform
import Canon.Lemmas.Riemannian.Geometrisation.MetricComap
import Canon.Lemmas.Riemannian.Geometrisation.ScalarCurvature
import Canon.Published3.RicciFlow.WithSurgery

/-!
# The surviving part of a surgery

A surgery on a Ricci flow leaves the curvature of the surviving part as it is.

* `Published3.RicciFlow.Surgery.scalarCurvatureAt_embed`: the scalar curvature.
* `Published3.RicciFlow.Surgery.curvatureNorm_embed`: the norm of the curvature tensor.
* `Published3.RicciFlow.WithSurgery.IsPositionAt.curvatureNorm_eq`: the norm of the curvature tensor
  is the same at the two positions that a point has at the time of a surgery.
-/

open scoped Manifold ContDiff Topology
open Bundle

namespace Published3.RicciFlow

universe u

variable {P Q : Stage.{u}}

open _root_.Riemannian (PullsBackNear pullsBackNear_chartMetric_comap curvatureNorm
  curvatureNormSq_pullback)
open _root_.Riemannian.Coord (Space)
open _root_.Riemannian.Global (chartG chartPt chartPt_mem isMetricOn_chartG)

/-- In charts, the embedding of the surviving part pulls the new metric back to the old one. -/
theorem Surgery.exists_chart_embed (S : Surgery P Q) (y : S.kept) :
    ∃ τ : Space 3 → Space 3, τ (chartPt (y : P.carrier)) = chartPt (S.embed y) ∧
      ContDiffAt ℝ ∞ τ (chartPt (y : P.carrier)) ∧
      PullsBackNear (chartG (P.metric P.finish) (y : P.carrier))
        (chartG (Q.metric Q.start) (S.embed y)) τ (chartPt (y : P.carrier)) := by
  let e := chartAt (EuclideanSpace ℝ (Fin 3)) y
  let e' := chartAt (EuclideanSpace ℝ (Fin 3)) (S.embed y)
  have hy : y ∈ e.source := mem_chart_source _ y
  have hv (x : S.kept) : mfderiv (𝓡 3) (𝓡 3) Subtype.val x =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) :=
    Manifold.mfderiv_opens_subtype_val S.kept x
  let G (x : S.kept) : TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x →L[ℝ] ℝ :=
    (P.metric P.finish).inner x
  obtain ⟨h1, h2⟩ := pullsBackNear_chartMetric_comap G (Q.metric Q.start).inner
    (f := S.embed) (chart_mem_atlas _ y) (chart_mem_atlas _ (S.embed y)) (e.map_source hy)
    (by rw [e.left_inv hy]; exact mem_chart_source _ _) isOpen_univ trivial
    S.contMDiff_embed.contMDiffOn fun x _ v w => by
      rw [S.inner_embed, hv]
      rfl
  obtain ⟨-, h3⟩ := pullsBackNear_chartMetric_comap G (P.metric P.finish).inner
    (f := Subtype.val) (chart_mem_atlas _ y) (chart_mem_atlas _ (y : P.carrier)) (e.map_source hy)
    (by rw [e.left_inv hy]; exact mem_chart_source _ _) isOpen_univ trivial
    contMDiff_subtype_val.contMDiffOn fun x _ v w => by
      rw [hv]
      rfl
  have h4 := h3.congr (τ' := id) (Filter.eventually_of_mem
    (e.open_target.mem_nhds (e.map_source hy)) fun z hz => (e.right_inv hz).symm)
  refine ⟨e' ∘ S.embed ∘ e.symm, ?_, h1, h2.congr_left (h4.mono fun z hz => ?_)⟩
  · exact congrArg (e' ∘ S.embed) (e.left_inv hy)
  · ext u v
    have h5 := hz u v
    rw [fderiv_id] at h5
    exact h5.symm

/-- A surgery leaves the scalar curvature of the surviving part as it is. -/
theorem Surgery.scalarCurvatureAt_embed (S : Surgery P Q) (y : S.kept) :
    Riemannian.scalarCurvatureAt (Q.metric Q.start) (S.embed y) =
      Riemannian.scalarCurvatureAt (P.metric P.finish) y := by
  obtain ⟨τ, h1, h2, h3⟩ := S.exists_chart_embed y
  have h := _root_.Riemannian.Coord.scal_pullback (isMetricOn_chartG _ _) (isMetricOn_chartG _ _)
    (chartPt_mem _) (h1 ▸ chartPt_mem _) (h2.of_le (WithTop.coe_le_coe.2 le_top)) h3
  rw [h1] at h
  rw [← scal_eq_scalarCurvatureAt, ← scal_eq_scalarCurvatureAt]
  exact h.symm

/-- A surgery leaves the norm of the curvature tensor of the surviving part as it is. -/
theorem Surgery.curvatureNorm_embed (S : Surgery P Q) (y : S.kept) :
    curvatureNorm (Q.metric Q.start) (S.embed y) = curvatureNorm (P.metric P.finish) y := by
  obtain ⟨τ, h1, h2, h3⟩ := S.exists_chart_embed y
  have h := curvatureNormSq_pullback (isMetricOn_chartG _ _) (isMetricOn_chartG _ _)
    (chartPt_mem _) (h1 ▸ chartPt_mem _) (h2.of_le (WithTop.coe_le_coe.2 le_top)) h3
  rw [h1] at h
  exact congrArg Real.sqrt h

/-- A stage lasts for some time. -/
private theorem Stage.start_lt_finish (P : Stage.{u}) : P.start < P.finish :=
  let ⟨_, ha, _, hb, hab⟩ := P.isRicciFlowOn.nontrivial.exists_lt
  ha.1.trans_lt (hab.trans_le hb.2)

namespace WithSurgery

variable {F : WithSurgery P} {t : ℝ} {x : P.carrier} {y : Q.carrier}

/-- A point has positions only until the end of the last stage. -/
theorem IsPositionAt.le_finish (h : F.IsPositionAt t x y) : t ≤ P.finish := by
  induction h with
  | last ht => exact ht.2
  | @earlier P Q R F S x y h ih =>
    exact ih.trans (S.finish_eq_start.trans_lt Q.start_lt_finish).le

/-- All positions of a point at a time of the last stage have the same curvature. -/
theorem IsPositionAt.curvatureNorm_eq (h : F.IsPositionAt t x y) (ht : P.start ≤ t) :
    curvatureNorm (Q.metric t) y = curvatureNorm (P.metric t) x := by
  induction h with
  | last => rfl
  | @earlier P Q R F S x y h ih =>
    obtain rfl : t = P.finish := h.le_finish.antisymm (S.finish_eq_start.trans_le ht)
    rw [ih P.start_lt_finish.le, ← S.curvatureNorm_embed, S.finish_eq_start]

end WithSurgery

end Published3.RicciFlow
