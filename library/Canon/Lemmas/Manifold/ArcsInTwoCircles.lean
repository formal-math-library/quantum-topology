/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Manifold.ArcInCircle

/-!
# One arc in each of two circles

The intervals over two points are sent into the unit circles of the plane about `(0, 0)` and
`(3, 0)`, each onto its circle minus the open disc of radius `32/65` about the rightmost point,
by translates of `ArcInCircle.arc`.

## Main results

* `ArcsInTwoCircles.isSmoothEmbedding_arcPair`: this map is a smooth embedding.
-/

open Set Manifold Fact.Manifold ArcInCircle
open scoped Manifold ContDiff Topology

noncomputable section

namespace ArcsInTwoCircles

/-- Two points. -/
abbrev Two : Type := EuclideanSpace ℝ (Fin 0) ⊕ EuclideanSpace ℝ (Fin 0)

/-- The first coordinate vector times `3`: the centre of the second circle. -/
def second : Plane := EuclideanSpace.single 0 3

/-- The translation that takes each circle to the unit circle. -/
def offset (y : Two) : Plane := Sum.elim (fun _ => 0) (fun _ => second) y

/-- One arc in each of the unit circles about `0` and about `(3, 0)`. -/
def arcPair (x : Two × Icc (0 : ℝ) 1) : Plane := arc (0, x.2) + offset x.1

/-- Points of unit circles about two of the centres agree only if the centres agree. -/
theorem offset_eq_of_norm {y y' : Two} {v w : Plane} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (h : v + offset y = w + offset y') : offset y = offset y' := by
  have h2 : ‖offset y - offset y'‖ ≤ 2 := by
    rw [show offset y - offset y' = w - v by
      rw [sub_eq_sub_iff_add_eq_add, add_comm, h, add_comm]]
    exact (norm_sub_le _ _).trans (by rw [hv, hw]; norm_num)
  rcases y with y | y <;> rcases y' with y' | y' <;> simp [offset] at h2 ⊢ <;>
    exfalso <;> norm_num [second] at h2

/-- The pair of arcs is continuous. -/
theorem continuous_arcPair : Continuous arcPair := by
  have hs : Continuous offset := continuous_const.sumElim continuous_const
  exact (continuous_arc.comp (by fun_prop)).add (hs.comp continuous_fst)

/-- The pair of arcs is injective. -/
theorem injective_arcPair : Function.Injective arcPair := by
  intro x y h
  have := IntervalOverPoint.subsingleton_euclidean_zero
  have ho := offset_eq_of_norm (norm_gamma _) (norm_gamma _) h
  simp only [arcPair, ho, add_left_inj] at h
  have h2 : x.2 = y.2 := congrArg (fun p : Segment => p.2) (injective_arc h)
  refine Prod.ext ?_ h2
  have hne : second ≠ 0 := fun e => by simpa [second] using congrArg (fun v : Plane => v 0) e
  rcases x with ⟨a | a, s⟩ <;> rcases y with ⟨b | b, t⟩ <;>
    first
      | exact congrArg Sum.inl (Subsingleton.elim a b)
      | exact congrArg Sum.inr (Subsingleton.elim a b)
      | exact absurd ho hne
      | exact absurd ho.symm hne

/-- Straightening of the circle that is carried to the unit circle by the translation by `o`. -/
def straightenAt (o : Plane) (a : ℝ) : OpenPartialHomeomorph Plane Plane :=
  (Homeomorph.subRight o).toOpenPartialHomeomorph.trans (straighten a)

/-- The translated straightening is a chart of the smooth structure of the plane. -/
theorem straightenAt_mem_maximalAtlas (o : Plane) (a : ℝ) :
    straightenAt o a ∈ IsManifold.maximalAtlas 𝓘(ℝ, Plane) ∞ Plane := by
  refine OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ ?_
  · refine ((contMDiffOn_of_mem_maximalAtlas (straighten_mem_maximalAtlas a)).comp
      (contMDiff_iff_contDiff.2 (contDiff_id.sub contDiff_const)).contMDiffOn fun x hx => ?_)
    exact hx.2
  · refine ((contMDiff_iff_contDiff.2 (contDiff_id.add (contDiff_const (c := o)))).comp_contMDiffOn
      ((contMDiffOn_symm_of_mem_maximalAtlas (straighten_mem_maximalAtlas a)).mono fun x hx =>
        hx.1)).congr fun x _ => ?_
    rfl

/-- In each chart an arc is a straight segment after straightening its circle, so the pair of
arcs is a smooth embedding. -/
theorem isSmoothEmbedding_arcPair :
    IsSmoothEmbedding ((𝓡 0).prod (𝓡∂ 1)) 𝓘(ℝ, Plane) ∞ arcPair := by
  have := IntervalOverPoint.subsingleton_euclidean_zero
  have : CompactSpace Two := Finite.compactSpace
  refine ⟨IsImmersionOfComplement.isImmersion (F := ℝ) fun x => ?_,
    (continuous_arcPair.isClosedEmbedding injective_arcPair).isEmbedding⟩
  have hmem : ∀ a, arcPair x ∈ (straightenAt (offset x.1) a).source := fun a =>
    ⟨mem_univ _, by simpa [arcPair, arc] using gamma_mem_source a _⟩
  by_cases hx : (x.2 : ℝ) < 1
  · refine IsImmersionAtOfComplement.mk_of_continuousAt continuous_arcPair.continuousAt
      (planeEquiv (63 / 8) (by norm_num)) (chartAt _ x) (straightenAt (offset x.1) (-(63 / 16)))
      (mem_chart_source _ _) (hmem _) (IsManifold.chart_mem_maximalAtlas _)
      (straightenAt_mem_maximalAtlas _ _) fun u hu => ?_
    have h := ((chartAt (ModelProd (EuclideanSpace ℝ (Fin 0)) (EuclideanHalfSpace 1)) x).extend
      ((𝓡 0).prod (𝓡∂ 1))).right_inv hu
    simp only [Function.comp_apply]
    have hp := ((chartAt (ModelProd (EuclideanSpace ℝ (Fin 0)) (EuclideanHalfSpace 1)) x).extend
      ((𝓡 0).prod (𝓡∂ 1))).map_target hu
    generalize ((chartAt (ModelProd (EuclideanSpace ℝ (Fin 0)) (EuclideanHalfSpace 1)) x).extend
      ((𝓡 0).prod (𝓡∂ 1))).symm u = p at h hp
    have h' := congrArg (fun v : EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin 1) =>
      WithLp.ofLp v.2 0) h
    simp [prodChartedSpace_chartAt, Icc_chartedSpaceChartAt_of_le_top hx,
      IccLeftChart_apply, modelWithCornersEuclideanHalfSpace] at h'
    have hs : offset p.1 = offset x.1 := by
      rcases x with ⟨a | a, t⟩ <;> rcases p with ⟨b | b, r⟩ <;>
        simp [offset, prodChartedSpace_chartAt, ChartedSpace.sum_chartAt_inl,
          ChartedSpace.sum_chartAt_inr] at hp ⊢
    simp only [arcPair, arc, straightenAt, OpenPartialHomeomorph.extend_coe,
      modelWithCornersSelf_coe, OpenPartialHomeomorph.coe_trans,
      Homeomorph.toOpenPartialHomeomorph_apply, Homeomorph.coe_subRight,
      Function.comp_apply, id_eq, hs, add_sub_cancel_right, straighten_gamma]
    ext i
    fin_cases i <;> simp [planeEquiv, ← h']
    ring
  · refine IsImmersionAtOfComplement.mk_of_continuousAt continuous_arcPair.continuousAt
      (planeEquiv (-(63 / 8)) (by norm_num)) (chartAt _ x) (straightenAt (offset x.1) (63 / 16))
      (mem_chart_source _ _) (hmem _) (IsManifold.chart_mem_maximalAtlas _)
      (straightenAt_mem_maximalAtlas _ _) fun u hu => ?_
    have h := ((chartAt (ModelProd (EuclideanSpace ℝ (Fin 0)) (EuclideanHalfSpace 1)) x).extend
      ((𝓡 0).prod (𝓡∂ 1))).right_inv hu
    simp only [Function.comp_apply]
    have hp := ((chartAt (ModelProd (EuclideanSpace ℝ (Fin 0)) (EuclideanHalfSpace 1)) x).extend
      ((𝓡 0).prod (𝓡∂ 1))).map_target hu
    generalize ((chartAt (ModelProd (EuclideanSpace ℝ (Fin 0)) (EuclideanHalfSpace 1)) x).extend
      ((𝓡 0).prod (𝓡∂ 1))).symm u = p at h hp
    have h' := congrArg (fun v : EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin 1) =>
      WithLp.ofLp v.2 0) h
    simp [prodChartedSpace_chartAt, Icc_chartedSpaceChartAt_of_top_le (not_lt.1 hx),
      IccRightChart_apply, modelWithCornersEuclideanHalfSpace] at h'
    have hs : offset p.1 = offset x.1 := by
      rcases x with ⟨a | a, t⟩ <;> rcases p with ⟨b | b, r⟩ <;>
        simp [offset, prodChartedSpace_chartAt, ChartedSpace.sum_chartAt_inl,
          ChartedSpace.sum_chartAt_inr] at hp ⊢
    simp only [arcPair, arc, straightenAt, OpenPartialHomeomorph.extend_coe,
      modelWithCornersSelf_coe, OpenPartialHomeomorph.coe_trans,
      Homeomorph.toOpenPartialHomeomorph_apply, Homeomorph.coe_subRight,
      Function.comp_apply, id_eq, hs, add_sub_cancel_right, straighten_gamma]
    ext i
    fin_cases i <;> simp [planeEquiv, ← h']
    ring

end ArcsInTwoCircles
