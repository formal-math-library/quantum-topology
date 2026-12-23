/-
Connectedness of the image of a tangle; one round circle and two round circles in a box.
-/
import Canon.Lemmas.TangleSkeleton.CircleLink
import Mathlib.Topology.Connected.TotallyDisconnected

/-!
# Connectedness of the image of a tangle

A tangle is a closed embedding of its skeleton, the disjoint union of its circles and its arcs,
into space.  Hence the image of a tangle is connected exactly when the skeleton is, and tangles
with the same oriented image are both connected or both disconnected, whatever their skeletons.

## Main statements

* `Tangle.isClosedEmbedding_toFun`: a tangle is a closed embedding of its skeleton.
* `Tangle.isConnected_image_iff`: the image is connected iff the skeleton is.
* `Tangle.image_eq_of_orientedImage_eq`: the oriented image determines the image.
* `TangleSkeleton.connectedSpace_point_of_circles_eq_one`,
  `TangleSkeleton.not_connectedSpace_point_of_two_le_circles`: a skeleton with one circle and no
  arc is connected, a skeleton with two circles is not.
* `TangleSkeleton.circles_add_arcs_eq_one_of_connectedSpace`: a connected skeleton is one circle
  or one arc.
* `Tangle.IsStack.isConnected_image`: a stack of connected tangles with a common end point is
  connected.
* `Tangle.unlinkFirst`: the first circle of `Tangle.unlinkPair`, a tangle in the same box.
* `Tangle.orientedImage_unlinkFirst_subset`: its oriented image lies in that of the pair.
-/

open Set Function
open scoped ContDiff Manifold

namespace TangleSkeleton

/-- A skeleton with one circle and no arc is connected. -/
theorem connectedSpace_point_of_circles_eq_one {X : TangleSkeleton} (hc : X.circles = 1)
    (ha : X.arcs = 0) : ConnectedSpace X.Point := by
  have hs : Surjective fun z : Circle => (Sum.inl (⟨0, by omega⟩, z) : X.Point) := by
    rintro (⟨i, z⟩ | ⟨j, -⟩)
    · exact ⟨z, congrArg Sum.inl
        (Prod.ext (Fin.ext (by have := i.isLt; simp only; omega)) rfl)⟩
    · exact absurd j.isLt (by omega)
  exact hs.connectedSpace (continuous_inl.comp (continuous_const.prodMk continuous_id))

/-- A skeleton with at least two circles is not connected: the circles are open and closed in
it. -/
theorem not_connectedSpace_point_of_two_le_circles {X : TangleSkeleton} (hc : 2 ≤ X.circles) :
    ¬ ConnectedSpace X.Point := by
  intro h
  have hg : Continuous (Sum.elim (fun p : Fin X.circles × Circle => decide (p.1.val = 0))
      fun _ : Fin X.arcs × unitInterval => false) :=
    continuous_sumElim.2 ⟨(continuous_of_discreteTopology
      (f := fun i : Fin X.circles => decide (i.val = 0))).comp continuous_fst, continuous_const⟩
  have e := PreconnectedSpace.constant h.toPreconnectedSpace hg
    (x := Sum.inl (⟨0, by omega⟩, 1)) (y := Sum.inl (⟨1, by omega⟩, 1))
  simp at e

/-- The arcs of a skeleton have two ends each, and these ends are the top and the bottom
points. -/
theorem two_mul_arcs (X : TangleSkeleton) : 2 * X.arcs = X.top + X.bottom := by
  have h := Fintype.card_congr X.ends
  simpa [mul_comm] using h

/-- A skeleton with one arc and no circle is connected. -/
theorem connectedSpace_point_of_arcs_eq_one {X : TangleSkeleton} (hc : X.circles = 0)
    (ha : X.arcs = 1) : ConnectedSpace X.Point := by
  have hs : Surjective fun z : unitInterval => (Sum.inr (⟨0, by omega⟩, z) : X.Point) := by
    rintro (⟨i, -⟩ | ⟨j, z⟩)
    · exact absurd i.isLt (by omega)
    · exact ⟨z, congrArg Sum.inr
        (Prod.ext (Fin.ext (by have := j.isLt; simp only; omega)) rfl)⟩
  exact hs.connectedSpace (continuous_inr.comp (continuous_const.prodMk continuous_id))

/-- A connected skeleton consists of one circle or of one arc. -/
theorem circles_add_arcs_eq_one_of_connectedSpace {X : TangleSkeleton}
    (h : ConnectedSpace X.Point) : X.circles + X.arcs = 1 := by
  have hg : Continuous (Sum.map Prod.fst Prod.fst : X.Point → Fin X.circles ⊕ Fin X.arcs) :=
    continuous_fst.sumMap continuous_fst
  have hs : Surjective (Sum.map Prod.fst Prod.fst : X.Point → Fin X.circles ⊕ Fin X.arcs) := by
    rintro (i | j)
    · exact ⟨Sum.inl (i, 1), rfl⟩
    · exact ⟨Sum.inr (j, 0), rfl⟩
  have hc : ConnectedSpace (Fin X.circles ⊕ Fin X.arcs) := hs.connectedSpace hg
  have hsub : Subsingleton (Fin X.circles ⊕ Fin X.arcs) :=
    subsingleton_of_univ_subsingleton isPreconnected_univ.subsingleton
  have h1 := Fintype.card_le_one_iff_subsingleton.2 hsub
  have h2 : 0 < Fintype.card (Fin X.circles ⊕ Fin X.arcs) := Fintype.card_pos
  simp only [Fintype.card_sum, Fintype.card_fin] at h1 h2
  omega

end TangleSkeleton

namespace Tangle

variable {X : TangleSkeleton}

/-- The circles of a tangle are continuous maps of the circle. -/
theorem continuous_circ (T : Tangle X) (i : Fin X.circles) : Continuous (T.circ i) :=
  (isLocalHomeomorph_circleExp.isOpenMap.isQuotientMap Circle.exp.continuous
    Circle.exp_surjective).continuous_iff.2 (T.circ_contDiff i).continuous

/-- A tangle is a continuous map of its skeleton. -/
theorem continuous_toFun (T : Tangle X) : Continuous T.toFun :=
  continuous_sumElim.2 ⟨continuous_prod_of_discrete_left.2 fun i => T.continuous_circ i,
    continuous_prod_of_discrete_left.2 fun j =>
      (T.arc_contDiff j).continuous.comp continuous_subtype_val⟩

/-- A tangle is a closed embedding of its skeleton into space. -/
theorem isClosedEmbedding_toFun (T : Tangle X) : Topology.IsClosedEmbedding T.toFun :=
  T.continuous_toFun.isClosedEmbedding T.injective

/-- The image of a tangle is connected exactly when its skeleton is connected. -/
theorem isConnected_image_iff (T : Tangle X) : IsConnected T.image ↔ ConnectedSpace X.Point := by
  constructor
  · intro h
    have e : X.Point ≃ₜ T.image := T.isClosedEmbedding_toFun.isEmbedding.toHomeomorph
    have : ConnectedSpace T.image := isConnected_iff_connectedSpace.1 h
    exact e.symm.surjective.connectedSpace e.symm.continuous
  · intro h
    exact isConnected_range T.continuous_toFun

/-- The image of a tangle is the set of the points of its oriented image. -/
theorem image_eq_fst_image_orientedImage (T : Tangle X) :
    T.image = Prod.fst '' T.orientedImage := by
  ext x
  constructor
  · rintro ⟨p | p, rfl⟩
    · obtain ⟨t, ht⟩ := Circle.exp_surjective p.2
      exact ⟨_, Or.inl (mem_iUnion.2 ⟨p.1, t, rfl⟩), by simp only [unitTangent, toFun, ht,
        Sum.elim_inl]⟩
    · exact ⟨_, Or.inr (mem_iUnion.2 ⟨p.1, mem_image_of_mem _ p.2.2⟩), rfl⟩
  · rintro ⟨q, hq | hq, rfl⟩
    · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hq
      exact ⟨Sum.inl (i, Circle.exp t), rfl⟩
    · obtain ⟨j, s, hs, rfl⟩ := mem_iUnion.1 hq
      exact ⟨Sum.inr (j, ⟨s, hs⟩), rfl⟩

/-- Tangles with the same oriented image have the same image, whatever their skeletons. -/
theorem image_eq_of_orientedImage_eq {X' : TangleSkeleton} {T : Tangle X} {T' : Tangle X'}
    (h : T.orientedImage = T'.orientedImage) : T.image = T'.image := by
  rw [image_eq_fst_image_orientedImage, image_eq_fst_image_orientedImage, h]

/-- Tangles with the same oriented image are both connected or both disconnected, and so are
two tangles on one skeleton. -/
theorem isConnected_image_iff_of_orientedImage_eq {X' : TangleSkeleton} {T : Tangle X}
    {S S' : Tangle X'} (h : S.orientedImage = T.orientedImage) :
    IsConnected T.image ↔ IsConnected S'.image := by
  rw [← image_eq_of_orientedImage_eq h]
  exact S.isConnected_image_iff.trans S'.isConnected_image_iff.symm

/-- The image of a stack of two tangles: the image of the upper tangle, raised by the height of
the lower one, and the image of the lower tangle. -/
theorem IsStack.image_eq {X₁ X₂ : TangleSkeleton} {T₁ : Tangle X₁} {T₂ : Tangle X₂}
    {T : Tangle X} (h : T₁.IsStack T₂ T) :
    T.image = (· + !₂[0, 0, T₂.height]) '' T₁.image ∪ T₂.image := by
  rw [image_eq_fst_image_orientedImage, h.2.2.2, image_union, image_image,
    image_eq_fst_image_orientedImage T₁, image_eq_fst_image_orientedImage T₂, image_image]

/-- A bottom end point of a tangle is a point of its image. -/
theorem bottom_mem_image (T : Tangle X) (k : Fin X.bottom) :
    !₂[T.bottomX k, 0, 0] ∈ T.image := by
  obtain ⟨⟨j, b⟩, hjb⟩ : ∃ p, X.ends p = .inr k := ⟨X.ends.symm (.inr k), by simp⟩
  refine ⟨Sum.inr (j, ⟨if b then 1 else 0, ?_⟩), (T.arc_end j b).trans (by rw [hjb]; rfl)⟩
  cases b
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨zero_le_one, le_rfl⟩

/-- A top end point of a tangle is a point of its image. -/
theorem top_mem_image (T : Tangle X) (k : Fin X.top) :
    !₂[T.topX k, 0, T.height] ∈ T.image := by
  obtain ⟨⟨j, b⟩, hjb⟩ : ∃ p, X.ends p = .inl k := ⟨X.ends.symm (.inl k), by simp⟩
  refine ⟨Sum.inr (j, ⟨if b then 1 else 0, ?_⟩), (T.arc_end j b).trans (by rw [hjb]; rfl)⟩
  cases b
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨zero_le_one, le_rfl⟩

/-- A connected tangle stacked on a connected tangle is connected, when a bottom end point of
the upper tangle lies above a top end point of the lower one. -/
theorem IsStack.isConnected_image {X₁ X₂ : TangleSkeleton} {T₁ : Tangle X₁}
    {T₂ : Tangle X₂} {T : Tangle X} (h : T₁.IsStack T₂ T) (h₁ : IsConnected T₁.image)
    (h₂ : IsConnected T₂.image) (k₁ : Fin X₁.bottom) (k₂ : Fin X₂.top)
    (hk : T₁.bottomX k₁ = T₂.topX k₂) : IsConnected T.image := by
  rw [h.image_eq]
  refine IsConnected.union ⟨!₂[T₂.topX k₂, 0, T₂.height], ⟨_, T₁.bottom_mem_image k₁, ?_⟩,
    T₂.top_mem_image k₂⟩ (h₁.image _ (by fun_prop)) h₂
  rw [hk]
  ext i
  fin_cases i <;> simp

/-- The oriented image of the tangle of a link is the set of the points of the components with
their unit tangents. -/
theorem orientedImage_ofLink {n : ℕ} (w h : ℝ) (hw : 0 < w) (hh : 0 < h)
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (hL : ∀ i t, L i t ∈ tangleBoxInterior w h) :
    (ofLink w h hw hh L hL).orientedImage = ⋃ i, range (unitTangent fun t => L i t) := by
  have e : ∀ i : Fin n, (fun t => (ofLink w h hw hh L hL).circ i (Circle.exp t)) =
      fun t => L i t := fun i => funext (L.apply_arg_exp i)
  ext q
  constructor
  · rintro (hq | hq)
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hq
      exact mem_iUnion.2 ⟨i, by rwa [e i] at hi⟩
    · obtain ⟨j, -⟩ := mem_iUnion.1 hq
      exact j.elim0
  · intro hq
    obtain ⟨i, hi⟩ := mem_iUnion.1 hq
    exact Or.inl (mem_iUnion.2 ⟨i, by rwa [e i]⟩)

/-- The unit circle of the plane `z = 0`, made half as large and moved by `(1, 0, 1)`, lies in
the open box of width `4` and height `2`. -/
theorem homothety_unlink_one_mem (i : Fin 1) (t : ℝ) :
    (Knot.unlink 1).homothety (1 / 2) (by norm_num) !₂[1, 0, 1] i t ∈
      tangleBoxInterior 4 2 := by
  have h1 := Real.neg_one_le_cos t
  have h2 := Real.cos_le_one t
  have h3 := Real.neg_one_le_sin t
  have h4 := Real.sin_le_one t
  fin_cases i
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;>
    simp [Knot.unlink, Knot.unlinkCurve] <;> linarith

/-- One round circle in the box of width `4` and height `2`: the circle with centre `(1, 0, 1)`
and radius `1 / 2` in the plane `z = 1`, the first of the two circles of `Tangle.unlinkPair`. -/
noncomputable def unlinkFirst : Tangle (TangleSkeleton.ofCircles 1) :=
  ofLink 4 2 (by norm_num) (by norm_num) _ homothety_unlink_one_mem

/-- The oriented image of the one round circle lies in the oriented image of the two unlinked
circles: it is the first of them. -/
theorem orientedImage_unlinkFirst_subset :
    unlinkFirst.orientedImage ⊆ unlinkPair.orientedImage := by
  rw [unlinkFirst, unlinkPair, orientedImage_ofLink, orientedImage_ofLink]
  intro q hq
  obtain ⟨i, hi⟩ := mem_iUnion.1 hq
  refine mem_iUnion.2 ⟨0, ?_⟩
  have e : (fun t => (Knot.unlink 1).homothety (1 / 2) (by norm_num) !₂[1, 0, 1] i t) =
      fun t => (Knot.unlink 2).homothety (1 / 2) (by norm_num) !₂[1, 0, 1] 0 t := by
    funext t
    fin_cases i
    rfl
  rwa [e] at hi

/-- The one round circle is connected. -/
theorem isConnected_image_unlinkFirst : IsConnected unlinkFirst.image :=
  unlinkFirst.isConnected_image_iff.2
    (TangleSkeleton.connectedSpace_point_of_circles_eq_one rfl rfl)

/-- The two unlinked circles are not connected. -/
theorem not_isConnected_image_unlinkPair : ¬ IsConnected unlinkPair.image := fun h =>
  TangleSkeleton.not_connectedSpace_point_of_two_le_circles (X := TangleSkeleton.ofCircles 2)
    le_rfl (unlinkPair.isConnected_image_iff.1 h)

end Tangle
