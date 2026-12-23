/-
The skew-adjacency matrix of a triangulation belongs to the oriented surface and its arcs.
-/
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.RefinedNotions.Surface.SameArcs
import Canon.Lemmas.Surface.IdealRealization.MirroredSmooth
import Canon.Skein.Muller.Cluster
import Canon.Surface.IdealTriangulation.SkewAdjacency

/-!
# The skew-adjacency matrix of an oriented marked surface

Muller's marked surface is oriented, and his skew-adjacency matrix is read off the arcs of a
triangulation with that orientation.  An ideal triangulation lists the sides of its triangles; when
it is a triangulation of the oriented marked surface, this list holds nothing more: two
triangulations of the oriented marked surface with the same arcs have the same matrix.  With the
opposite orientation of the surface the same arcs have the opposite matrix.

## Main results

* `RefinedNotions.skewAdjacency_eq_of_isSmooth`, `RefinedNotions.skewAdjacency_eq_neg_of_isSmooth_neg`:
  both statements for any oriented surface, with punctures or without.
* `RefinedNotions.skewAdjacency_eq_of_isTriangulation`,
  `RefinedNotions.skewAdjacency_eq_neg_of_isTriangulation_neg`: the same for the triangulations of
  Muller's marked surface.
-/

open Set
open scoped Manifold ContDiff

namespace RefinedNotions

variable {F F' E : Type*} [Fintype F] [Fintype F'] [DecidableEq E]

/-- The corners of a self-folded triangle cancel in the skew-adjacency matrix. -/
theorem sum_corners_eq_zero {s : Fin 3 → E} (hs : ¬ Function.Injective s) (i j : E) :
    ∑ k : Fin 3, ((if s k = i ∧ s (k + 1) = j then (1 : ℤ) else 0) -
      (if s k = j ∧ s (k + 1) = i then 1 else 0)) = 0 := by
  obtain ⟨k, hk⟩ : ∃ k, s k = s (k + 1) := by
    by_contra! h
    refine hs fun a b hab => ?_
    rcases (by decide : ∀ a b : Fin 3, b = a ∨ b = a + 1 ∨ a = b + 1) a b with rfl | rfl | rfl
    · rfl
    · exact absurd hab (h a)
    · exact absurd hab.symm (h b)
  rw [← Equiv.sum_comp (Equiv.addLeft k)]
  have h3 : k + 2 + 1 = k := by
    rw [add_assoc]
    exact add_zero k
  simp only [Fin.sum_univ_three, Equiv.coe_addLeft, add_zero, h3, ← hk,
    show k + 1 + 1 = k + 2 from add_assoc k 1 1, and_comm]
  ring

section

variable {X : Type*} [TopologicalSpace X] {T : Surface.IdealTriangulation X F E}

/-- The mirror image of a triangulation has the opposite skew-adjacency matrix. -/
theorem skewAdjacency_mirrored : T.mirrored.skewAdjacency = -T.skewAdjacency := by
  have e : ∀ k : Fin 3, -(k + 1) + 1 = -k := by decide
  ext i j
  simp only [Matrix.neg_apply, Surface.skewAdjacency, Surface.IdealTriangulation.skewAdjacency,
    Matrix.of_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun f _ =>
    Fintype.sum_equiv ((Equiv.addRight 1).trans (Equiv.neg _)) _ _ fun k =>
      (congrArg₂ (· - ·) (if_congr ?_ rfl rfl) (if_congr ?_ rfl rfl)).trans (neg_sub _ _).symm <;>
  · simp only [Equiv.trans_apply, Equiv.coe_addRight, Equiv.neg_apply,
      Surface.IdealTriangulation.mirrored_side, e]
    exact and_comm

end

section

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ V H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I ∞ X] {o : Manifold.Orientation I X} {T : Surface.IdealTriangulation X F E}
  {T' : Surface.IdealTriangulation X F' E}

/-- Two smooth, positively oriented triangulations of an oriented surface with the same arcs have
the same skew-adjacency matrix. -/
theorem skewAdjacency_eq_of_isSmooth (hT : T.IsSmooth I o) (hT' : T'.IsSmooth I o)
    (he : ∀ e, T.edgeSet e = T'.edgeSet e) : T.skewAdjacency = T'.skewAdjacency := by
  obtain ⟨τ, h⟩ := exists_side_eq_of_edgeSet_eq hT hT' he
  ext i j
  refine Fintype.sum_equiv τ _ _ fun f => ?_
  obtain ⟨r, hr⟩ | ⟨h, h'⟩ := h f
  · refine Fintype.sum_equiv (Equiv.addRight r) _ _ fun k =>
      congrArg₂ (· - ·) (if_congr ?_ rfl rfl) (if_congr ?_ rfl rfl) <;>
    simp only [Equiv.coe_addRight, add_right_comm k r 1, hr]
  · rw [sum_corners_eq_zero h, sum_corners_eq_zero h']

/-- With the opposite orientation of the surface the same arcs have the opposite skew-adjacency
matrix. -/
theorem skewAdjacency_eq_neg_of_isSmooth_neg (hT : T.IsSmooth I o) (hT' : T'.IsSmooth I (-o))
    (he : ∀ e, T.edgeSet e = T'.edgeSet e) : T'.skewAdjacency = -T.skewAdjacency := by
  rw [← skewAdjacency_mirrored]
  exact (skewAdjacency_eq_of_isSmooth hT.mirrored hT' fun e =>
    (T.mirrored_edgeSet e).trans (he e)).symm

end

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {U : TopologicalSpace.Opens S}
  {T : Surface.IdealTriangulation U F E} {T' : Surface.IdealTriangulation U F' E}

/-- **The skew-adjacency matrix belongs to the oriented marked surface and its arcs**: two
triangulations of Muller's oriented marked surface with the same arcs have the same matrix,
whatever the order in which they list the sides of their triangles. -/
theorem skewAdjacency_eq_of_isTriangulation (hT : Skein.MullerSkein.IsTriangulation o T)
    (hT' : Skein.MullerSkein.IsTriangulation o T') (he : ∀ e, T.edgeSet e = T'.edgeSet e) :
    T.skewAdjacency = T'.skewAdjacency := by
  obtain ⟨-, -, -, ⟨o₁, ho₁, hs⟩, -⟩ := hT
  obtain ⟨-, -, -, ⟨o₂, ho₂, hs'⟩, -⟩ := hT'
  rw [Manifold.Orientation.eq_restrictOpens_of_preserves ho₁] at hs
  rw [Manifold.Orientation.eq_restrictOpens_of_preserves ho₂] at hs'
  exact skewAdjacency_eq_of_isSmooth hs hs' he

/-- **The opposite orientation**: the arcs of a triangulation of Muller's oriented marked surface,
taken as a triangulation of the marked surface with the opposite orientation, have the opposite
skew-adjacency matrix. -/
theorem skewAdjacency_eq_neg_of_isTriangulation_neg (hT : Skein.MullerSkein.IsTriangulation o T)
    (hT' : Skein.MullerSkein.IsTriangulation (-o) T') (he : ∀ e, T.edgeSet e = T'.edgeSet e) :
    T'.skewAdjacency = -T.skewAdjacency := by
  obtain ⟨-, -, -, ⟨o₁, ho₁, hs⟩, -⟩ := hT
  obtain ⟨-, -, -, ⟨o₂, ho₂, hs'⟩, -⟩ := hT'
  rw [Manifold.Orientation.eq_restrictOpens_of_preserves ho₁] at hs
  rw [Manifold.Orientation.eq_restrictOpens_of_preserves ho₂] at hs'
  exact skewAdjacency_eq_neg_of_isSmooth_neg hs hs' he

end RefinedNotions
