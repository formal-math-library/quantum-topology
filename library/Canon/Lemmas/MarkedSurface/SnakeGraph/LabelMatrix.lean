/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.EdgeClass.SideCurve
import Canon.Lemmas.Skein.EdgeClass.VertexBoundary
import Canon.Lemmas.Surface.DartPattern.OrientationMatrix
import Canon.MarkedSurface.TaggedArc.Realisation
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# The signed adjacency matrix with the rows of the boundary segments

The signed adjacency matrix of a realisation without self-folded triangles is part of the matrix
with one row for every label, boundary segments included. If all marked points lie on the
boundary, the orientation matrix inverts this matrix up to the factor four, so it has full rank.

## Main definitions

* `MarkedSurface.Realisation.labelMatrix`: the matrix with all rows.

## Main results

* `MarkedSurface.Realisation.labelMatrix_inl`: the rows of the arcs.
* `MarkedSurface.Realisation.not_isFolded_of_boundary`: no triangle is self-folded without
  punctures.
* `MarkedSurface.Realisation.injective_labelMatrix_mulVec`,
  `MarkedSurface.Realisation.rank_labelMatrix`: it has full rank without punctures.
-/

open Surface Matrix
open scoped Manifold

noncomputable section

namespace MarkedSurface.Realisation

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) 1 S] {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S} {ι : Type*}
  {T : ι → Arc (𝓡∂ 2) M} [DecidableEq ι] (R : Realisation o T)

/-- The matrix with a row for every label and a column for every arc: minus the signed count of
corners. -/
def labelMatrix : Matrix (ι ⊕ Fin R.segmentCount) ι ℤ :=
  Matrix.of fun l j => -R.triangulation.skewAdjacency l (Sum.inl j)

/-- Without self-folded triangles the rows of the arcs are the signed adjacency matrix. -/
theorem labelMatrix_inl (hfold : ∀ i, ¬ R.IsFolded i) (i j : ι) :
    R.labelMatrix (Sum.inl i) j = R.matrix i j := by
  have henc : ∀ i : ι, enclosingEdges R.triangulation.side (Sum.inl i) = {Sum.inl i} :=
    fun i => if_neg (hfold i)
  simp [labelMatrix, matrix, IdealTriangulation.signedAdjacency, henc]

variable [T2Space S] [CompactSpace S]

omit [DecidableEq ι] in
/-- Without punctures every ideal vertex is on the boundary. -/
theorem isBoundaryVertex (hbd : ∀ p ∈ M, p ∈ (𝓡∂ 2).boundary S) (v : R.triangulation.Vertex) :
    R.triangulation.IsBoundaryVertex v := by
  let U : TopologicalSpace.Opens S := ⟨(↑M : Set S)ᶜ, M.finite_toSet.isClosed.isOpen_compl⟩
  let T' : Surface.IdealTriangulation U (Fin R.faceCount) (ι ⊕ Fin R.segmentCount) :=
    R.triangulation
  have hfin : ((U : Set S)ᶜ).Finite := M.finite_toSet.subset fun x hx => not_not.1 hx
  obtain ⟨P, hPU, hPeq, hPlim⟩ := T'.exists_vertexPoint hfin
  obtain ⟨f, k, rfl⟩ := R.triangulation.exists_vertex_eq v
  exact T'.isBoundaryVertex_of_vertexPoint_mem_boundary hfin hPU hPeq hPlim
    (hbd _ (not_not.1 (hPU (f, k))))

/-- Without punctures no triangle is self-folded. -/
theorem not_isFolded_of_boundary (hbd : ∀ p ∈ M, p ∈ (𝓡∂ 2).boundary S) (i : ι) :
    ¬ R.IsFolded i := by
  rintro ⟨⟨f, k⟩, h⟩
  rw [mem_foldedCorners] at h
  exact R.triangulation.not_isBoundaryVertex_of_side_eq (h.1.trans h.2.symm)
    (R.isBoundaryVertex hbd _)

variable [Fintype ι]

/-- **Without punctures the matrix with all rows is injective**, over any domain of
characteristic zero. -/
theorem injective_labelMatrix_mulVec (hbd : ∀ p ∈ M, p ∈ (𝓡∂ 2).boundary S) {K : Type*}
    [CommRing K] [IsDomain K] [CharZero K] :
    Function.Injective (R.labelMatrix.map ((↑) : ℤ → K)).mulVec := by
  rw [← Matrix.coe_mulVecLin, ← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro a ha
  rw [Matrix.mulVecLin_apply] at ha
  funext i
  have hQ : ∀ l, ∑ j, (R.triangulation.skewAdjacency l (Sum.inl j) : K) * a j = 0 := fun l => by
    have h := congrFun ha l
    simpa [mulVec, dotProduct, labelMatrix] using h
  have h4 : ∀ j, (R.triangulation.orientationMatrix * R.triangulation.skewAdjacency)
      (Sum.inl i) (Sum.inl j) = if i = j then 4 else 0 := fun j => by
    rw [R.triangulation.orientationMatrix_mul_skewAdjacency_apply (R.isBoundaryVertex hbd) _ _
      fun hb => by simpa using (R.isBoundaryEdge_iff _).1 hb]
    simp
  have h0 : ∑ j, (((R.triangulation.orientationMatrix * R.triangulation.skewAdjacency)
      (Sum.inl i) (Sum.inl j) : ℤ) : K) * a j = 0 := by
    simp only [Matrix.mul_apply, Int.cast_sum, Int.cast_mul, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hQ, mul_zero, Finset.sum_const_zero]
  simpa [h4] using h0

/-- **Without punctures the matrix with all rows has full rank.** -/
theorem rank_labelMatrix (hbd : ∀ p ∈ M, p ∈ (𝓡∂ 2).boundary S) :
    (R.labelMatrix.map fun z : ℤ => (z : ℚ)).rank = Fintype.card ι := by
  rw [Matrix.rank, LinearMap.finrank_range_of_inj (f := (Matrix.mulVecLin _)) (by
    rw [Matrix.coe_mulVecLin]; exact R.injective_labelMatrix_mulVec hbd (K := ℚ))]
  simp

end MarkedSurface.Realisation
