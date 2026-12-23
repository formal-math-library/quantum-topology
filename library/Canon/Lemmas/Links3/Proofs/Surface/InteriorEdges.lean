import Canon.Bridge.Proofs.MullerSkein.Gluing
import Canon.Other.Proofs.Skein.ChekhovFock.Inner
import Canon.Surface.IdealTriangulation.InnerFaceMatrix

/-!
# The interior edges of an ideal triangulation and the face matrix on them

Let `G : Canon.TriangleGluing E F` be the gluing data of an ideal triangulation `T` of a surface.
The interior edges of `G` are those of `T`, and the face matrix that Lê attaches to the interior
edges is the same for both.

## Main results

* `Published3.Links.coe_interiorEdges_eq`: the interior edges.
* `Published3.Links.innerFaceMatrix_eq_submatrix`: the face matrix on them.
-/

namespace Published3.Links

variable {S : Type*} [TopologicalSpace S] {F E : Type*}

/-- **Interior edges.** The finite set of the interior edges of the gluing data of an ideal
triangulation `T` consists of the interior edges of `T`. -/
theorem coe_interiorEdges_eq [Fintype E] (T : Surface.IdealTriangulation S F E)
    (G : Canon.TriangleGluing E F) (hG : G.side = T.side) :
    (G.interiorEdges : Set E) = {e | T.IsInteriorEdge e} :=
  Set.ext fun e => G.mem_interiorEdges_iff (Equiv.refl E) (Equiv.refl F)
    (fun f k => congrFun₂ hG f k) e

/-- Two of the three sides of a face lie on one edge, and then the two corners of the face at the
ends of that edge count with opposite signs. -/
private theorem skewAdjacency_eq_zero [DecidableEq E] {s : Fin 3 → E}
    (hs : ¬Function.Injective s) : Surface.skewAdjacency (fun _ : Unit => s) = 0 := by
  have h : s 0 = s 1 ∨ s 1 = s 2 ∨ s 2 = s 0 := by
    by_contra! h
    refine hs fun a b hab => ?_
    fin_cases a <;> fin_cases b <;> first | rfl | (simp at hab; grind)
  ext i j
  simp only [Surface.skewAdjacency, Matrix.of_apply, Finset.univ_unique, Finset.sum_singleton,
    Fin.sum_univ_three, Matrix.zero_apply]
  have e : (1 : Fin 3) + 1 = 2 ∧ (2 : Fin 3) + 1 = 0 := by decide
  rw [zero_add, e.1, e.2]
  grind

/-- The official face matrix of an ideal triangulation is its skew-adjacency matrix. -/
private theorem faceMatrix_eq [Fintype F] [DecidableEq E] (T : Surface.IdealTriangulation S F E) :
    T.faceMatrix = Surface.skewAdjacency T.side := by
  ext i j
  rw [Surface.IdealTriangulation.faceMatrix, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Surface.IdealTriangulation.faceMatrixAt]
  split_ifs with h
  · simp [Surface.skewAdjacency]
  · rw [← skewAdjacency_eq_zero h]
    simp [Surface.skewAdjacency]

/-- **The face matrix on the interior edges.** For the gluing data of an ideal triangulation `T` it
is the face matrix of `T` on the interior edges of `T`. -/
theorem innerFaceMatrix_eq_submatrix [Fintype F] [Fintype E] [DecidableEq E]
    (T : Surface.IdealTriangulation S F E) (G : Canon.TriangleGluing E F) (hG : G.side = T.side) :
    G.innerFaceMatrix = T.innerFaceMatrix.submatrix
      (Equiv.subtypeEquivRight (Set.ext_iff.1 (coe_interiorEdges_eq T G hG)))
      (Equiv.subtypeEquivRight (Set.ext_iff.1 (coe_interiorEdges_eq T G hG))) := by
  ext a b
  have h := G.skewAdjacency_eq_neg_of_labelling (Equiv.refl E) (Equiv.refl F)
    (fun f k => congrFun₂ hG f k) a b
  simp [Canon.TriangleGluing.innerFaceMatrix, Surface.IdealTriangulation.innerFaceMatrix,
    faceMatrix_eq, h]

end Published3.Links
