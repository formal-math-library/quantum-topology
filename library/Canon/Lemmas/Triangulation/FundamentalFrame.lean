import Canon.Lemmas.Triangulation.AgreeingOrientation
import Canon.Lemmas.Triangulation.FrameSign
import Canon.Lemmas.Triangulation.SignedChain

/-!
# The signs of a smooth triangulation and the order of the vertices

A `C¹` triangulation of a closed oriented manifold has an orientation that agrees with the one of
the manifold. Its sign at a top simplex is `1` exactly when the edges from the first vertex to the
others, in the order of the vertices, are a positive frame.

## Main results

* `TriangulationB.Orientation.isFundamental_iff_edgeFrameDet`: the signs as signs of frames.
-/

open Module AbstractSimplicialComplex

namespace TriangulationB

variable {d : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin (d + 1))) H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [T2Space M]
  [BoundarylessManifold I M] {T : TriangulationB M}

/-- In a `C¹` triangulation of a closed oriented manifold the signs of the top simplices agree with
the orientation exactly when each of them is the sign of the frame of edges from the first vertex,
in the order of the vertices. The frame is read in the chart at a point of the simplex, and the
sign of this chart is taken into account. -/
theorem Orientation.isFundamental_iff_edgeFrameDet (hT : T.IsOfClass I 1)
    (o : HQFT.ManifoldOrientation I M) (oT : T.Orientation (d + 1)) :
    oT.IsFundamental o.toOrientation ↔
      ∀ (s : T.Simplex (d + 1)) (x : T.complex.stdRealization)
        (G : (Fin T.numVertices → ℝ) → EuclideanSpace ℝ (Fin (d + 1)))
        (L : (Fin T.numVertices → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (d + 1))),
        (x : Fin T.numVertices → ℝ) ∈ closedFace s.1 →
        (∀ y : T.complex.stdRealization, (y : Fin T.numVertices → ℝ) ∈ closedFace s.1 →
          G y = extChartAt I (T.toHomeomorph x) (T.toHomeomorph y)) →
        HasFDerivWithinAt G L (closedFace s.1) x →
          0 < ((oT.sign s : ℤ) : ℝ) * ((o.sign (T.toHomeomorph x) : ℤ) : ℝ) *
            edgeFrameDet L s.vertex := by
  have key := fun (oT : T.Orientation (d + 1)) (h : oT.IsFundamental o.toOrientation) =>
    hT.mul_edgeFrameDet_pos o (ε := oT.sign)
      (oT.signedChain_sign ▸ oT.isFundamentalCycle_singularChain_iff.2 h)
  refine ⟨fun h s x G L hx hG hL => key oT h s x hx hG hL, fun h => ?_⟩
  obtain ⟨oT', h', -⟩ := existsUnique_isFundamental T o.toOrientation
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := d + 1))
  suffices hs : oT.sign = oT'.sign by
    cases oT
    cases oT'
    cases hs
    exact h'
  funext s
  let x : T.complex.stdRealization := ⟨_, T.complex.map_mem_realization s.vertex s.2.1
    (Finset.orderEmbOfFin_mem _ _) stdSimplex.barycenter⟩
  have hx : (x : Fin T.numVertices → ℝ) ∈ closedFace s.1 :=
    map_mem_closedFace s.vertex (fun j => Finset.orderEmbOfFin_mem _ _ j) _
  obtain ⟨G, L, -, -, -, hG, -, hL, -⟩ := hT.exists_chartFun x s.2.1 hx
  have h1 := h s x G L hx hG hL
  have h2 := key oT' h' s x hx hG hL
  by_contra hne
  rw [Int.units_ne_iff_eq_neg.1 hne, Units.val_neg, Int.cast_neg, neg_mul, neg_mul] at h1
  linarith

end TriangulationB
