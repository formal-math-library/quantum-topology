/-
The corner numbers of a normal multicurve of an ideal triangulation.
-/
import Canon.Lemmas.Surface.NormalCurve.Matching
import Canon.Lemmas.Surface.NormalCurvePieces

/-!
# Corner numbers of a normal multicurve

A multicurve in normal position with respect to a smooth ideal triangulation is cut by the edges
into arcs, each of which joins two different sides of a face, so that it goes around one of the
three corners of the face.  For a face `f` and `j : Fin 3` let `x f j` be the number of arcs in
`f` around the vertex `j`, that is, joining the sides `j + 2` and `j`.  The number of points of
the multicurve on the side `j` of `f` is then `x f j + x f (j + 1)`.

So the edge numbers of a normal multicurve come from corner numbers.  This is the easy half of
the description of the edge numbers of normal multicurves; the other half, the realisation of
given corner numbers by a normal multicurve, is a construction.

## Main statements

* `Surface.IsTriangleMatching.exists_forall_ncard_eq_add`: for a non-crossing matching of points
  on the sides of a triangle, the numbers of points on the three sides are `x j + x (j + 1)`.
* `Surface.IdealTriangulation.IsNormalCurve.exists_cornerNumbers`: the edge numbers of a subset
  in normal position come from corner numbers.
-/

open scoped Manifold ContDiff
open Set

namespace Surface

/-- For a non-crossing matching of finitely many points on the sides of the triangle, each pair
joining two different sides, there are numbers `x 0`, `x 1`, `x 2` such that the side `j` carries
`x j + x (j + 1)` points: `x j` is the number of pairs joining the sides `j + 2` and `j`, the arcs
around the vertex `j`. -/
theorem IsTriangleMatching.exists_forall_ncard_eq_add {A : Fin 3 → Set ℝ}
    {M : Fin 3 × ℝ → Fin 3 × ℝ → Prop} (h : IsTriangleMatching A M) :
    ∃ x : Fin 3 → ℕ, ∀ j, (A j).ncard = x j + x (j + 1) := by
  refine ⟨fun j => (IsTriangleMatching.upper M (j + 2)).ncard, fun j => ?_⟩
  have e1 : j + 2 + 1 = j := by fin_cases j <;> rfl
  have e2 : j + 1 + 2 = j := by fin_cases j <;> rfl
  have key := h.ncard_upper_add (j + 2)
  rw [e1] at key
  show (A j).ncard = (IsTriangleMatching.upper M (j + 2)).ncard +
    (IsTriangleMatching.upper M (j + 1 + 2)).ncard
  rw [e2]
  exact key.symm

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {F E : Type*} {lam : IdealTriangulation S F E}

/-- **The edge numbers of a normal multicurve come from corner numbers.**  Let `C` be a subset
in normal position with respect to a smooth ideal triangulation, with edge numbers `k`.  Then
there are numbers `x f j`, one for each corner of each face, such that the edge carrying the side
`j` of the face `f` meets `C` in `x f j + x f (j + 1)` points: `x f j` counts the arcs of `C` in
`f` around the vertex `j`. -/
theorem IsNormalCurve.exists_cornerNumbers {o : Manifold.Orientation (𝓡∂ 2) S}
    (h : lam.IsSmooth (𝓡∂ 2) o) {C : Set S} {k : E → ℤ} (hC : lam.IsNormalCurve C k) :
    ∃ x : F → Fin 3 → ℕ, ∀ f j, k (lam.side f j) = x f j + x f (j + 1) := by
  obtain ⟨n, γ, hγ, rfl, hk⟩ := hC
  choose m t g a b y hcs using fun i =>
    (hγ.isEdgeTransverse i).exists_isCutStructure h (hγ.contMDiff i) (hγ.periodic i)
      (hγ.exists_mem_edgeSet i)
  choose M hM using fun f => hγ.exists_isTriangleMatching hcs f
  choose x hx using fun f => (hM f).exists_forall_ncard_eq_add
  refine ⟨x, fun f j => ?_⟩
  rw [hk, ← ncard_sideParams, hx f j]
  push_cast
  rfl

end IdealTriangulation

end Surface
