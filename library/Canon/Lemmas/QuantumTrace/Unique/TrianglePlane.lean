/-
The plane coordinates of a smooth triangle are triangle coordinates: the sides of the plane
triangle are the connected components of the boundary.
-/
import Canon.Lemmas.QuantumTrace.Unique.BaryGerm

/-!
# Triangle coordinates of a smooth triangle

A surface with a smooth ideal triangulation with one face whose three sides lie on three
different edges has global plane coordinates on the plane triangle without its vertices
(`Surface.IdealTriangulation.IsSmooth.exists_isPlaneChart`).  These are triangle coordinates in
the sense of `Skein.IsTrianglePlane`: two boundary points of the surface lie in one connected
component of the boundary exactly when their coordinates lie on one side of the plane triangle.

## Main statement

* `Surface.IdealTriangulation.IsSmooth.exists_isTrianglePlane`: the plane coordinates of a smooth
  triangle are triangle coordinates, and the parametrisation of the surface by the plane is the
  parametrisation of the face in barycentric coordinates.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Surface.IdealTriangulation

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {F E : Type*}

/-- **The plane coordinates of a smooth triangle are triangle coordinates.**  Let `lam` be a
smooth ideal triangulation with one face whose three sides lie on three different edges.  There
are plane coordinates `par`, `pl` of the surface on the plane triangle without its vertices for
which two boundary points lie in one connected component of the boundary exactly when some
barycentric coordinate vanishes at both, and `par` sends the point of the plane with the
barycentric coordinates `x` to the point `x` of the face. -/
theorem IsSmooth.exists_isTrianglePlane [Subsingleton F] {o : Manifold.Orientation (𝓡∂ 2) S}
    {lam : IdealTriangulation S F E} (h : lam.IsSmooth (𝓡∂ 2) o) (f : F)
    (hf : Function.Injective (lam.side f)) :
    ∃ (par : EuclideanSpace ℝ (Fin 2) → S) (pl : S → EuclideanSpace ℝ (Fin 2)),
      Skein.IsTrianglePlane par pl ∧
      ∀ (x : Fin 3 → ℝ) (hx : x ∈ idealTriangle),
        par (triangleToPlane x) = lam.faceMap f ⟨x, hx⟩ := by
  obtain ⟨par, pl, hc, hpl, hside⟩ := h.exists_isPlaneChart f hf
  -- a boundary point lies on the edge of a side of the face
  have hedge : ∀ y ∈ (𝓡∂ 2).boundary S, ∃ k : Fin 3, y ∈ lam.edgeSet (lam.side f k) := by
    intro y hy
    obtain ⟨e, -, he⟩ := (mem_boundary_iff (T := lam)).1 hy
    obtain ⟨f', k, rfl⟩ := lam.side_surjective e
    obtain rfl := Subsingleton.elim f f'
    exact ⟨k, he⟩
  have hcomp : ∀ (k : Fin 3) (y : S), y ∈ lam.edgeSet (lam.side f k) →
      connectedComponentIn ((𝓡∂ 2).boundary S) y = lam.edgeSet (lam.side f k) := fun k y hy =>
    connectedComponentIn_boundary_eq (lam.isBoundaryEdge_side_of_injective f hf k) hy
  refine ⟨par, pl, ⟨hc, fun y hy y' hy' => ⟨fun hyy' => ?_, ?_⟩⟩, fun x hx => ?_⟩
  · obtain ⟨k, hk⟩ := hedge y hy
    obtain ⟨k', hk'⟩ := hedge y' hy'
    rw [hcomp k y hk, hcomp k' y' hk'] at hyy'
    have hkk' : k = k' := by
      by_contra hne
      exact Set.disjoint_left.1 (lam.edgeSet_disjoint (hf.ne hne)) hk (hyy' ▸ hk)
    subst hkk'
    exact ⟨k, ((hside k y).1 hk).2, ((hside k y').1 hk').2⟩
  · rintro ⟨k, hk, hk'⟩
    have h1 : y ∈ lam.edgeSet (lam.side f k) := (hside k y).2 ⟨hc.pl_mem y, hk⟩
    have h2 : y' ∈ lam.edgeSet (lam.side f k) := (hside k y').2 ⟨hc.pl_mem y', hk'⟩
    rw [hcomp k y h1, hcomp k y' h2]
  · rw [← hpl ⟨x, hx⟩, hc.par_pl]

end Surface.IdealTriangulation
