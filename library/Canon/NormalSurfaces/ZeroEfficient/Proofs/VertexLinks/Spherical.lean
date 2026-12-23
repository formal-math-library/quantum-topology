/-
Every vertex of a gluing of a closed 3-manifold is spherical.
-/
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Lemmas.NormalSurface.Gluing.NoReversedEdge
import Canon.Lemmas.NormalSurfaces.Manifold.SphericalRoots
import Canon.NormalSurfaces.ZeroEfficient.Proofs.VertexLinks.LinkCount
import Canon.NormalSurfaces.ZeroEfficient.Proofs.VertexLinks.TwoCopies
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedManifold.Polyhedral

/-!
# The vertices of a glued closed manifold are spherical

The polyhedron of the second subdivision of a gluing is the glued space.  When that space is a
3-manifold the link of each of its vertices is a surface of Euler characteristic two, without
boundary as every face is glued.  The moves from a gluing that reverses no edge to its second
subdivision keep the deficits at the old vertices, so these are spherical in the gluing.

## Main results

* `NormalSurfaces.isSphericalVertex_of_nontrivial`: manifolds with boundary and no reversed edge.
* `NormalSurfaces.isSphericalVertex_of_isClosedManifold`: every vertex is spherical.
-/

open Finset Canon Canon.GluingSpines TetrahedralGluing

noncomputable section

namespace NormalSurfaces

variable {σ : Type} [Finite σ] (g : TetrahedralGluing σ)

/-- Every vertex of the second subdivision of a glued 3-manifold is spherical. -/
theorem isSphericalVertex_secondSubdivision_of_manifold
    (hM : IsTopologicalManifoldWithBoundary 3 g.space) (v : (secondSubdivision g).Vertices) :
    (secondSubdivision g).IsSphericalVertex v.1 := by
  classical
  let := Fintype.ofFinite σ
  let : Fintype (secondSubdivision g).Vertices := Fintype.ofFinite _
  let : LinearOrder ((secondSubdivision g).Vertices → ℝ) := linearOrderOfSTO WellOrderingRel
  let _ : DecidableEq ((secondSubdivision g).Vertices → ℝ) := LinearOrder.toDecidableEq
  have hL : ∀ f, (TetrahedralGluing.subdivision g).vertexMap f = 1 := fun _ => rfl
  obtain ⟨h, -⟩ := g.exists_homeomorph_secondSubdivision
  set X := SpineModels.realise
    (secondSubdivision g).simplicialComplex.toPreAbstractSimplicialComplex
  have hX : IsTopologicalManifoldWithBoundary 3 X.space :=
    hM.of_homeomorph h.symm
  have hpm := (TetrahedralGluing.subdivision g).isTetrahedralPseudomanifold_realise hL
  obtain ⟨c, hc⟩ := exists_cornerClass v.2
  have hv : {SpineModels.corner v} ∈ X.faces :=
    (TetrahedralGluing.subdivision g).mem_faces_iff_facetPoints.2 ⟨singleton_nonempty _, c.1,
      singleton_subset_iff.2 (mem_image.2
        ⟨c.2, mem_univ _, congrArg SpineModels.corner (Subtype.ext hc)⟩)⟩
  obtain ⟨hS, -, hB⟩ := hpm.isSurface_link hv
  rcases isDisc_linkTriangles_or_isSphere hpm.finite hX hv with hdisc | ⟨-, -, -, hχ⟩
  · exact absurd hB hdisc.boundary_nonempty.ne_empty
  have hcount := two_mul_eulerChar_linkTriangles (TetrahedralGluing.subdivision g) hL v
    fun e he => by
      have h1 := hS.degree_le e he
      have h2 : TriangleSurface.degree (linkTriangles hpm.finite (SpineModels.corner v)) e ≠ 1 :=
        fun h => notMem_empty e (hB ▸ mem_filter.2 ⟨he, h⟩)
      have h3 := TriangleSurface.one_le_degree he
      change TriangleSurface.degree (linkTriangles hpm.finite (SpineModels.corner v)) e = 2
      change 1 ≤ TriangleSurface.degree (linkTriangles hpm.finite (SpineModels.corner v)) e at h3
      omega
  rw [linkSurface, hχ] at hcount
  show 2 * Nat.card ((TetrahedralGluing.subdivision (TetrahedralGluing.subdivision g)).EdgeFrom v.1)
      =
    Nat.card ((TetrahedralGluing.subdivision (TetrahedralGluing.subdivision g)).CornerAt v.1) + 4
  omega

/-- The vertices of a gluing of several tetrahedra that reverses no edge and has a manifold as
space, with or without boundary, are spherical. -/
theorem isSphericalVertex_of_nontrivial [Nontrivial σ]
    (hM : IsTopologicalManifoldWithBoundary 3 g.space) (hrev : g.HasNoReversedEdge)
    {v : g.EndPair} (hv : g.tail v = v) : g.IsSphericalVertex v := by
  have h := (markedEquivalent_secondSubdivision hrev).1.rootedEquivalent_of_respectsGluing.2
    fun _ _ _ _ => Iff.rfl
  simp only [MarkedGluing.rooted, markRoots_true] at h
  have hroot : g.IsRooted {w | g.tail w = w} := ⟨‹_›, ‹_›, hrev, fun _ hr => hr,
    fun _ hw hn => absurd hw hn, fun c => ⟨_, tail_cornerClass g c, Relation.EqvGen.refl _⟩⟩
  refine (rootsSpherical_iff h hroot).2 ?_ v hv
  rintro r ⟨c, -, rfl⟩
  exact isSphericalVertex_secondSubdivision_of_manifold g hM ((secondSubdivision g).cornerVertex c)

/-- **Vertices of a glued closed manifold are spherical.**  If the space of a gluing of finitely
many tetrahedra is a closed 3-manifold, at each vertex twice the number of edge ends exceeds the
number of corners by four. -/
theorem isSphericalVertex_of_isClosedManifold (hM : TopManifold.IsClosedManifold 3 g.space)
    {v : g.EndPair} (hv : g.tail v = v) : g.IsSphericalVertex v := by
  obtain ⟨c, rfl⟩ := exists_cornerClass hv
  have : Nontrivial (σ × Bool) := ⟨⟨(c.1, true), (c.1, false), by simp⟩⟩
  have hM₂ := isClosedManifold_twoCopies g hM
  exact (isSphericalVertex_twoCopies_iff g true _).1 (isSphericalVertex_of_nontrivial
    (twoCopies g) hM₂.toOther.isTopologicalManifoldWithBoundary
    ((twoCopies g).hasNoReversedEdge_of_isClosedManifold hM₂)
    (v := copyEndPair g true (g.cornerClass c)) rfl)

end NormalSurfaces

end
