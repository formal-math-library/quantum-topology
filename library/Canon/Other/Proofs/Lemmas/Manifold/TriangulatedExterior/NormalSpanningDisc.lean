import Canon.Other.Proofs.Lemmas.Combinatorics.NormalPattern.Key
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.TubeExteriorCusped
import Canon.Other.Proofs.Lemmas.Manifold.NormalSurface.VertexBound
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedExterior.DiscPattern
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedExterior.EssentialDisc
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedExterior.Exactness
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedExterior.NormalDisc
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedExterior.Orientation
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedExterior.VertexVector
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedManifold.Polyhedral

/-!
# A normal spanning disc in every triangulation of the exterior of an unknot

The loop theorem gives an essential piecewise-linear disc, cutting it by the triangulation gives a
pattern with an odd count on the edges dual to a root cocycle, the vertex theorem gives a vertex
with such a pattern, and the surface of that pattern is a normal spanning disc.

## Main results

* `Canon.IsTube.exists_normal_spanning_disc`
-/

open Set

namespace Canon

open Triangulation TetraComplex

/-- Every triangulation of the exterior of an unknot has a normal spanning disc whose coordinates
form a minimal vertex solution, within the bounds for these. -/
theorem IsTube.exists_normal_spanning_disc {τ : SolidTorus → SphereThree} (hτ : IsTube τ)
    (hu : IsUnknotInSphere (tubeCore τ)) (T : Triangulation (knotExterior τ)) :
    ∃ (D : Set (knotExterior τ)) (v : T.NormalDiscType → ℕ),
      IsSpanningDisc D ∧ T.IsNormalSurfaceWithCoordinates D v ∧
        T.IsMinimalVertexSolution v ∧
        ∀ d, v d ≤ 2 ^ (7 * T.numTetrahedra) ∧ Nat.size (v d) ≤ 7 * T.numTetrahedra + 1 := by
  have hM := hτ.isTopologicalManifoldWithBoundary_knotExterior manifoldInterior_sphereThree
  have := hτ.compactSpace_knotExterior
  have hX := T.isPLManifoldSet_geometricComplex hM
  have hb := T.mem_plBoundary_iff hM
  have hK := T.isPseudoManifold_tetraComplex hM
  have hsub : ∀ F, T.tetraComplex.IsBoundaryTriangle F →
      closedSimplex F ⊆ plBoundary 3 T.geometricComplex.space := fun F hF =>
    closedSimplex_subset_plBoundary hX hF
  obtain ⟨θ, ρ, j, hθ, h0, hroot, hj, hess⟩ := exists_essential_disc hτ hu T hX hb
  obtain ⟨w, hw⟩ := exists_isRootCocycle (fun F hF => hθ.mono (hsub F hF))
    fun F hF x hx => h0 x (hsub F hF hx)
  obtain ⟨P, hP⟩ := exists_isOddSpanning hX hθ h0 hw ρ hroot hj hess
  obtain ⟨ε, hε⟩ := exists_isOrientation_tetraComplex T
  have hex : T.tetraComplex.IsExact := by
    refine hτ.isExact_tetraComplex T (fun s hs => exists_tet_superset hX hs) fun p => ?_
    have hmem : (T.spaceHomeo.symm (hτ.isTubeFamily.boundaryTorus () p)).1 ∈
        plBoundary 3 T.geometricComplex.space := by
      rw [hb, Homeomorph.apply_symm_apply]
      exact hτ.boundaryTorus_mem_manifoldBoundary p
    exact exists_isBoundaryTriangle_of_mem_plBoundary hX hmem
  obtain ⟨v, hv, hvv, -, hspan, hc⟩ := exists_vertex_isOddSpanning hK hε hex
    (μ := T.tetraComplex.capEdges w)
    (fun e he => ⟨(Finset.mem_filter.1 he).1, exists_boundary_of_mem_capEdges he⟩) ⟨P, hP⟩
  obtain ⟨D, hD, hDv⟩ := exists_normal_disc hM hK hθ h0 hw v hv hspan hc
  have hbd : ∃ F x, (ofVector hK hv).IsIncidence F x ∧ (T.tetraComplex.tetsAt F).card = 1 := by
    have h1 := hspan.2
    have hne : (ofVector hK hv).countOn (T.tetraComplex.capEdges w) ≠ 0 := fun h => by
      rw [h, Nat.cast_zero] at h1
      exact zero_ne_one h1
    obtain ⟨x, hx⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero hne)
    obtain ⟨hxp, hxe⟩ := Finset.mem_filter.1 hx
    obtain ⟨F, hF, hF1⟩ := exists_boundary_of_mem_capEdges hxe
    exact ⟨F, x, Pattern.isIncidence_of_mem_trianglesAt hxp hF, hF1⟩
  have hmin := isMinimalVertexSolution_onDiscTypes hK hv hvv hspan.1 hc hbd
  exact ⟨D, _, hD, hDv, hmin, fun d => hmin.le_two_pow_and_size_le T d⟩

end Canon
