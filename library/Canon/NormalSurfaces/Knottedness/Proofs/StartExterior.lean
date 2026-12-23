import Canon.NormalSurfaces.Knottedness.Proofs.StartUnknotted
import Canon.Other.Proofs.Lemmas.Combinatorics.NormalPattern.Key
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.TubeExteriorCusped
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedExterior.DiscPattern
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedExterior.EssentialDisc
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedExterior.Exactness
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedExterior.Orientation
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedManifold.Polyhedral

/-!
# The first stage of the exterior of an unknot is not useful

In every triangulation of the exterior of an unknot some connected acyclic pattern meets the edges
dual to a root cocycle oddly often, so the first stage of its ordered tetrahedra is not useful
for the fundamental group.

## Main results

* `Knottedness.IsStageData.not_isPiUseful_start_of_isUnknotInSphere`.
-/

namespace NormalSurfaces.Knottedness.IsStageData

open Canon Canon.Triangulation Canon.TetraComplex

/-- **For the exterior of an unknot the first stage is not useful for the fundamental group**,
however its tetrahedra are ordered. -/
theorem not_isPiUseful_start_of_isUnknotInSphere {τ : SolidTorus → SphereThree} (hτ : IsTube τ)
    (hu : IsUnknotInSphere (tubeCore τ)) (T : Triangulation (knotExterior τ)) {n : ℕ}
    {v : Fin n → Fin 4 → Fin T.numVertices} (h : IsStageData v)
    (hv : IsListing v T.tetraComplex) : ¬ h.start.IsPiUseful := by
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
  obtain ⟨x, hx, -, -, hspan, hc⟩ := exists_vertex_isOddSpanning hK hε hex
    (μ := T.tetraComplex.capEdges w)
    (fun e he => ⟨(Finset.mem_filter.1 he).1, exists_boundary_of_mem_capEdges he⟩) ⟨P, hP⟩
  obtain ⟨r, hr⟩ := hw
  refine h.not_isPiUseful_start_of_pattern hv hK (fun F hF a ha b hb c hc => ?_) hspan.1 hc hspan.2
  obtain ⟨g, φ, -, -, -, hwφ⟩ := hr F hF
  rw [hwφ a ha b hb, hwφ b hb c hc, hwφ a ha c hc]
  linear_combination CharTwo.add_self_eq_zero (φ b)

end NormalSurfaces.Knottedness.IsStageData
