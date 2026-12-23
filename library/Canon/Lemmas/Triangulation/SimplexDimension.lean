/-
The dimension of the simplices of a triangulated manifold with boundary.
-/
import Canon.Lemmas.Triangulation.Linearisation

/-!
# The dimension of simplices

A simplex of a `C¹` triangulation of a manifold, possibly with boundary, has at most one vertex more
than the dimension of the manifold, as the triangulation has injective differentials along it.

## Main result

* `TriangulationB.IsOfClass.card_le_finrank`
-/

open Module Topology AbstractSimplicialComplex
open scoped Manifold

namespace TriangulationB

/-- The dimension of a simplex of a `C¹` triangulation is at most that of the manifold. -/
theorem IsOfClass.card_le_finrank {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] {T : TriangulationB M}
    (hT : T.IsOfClass I 1) {s : Finset (Fin T.numVertices)} (hs : s ∈ T.complex.faces) :
    s.card ≤ finrank ℝ E + 1 := by
  obtain ⟨x, hx, -, -⟩ := exists_barycentre hs
  obtain ⟨g, -, hg, hinj⟩ := hT.2 s hs
  obtain ⟨b, hb⟩ : s.Nonempty := (T.complex.isRelLowerSet_faces hs).1
  obtain ⟨j, hj1, hjs, -⟩ := exists_edgeParametrisation hb
  let L : (Fin T.numVertices → ℝ) →L[ℝ] E :=
    mfderivWithin 𝓘(ℝ, Fin T.numVertices → ℝ) I g (closedFace s) x
  have hL := ((hg x hx).mdifferentiableWithinAt one_ne_zero).hasMFDerivWithinAt
  have hA : Function.Injective (L.comp j).toLinearMap :=
    (injective_iff_map_eq_zero _).2 fun c hc => funext fun i => by
      simpa [hj1] using congrFun (hinj x hx _ hL (j c) (hjs c).1 (hjs c).2 hc) i
  have := LinearMap.finrank_le_finrank_of_injective hA
  rw [finrank_fintype_fun_eq_card, Fintype.card_coe, Finset.card_erase_of_mem hb] at this
  omega

end TriangulationB
