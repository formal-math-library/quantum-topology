import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FieldInvariantPull
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.StiefelFieldHybrid

/-!
# Stars of barycentres off a subcomplex

A point in the star of the barycentre of a simplex not spanned by a set of vertices is off the
subcomplex spanned by that set.

## Main results

* `Canon.SmoothTriangulation.exists_notMem_ne_zero_of_mem_barycentreStar`
-/

noncomputable section

open scoped Manifold ContDiff Topology Classical
open Set Filter Function

namespace Canon.SmoothTriangulation

open FieldDegree

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M]
  [Nonempty M] {f : (EuclideanSpace ℝ (Fin 3)) → M} {Z : Set (EuclideanSpace ℝ (Fin 3))}
      (T : SmoothTriangulation 3 M)
  {C : Finset (Fin T.numVertices)}

omit [Nonempty M] in
/-- A point in the star of the barycentre of a simplex not spanned by `C` is off the subcomplex
spanned by `C`. -/
theorem exists_notMem_ne_zero_of_mem_barycentreStar {s : Finset (Fin T.numVertices)}
    (hsC : ¬s ⊆ C) {q : M} (hq : q ∈ T.barycentreStar s) :
    ∃ i ∉ C, (T.homeo.symm q).1 i ≠ 0 := by
  obtain ⟨x, hx, rfl⟩ := hq
  obtain ⟨i, hi, hiC⟩ := Finset.not_subset.1 hsC
  exact ⟨i, hiC, by simpa using (hx i hi).1.ne'⟩

end Canon.SmoothTriangulation

end
