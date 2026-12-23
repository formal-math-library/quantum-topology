/-
The top-dimensional simplices and the orientation of the boundary of a simplex.
-/
import Canon.Triangulation.Simplex
import Canon.Lemmas.Triangulation.SimplexBoundary

/-!
# The oriented boundary of a simplex

For the triangulation `TriangulationB.simplexBoundaryB n` of the `n`-sphere by the boundary of the
simplex with the vertices `0, …, n + 1`:

* `TriangulationB.simplexBoundaryB.facet a`: the `n`-simplex that omits the vertex `a`; these are
  all the `n`-simplices (`facetEquiv`), and the vertices of `facet a` in increasing order are
  `a.succAbove 0 < a.succAbove 1 < ⋯` (`facet_vertex`).
* `TriangulationB.simplexBoundaryB.orientation n`: the orientation that gives `facet a` the sign
  `(-1) ^ a`.
-/

namespace TriangulationB

namespace simplexBoundaryB

open AbstractSimplicialComplex

variable {n : ℕ}

/-- The `n`-simplex of the boundary of the simplex with the vertices `0, …, n + 1` that omits
the vertex `a`. -/
def facet (a : Fin (n + 2)) : (TriangulationB.simplexBoundaryB n).Simplex n :=
  ⟨Finset.univ.erase a, erase_univ_mem_faces_simplexBoundary a, card_erase_univ a⟩

/-- The vertices of the simplex omitting `a`, in increasing order. -/
theorem facet_vertex (a : Fin (n + 2)) (i : Fin (n + 1)) :
    (facet a).vertex i = a.succAbove i :=
  orderEmbOfFin_erase_univ a _ i

/-- The `n`-simplices of the boundary of the simplex with the vertices `0, …, n + 1` correspond
to the vertices: each omits exactly one vertex. -/
noncomputable def facetEquiv (n : ℕ) : Fin (n + 2) ≃ (TriangulationB.simplexBoundaryB n).Simplex n :=
  Equiv.ofBijective facet
    ⟨fun a b h => by
      have h1 : Finset.univ.erase a = Finset.univ.erase b := congrArg Subtype.val h
      by_contra hab
      exact Finset.notMem_erase a Finset.univ
        (h1 ▸ Finset.mem_erase.mpr ⟨hab, Finset.mem_univ a⟩),
    fun s => by
      obtain ⟨a, ha⟩ := exists_eq_erase_of_card s.2.2
      exact ⟨a, Subtype.ext ha.symm⟩⟩

/-- The correspondence sends a vertex to the simplex omitting it. -/
theorem facetEquiv_apply (a : Fin (n + 2)) : facetEquiv n a = facet a :=
  rfl

/-- The simplex omitting the vertex `a` corresponds to `a`. -/
theorem facetEquiv_symm_facet (a : Fin (n + 2)) : (facetEquiv n).symm (facet a) = a :=
  (facetEquiv n).symm_apply_apply a

/-- The orientation of the boundary of the simplex with the vertices `0, …, n + 1` in which the
`n`-simplex omitting the vertex `a` has the sign `(-1) ^ a`. -/
noncomputable def orientation (n : ℕ) : (TriangulationB.simplexBoundaryB n).Orientation n where
  sign s := (-1) ^ (((facetEquiv n).symm s : Fin (n + 2)) : ℕ)
  boundary_eq_zero t _ := by
    rw [finsum_eq_sum_of_fintype, ← (facetEquiv n).sum_comp]
    simp only [facetEquiv_apply, facetEquiv_symm_facet, facet_vertex, Units.val_pow_eq_pow_val,
      Units.val_neg, Units.val_one]
    exact sum_sum_erase_erase_eq_zero n t

/-- The sign of the simplex omitting the vertex `a`. -/
theorem orientation_sign_facet (a : Fin (n + 2)) :
    (orientation n).sign (facet a) = (-1) ^ (a : ℕ) := by
  change (-1 : ℤˣ) ^ (((facetEquiv n).symm (facet a) : Fin (n + 2)) : ℕ) = _
  rw [facetEquiv_symm_facet]

end simplexBoundaryB

end TriangulationB
