/-
The triangulation of a point.
-/
import Canon.Triangulation.Simplex
import Canon.Lemmas.Triangulation.Realization

/-!
# The triangulation of a point

The one-point space is triangulated by one vertex.  This triangulation has no simplices of
positive dimension, so that in every positive dimension it has exactly one orientation, the
empty family of signs.

* `TriangulationB.punit`: the triangulation of the one-point space.
* `TriangulationB.punit.orientation`: its orientation in a positive dimension.
-/

universe u

open AbstractSimplicialComplex

namespace TriangulationB

/-- The realisation of the complex with one vertex has exactly one point. -/
noncomputable instance uniqueRealizationTop :
    Unique (⊤ : AbstractSimplicialComplex (Fin 1)).stdRealization where
  default := (⊤ : AbstractSimplicialComplex (Fin 1)).vertex 0
  uniq x := by
    apply Subtype.ext
    have hx := (⊤ : AbstractSimplicialComplex (Fin 1)).realization_subset_stdSimplex x.2
    have hy := (⊤ : AbstractSimplicialComplex (Fin 1)).realization_subset_stdSimplex
      ((⊤ : AbstractSimplicialComplex (Fin 1)).vertex 0).2
    funext i
    have h1 := hx.2
    have h2 := hy.2
    rw [Fin.sum_univ_one] at h1 h2
    rw [Subsingleton.elim i 0, h1, h2]

/-- The triangulation of the one-point space: one vertex and no other simplex. -/
noncomputable def punit : TriangulationB PUnit.{u + 1} :=
  TriangulationB.ofHomeomorph (⊤ : AbstractSimplicialComplex (Fin 1))
    (Homeomorph.homeomorphOfUnique _ _)

namespace punit

/-- The triangulation of a point has no simplices of positive dimension. -/
theorem isEmpty_simplex {d : ℕ} (hd : 0 < d) : IsEmpty (punit.{u}.Simplex d) :=
  ⟨fun s => by
    have h : s.1.card ≤ 1 := (Finset.card_le_univ s.1).trans (Fintype.card_fin 1).le
    have h' := s.2.2
    omega⟩

/-- The orientation of the triangulation of a point in a positive dimension: there are no
simplices of that dimension, hence no signs to choose and no condition. -/
noncomputable def orientation {d : ℕ} (hd : 0 < d) : punit.{u}.Orientation d where
  sign s := (isEmpty_simplex hd).elim s
  boundary_eq_zero _ _ := by
    have := isEmpty_simplex.{u} hd
    exact finsum_of_isEmpty _

end punit

end TriangulationB
