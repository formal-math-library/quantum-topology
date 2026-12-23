/-
The two-tetrahedron gluing of the sister of the figure-eight knot complement.
-/
import Canon.Lemmas.FurtherNotions.RegularGluing.Paths
import Canon.TuraevViro.IdealTriangulation.Sanity

/-!
# The sister of the figure-eight knot complement

Each side of one ideal tetrahedron is glued to the side of another with the same number by a map
that exchanges two vertices.  The result is oriented, no orders of the vertices agree on all the
faces, and six tetrahedra lie around each edge.

## Main results

* `FurtherNotions.Sister.edgeCount_eq`: the incidence numbers of the two edges.
* `FurtherNotions.Sister.not_ordered`: there are no agreeing orders.
* `FurtherNotions.Sister.isRegular`: regular tetrahedra fit together.
-/

noncomputable section

open TuraevViro TuraevViro.GluedTetrahedra TuraevViro.IdealTriangulationSanity

namespace FurtherNotions.Sister

/-- The gluing is an oriented ideal triangulation. -/
theorem isOrientedIdeal : figureEightSister.IsOrientedIdeal :=
  ⟨fun _ _ => trivial, by decide⟩

/-- **No orders agree.**  However the vertices of the two tetrahedra are ordered, the orders differ
on some face. -/
theorem not_ordered (r : Bool → Equiv.Perm (Fin 4)) : ∃ f b c : Fin 4, b ≠ f ∧ c ≠ f ∧
    r false b < r false c ∧
      r true (figureEightSisterPerm f c) < r true (figureEightSisterPerm f b) := by
  have h : ∀ x y : Equiv.Perm (Fin 4), ∃ f b c : Fin 4, b ≠ f ∧ c ≠ f ∧
      x b < x c ∧ y (figureEightSisterPerm f c) < y (figureEightSisterPerm f b) := by
    decide +kernel
  exact h _ _

/-- Each edge carries two edges of one kind and one of the third kind of each tetrahedron. -/
theorem edgeCount_eq (e : figureEightSister.Edge) :
    (∀ t, figureEightSister.edgeCount e t = ![2, 0, 1]) ∨
      ∀ t, figureEightSister.edgeCount e t = ![0, 2, 1] := by
  obtain ⟨x, rfl⟩ := Quot.exists_rep e
  have h : ∀ t, figureEightSister.edgeCount (figureEightSister.edge x.1 x.2) t =
      if x ∈ figureEightSisterFirst then ![2, 0, 1] else ![0, 2, 1] := fun t => funext fun j => by
    simp only [edgeCount, fun s => edge_figureEightSister_eq_iff (t, s) x]
    revert x t j
    decide +kernel
  by_cases hx : x ∈ figureEightSisterFirst
  · exact Or.inl fun t => (h t).trans (if_pos hx)
  · exact Or.inr fun t => (h t).trans (if_neg hx)

/-- Six tetrahedra lie around each edge. -/
theorem isRegular : RegularGluing.IsRegular figureEightSister where
  oriented := isOrientedIdeal
  six := by
    unfold RegularGluing.cross neighbourSide gluingPerm
    decide +kernel
  two := by
    unfold RegularGluing.cross neighbourSide gluingPerm
    decide +kernel
  three := by
    unfold RegularGluing.cross neighbourSide gluingPerm
    decide +kernel

end FurtherNotions.Sister

end
