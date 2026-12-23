/-
The colours of the vertices of the doubled tetrahedron.
-/
import Canon.Lemmas.TuraevViro.GluedTetrahedra

/-!
# Colours on the doubled tetrahedron

The two tetrahedra of the doubled tetrahedron are glued by identities, so a point of the glued space
keeps its barycentric coordinates, and a vertex its number.

## Main results

* `SpineCalculus.DoubledColours.colour_eq`: a point with the coordinates of the vertex `a` has
  colour `a`.
-/

noncomputable section

open TuraevViro

namespace SpineCalculus.DoubledColours

/-- The doubled tetrahedron. -/
abbrev doubled := doubledTetrahedron fun _ => False

/-- Its underlying space. -/
abbrev Glued : Type := GluedSpace doubled.side doubled.perm doubled.ideal

/-- No vertex is ideal. -/
theorem not_ideal : ∀ t a, ¬ doubled.ideal t a := fun _ _ => id

/-- The barycentric coordinates of a point. -/
def coords : Glued → Fin 4 → ℝ :=
  Quot.lift (fun p => (p.2 : Fin 4 → ℝ)) fun p q ⟨f, _, _, _, he⟩ => by rw [he]; rfl

/-- The number of the vertex at a point, `0` off the vertices. -/
def colour (p : Glued) : Fin 4 :=
  if h : ∃ a, coords p = Pi.single a 1 then h.choose else 0

/-- A point with the coordinates of a vertex has its number. -/
theorem colour_eq {p : Glued} {a : Fin 4} (h : coords p = Pi.single a 1) : colour p = a := by
  have he : ∃ b, coords p = Pi.single b 1 := ⟨a, h⟩
  have e := he.choose_spec.symm.trans h
  rw [colour, dif_pos he]
  by_contra hne
  simpa [hne] using congrFun e he.choose

end SpineCalculus.DoubledColours
