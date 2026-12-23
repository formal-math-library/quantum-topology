/-
The sign-change operation of a line as a gluing map.
-/
import Canon.StrandChord.SignChange

/-!
# The sign-change operation as a gluing

The sign-change operation `StrandChord.signChange` of a line is the gluing map
`ChordAlgebra.glue` for the gluing that turns exactly this line upside down, every line staying
in its place; the rules for gluing then apply to it.

## Main results

* `StrandChord.signChange_eq_glue`: the sign-change operation is this gluing map.
* `StrandChord.signChange_mem_degreePart`: it keeps the degree.
-/

namespace StrandChord

variable (R : Type*) [CommRing R] {p : ℕ}

/-- The sign-change operation of the line `i` is the gluing map for the gluing in which every
line is the only piece of itself and exactly the line `i` is turned upside down. -/
theorem signChange_eq_glue (i : Fin p) :
    signChange R p i = ChordAlgebra.glue R (fun s => (s, 0)) (fun s => decide (s = i)) :=
  ChordAlgebra.liftLinear_turnLine R i

/-- The sign-change operation of a line keeps the degree: it maps the span of the classes of
the diagrams with `d` chords to itself. -/
theorem signChange_mem_degreePart (i : Fin p) (d : ℕ) (x : LinesAlgebra R p)
    (hx : x ∈ ChordAlgebra.degreePart R (Fin p) d) :
    signChange R p i x ∈ ChordAlgebra.degreePart R (Fin p) d := by
  rw [signChange_eq_glue]
  exact ChordAlgebra.glue_mem_degreePart R _ _ d x hx

end StrandChord
