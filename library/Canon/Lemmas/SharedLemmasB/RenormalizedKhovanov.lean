/-
The bidegree parts of `gl₂` Khovanov–Rozansky homology as parts of Khovanov homology.
-/
import Canon.BarNatan.KhovanovGroup
import Canon.Lasagna.KhovanovTheory

/-!
# The renormalised Khovanov groups

The groups that make up `gl₂` Khovanov–Rozansky homology are the graded parts of the Khovanov
homology of a diagram, with the quantum degrees reversed and shifted by the writhe.

* `SharedLemmasB.khRTwoPart_eq`: the part of a bidegree is a part of Khovanov homology.
* `SharedLemmasB.khRTwoPart_eq_part`: every part of Khovanov homology arises in this way.
-/

open BarNatan

namespace SharedLemmasB

variable (so : Lasagna.StateOrders) (D : OrientedTangleDiagram [])

/-- The part of bidegree `(h, q)` of `gl₂` Khovanov–Rozansky homology is the part of degree
`-q - w` of the Khovanov homology in degree `h`, for `w` the writhe of the mirror image. -/
theorem khRTwoPart_eq (p : ℤ × ℤ) :
    Lasagna.khRTwoPart so D p =
      (khovanovHomology D Fin.instLinearOrder (so D) p.1).part
        (-p.2 - ((D.numNegative : ℤ) - D.numPositive)) :=
  rfl

/-- The part of bidegree `(h, -j - w)` of `gl₂` Khovanov–Rozansky homology is the part of degree
`j` of the Khovanov homology in degree `h`. -/
theorem khRTwoPart_eq_part (h j : ℤ) :
    Lasagna.khRTwoPart so D (h, -j - ((D.numNegative : ℤ) - D.numPositive)) =
      (khovanovHomology D Fin.instLinearOrder (so D) h).part j := by
  rw [khRTwoPart_eq]
  congr 1
  ring

end SharedLemmasB
