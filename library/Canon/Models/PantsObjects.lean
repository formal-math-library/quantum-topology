import Canon.Models.CobordismObjects

namespace PantsObjects

open KhovanovRozansky OneCobordism CobordismObjects

/-- The object of `Cob_∅` made of two circles.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §9, unnumbered (p. 95).
-/
def twoCircleObj : OneManifold Empty sEmpty sEmpty_balanced where
  arc := Equiv.equivOfIsEmpty _ _
  circles := 2

/-- The pair of pants from one circle to two circles: one component of genus `0` on which the
three boundary circles lie.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §9, unnumbered (p. 95).
-/
def pants : TwoCobordism circleObj twoCircleObj where
  Comp := Unit
  genus _ := 0
  comp _ := ()

/-- The pair of pants from two circles to one circle: one component of genus `0` on which the
three boundary circles lie.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §9, unnumbered (p. 95).
-/
def copants : TwoCobordism twoCircleObj circleObj where
  Comp := Unit
  genus _ := 0
  comp _ := ()

end PantsObjects
