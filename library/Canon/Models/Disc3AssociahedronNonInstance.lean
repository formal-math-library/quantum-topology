import Canon.Models.Disc3Associahedron
import Canon.Models.Disc3Cocycle

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory.DefsSanity

open Disc3Unit hiding v isoOf

/-- (SM1) fails on `Disc3` for the pentagonator whose components are the point mass at
`(1, 1, 1, 1)`: that function is no 4-cocycle. -/
theorem pentOf_deltaOne_not_associahedron :
    ¬ (pentOf Disc3Model.deltaOne).Associahedron := fun h =>
  Disc3Model.not_isCocycle4_deltaOne ((disc3_associahedron_iff _).1 h)

end CategoryTheory.Bicategory.DefsSanity
