import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.InvertibleSource
import Canon.Published2.Decalage.Projection

/-!
# The shift of the simplex category

The proofs define the functor that adjoins a new first vertex, and the inclusion of the old
vertices, a second time. The functor is the official one, and the inclusion of the old vertices is
the projection of the décalage of the universal simplicial object.

## Main results

* `Published3.Links.SimplexShift.simplexShift_eq`;
* `Published3.Links.SimplexShift.simplexShiftSucc_eq`.
-/

open CategoryTheory Opposite

namespace Published3.Links.SimplexShift

/-- The functor that adjoins a new first vertex is the official shift. -/
theorem simplexShift_eq : Canon.simplexShift = Published2.Decalage.shift := rfl

/-- The inclusion of the old vertices is the official projection of the décalage, for the simplicial
object that the simplex category itself is. -/
theorem simplexShiftSucc_eq (a : SimplexCategory) : (Canon.simplexShiftSucc.app a).op =
    ((Published2.Decalage.proj SimplexCategoryᵒᵖ).app (𝟭 SimplexCategoryᵒᵖ)).app (op a) :=
  rfl

end Published3.Links.SimplexShift
