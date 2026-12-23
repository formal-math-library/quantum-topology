import Canon.Lemmas.DerivedGeometry.AnimatedDG.TensorDesc
import Canon.Lemmas.DerivedGeometry.Cells.Semifree

/-!
# Maps out of the ground ring in the infinity-category of dg algebras

The ground ring is initial among semifree algebras: there is exactly one simplex of maps out of it
in each dimension.  This fails for families of maps that need not fix the forms.

## Main results

* `SatakeTheory.existsUnique_simplex_groundAlgebra`.
-/

universe u

open CategoryTheory Opposite Simplicial DerivedGeometry

namespace SatakeTheory

variable {k : Type u} [CommRing k]

/-- In each dimension there is exactly one simplex of maps from the ground ring to a semifree
algebra: it is strictly initial in the simplicial category of semifree algebras. -/
theorem existsUnique_simplex_groundAlgebra (S : {R : CommDGAlgCat.{u} k // IsSemifree R})
    (d : SimplexCategoryᵒᵖ) :
    ∃! _φ : ((semifreeAlgebras k).hom ⟨groundAlgebra k, isSemifree_groundAlgebra k⟩ S :
      SSet.{u}).obj d, True := by
  let e := mapsUnderFormsEquiv (groundAlgebra k) S.1 d
  exact ⟨e.symm (fromGround _), trivial, fun φ _ => e.injective (groundAlgebra_hom_ext _ _)⟩

end SatakeTheory
