import Canon.Lemmas.StringNet.GappedBoundary.InsertionTerm
import Canon.Published3.StringNet.EdgeLabelling

/-!
# Labellings of the edges of a lattice with boundary

The operators on the states of a lattice with a gapped boundary are defined with labellings of the
bulk and boundary edges by simple objects. They are the official ones.

## Main result

* `Published3.Links.EdgeLabelling.labels_eq`: the two types of labellings.
-/

open CategoryTheory MonoidalCategory

namespace Published3.Links.EdgeLabelling

universe v u v₂ u₂

/-- **Labellings of the edges** by simple objects are the official ones. -/
theorem labels_eq (C : Type u) [Category.{v} C] [Preadditive C] [MonoidalCategory C] (M : Type u₂)
    [Category.{v₂} M] [Preadditive M] [MonoidalLeftAction C M] (E W : Type*) :
    StringNet.SurfaceLattice.Labels C M (W := W) (E := E) = EdgeLabelling C M E W :=
  rfl

end Published3.Links.EdgeLabelling
