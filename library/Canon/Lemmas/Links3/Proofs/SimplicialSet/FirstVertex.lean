import Canon.Lemmas.CobordismGeneral.Models.FirstVertex.Elements
import Canon.Published3.SimplicialSet.FirstVertex

/-!
# The first vertex map

The proofs on the cobordism hypothesis use the first vertex map
`CobordismGeneral.FirstVertex.firstVertex` of a simplicial set, and for a standard simplex the
functor `CobordismGeneral.FirstVertex.firstVertexFunctor`. They are the official ones.

## Main results

* `Published3.Links.FirstVertex.firstVertex_eq`,
  `Published3.Links.FirstVertex.firstVertexFunctor_eq`
-/

universe u

namespace Published3.Links.FirstVertex

/-- **The first vertex map** of the proofs is the official one. -/
theorem firstVertex_eq (X : SSet.{u}) :
    CobordismGeneral.FirstVertex.firstVertex X = firstVertexMap X :=
  rfl

/-- **The first vertex functor** of the proofs is the official one. -/
theorem firstVertexFunctor_eq (m : ℕ) :
    CobordismGeneral.FirstVertex.firstVertexFunctor.{u} m = firstVertexFunctor m :=
  rfl

end Published3.Links.FirstVertex
