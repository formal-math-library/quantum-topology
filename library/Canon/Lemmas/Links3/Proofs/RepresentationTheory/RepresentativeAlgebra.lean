import Canon.Lemmas.Links3.Proofs.RepresentationTheory.RepresentativeFunction
import Canon.Published3.CompactGroup.RepresentativeAlgebra

/-!
# The algebra of representative functions

The representative functions on a topological group form a star subalgebra of the continuous
functions.  It is the same algebra when they are described by traces of matrix representations and
when they are described by their translates.

## Main results

* `Published3.Links.RepresentativeAlgebra.representativeAlgebra_eq`
-/

namespace Published3.Links.RepresentativeAlgebra

/-- The functions `g ↦ tr (M π g)` and the continuous functions with a finite-dimensional space of
translates are the same star subalgebra of the continuous functions. -/
theorem representativeAlgebra_eq (G : Type*) [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] :
    WittenVolume.representativeAlgebra G = Published3.representativeAlgebra G :=
  SetLike.ext isRepresentative_iff_isRepresentativeFunction

end Published3.Links.RepresentativeAlgebra
