import Canon.Lemmas.DerivedGeometry.SmoothDescent.SheafPointHomology
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.SheafSections

/-!
# Values of sheaves at dg points

The value of a sheaf at a dg point is its homology in degree zero there.  It is a functor of the
dg point.

## Main definitions

* `SatakeTheory.CoarseFunctor.sheafValue`, `SatakeTheory.CoarseFunctor.sheafValueMap`: the values, and
  their maps along edges of dg points.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k]

/-- Modules over an algebra are single modules. -/
def toSingleModules (A : (DGAlgebra k) _⦋0⦌) :
    (InfinityCat.underlying (modProj A) : SSet.{u + 1}) ⟶ (singleModules k : SSet.{u + 1}) :=
  Subcomplex.lift ((InfinityCat.underlying (modProj A)).ι ≫ (Mod A).ι)
    (InfinityCat.range_le_fibre _ _ _
      ((Category.assoc _ _ _).trans (InfinityCat.fibre_ι_comp _ _)))

variable {Y : Prestack k}

/-- The homology in degree zero of a sheaf at a dg point. -/
abbrev sheafValue (K : StableHomotopy (isStableCategory_qcoh Y))
    (v : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) : RingModule k :=
  (sheafPointHomology K.as.as).obj (HomotopyCategory.mk v)

/-- The map of values along an edge of dg points. -/
abbrev sheafValueMap (K : StableHomotopy (isStableCategory_qcoh Y))
    {v v' : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} (E : SSet.Edge v v') :
    sheafValue K v ⟶ sheafValue K v' :=
  (sheafPointHomology K.as.as).map (HomotopyCategory.homMk E.toTruncated)

end SatakeTheory.CoarseFunctor

end
