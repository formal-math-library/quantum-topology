import Canon.Published3.HabiroRing.PoincareSphere

/-!
# The series of the Poincaré homology sphere

The series `HabiroRingB.poincareSphereSeries` in the Habiro ring, which the proofs use, is the
official series of the Poincaré homology sphere.
-/

namespace Published3.Links.PoincareSphere

/-- The series of the proofs is the official one. -/
theorem poincareSphereSeries_eq :
    HabiroRingB.poincareSphereSeries = Published3.poincareSphereSeries :=
  rfl

end Published3.Links.PoincareSphere
