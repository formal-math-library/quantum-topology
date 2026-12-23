import Canon.Lemmas.Checks.GoodLaurentPolynomial
import Canon.Skein.Cluster.FockGoncharov.Scheme

/-!
# The ring of good Laurent polynomials in its three places

For a positive space given by a coordinate groupoid the ring `PositiveSpace.goodLaurent`, over
which the scheme of the space lies, is the ring `PositiveSpace.universallyLaurentInt`; and both
are the ring `FockGoncharov.goodLaurent` of the atlas of the space, its charts being read in the
field of rational functions of one torus.
-/

universe u

namespace SharedLemmasB.GoodLaurentScheme

open AlgebraicGeometry

variable (X : PositiveSpace.{u}) (α : X.G)

/-- The two rings of good Laurent polynomials of a positive space are equal. -/
theorem goodLaurent_eq_universallyLaurentInt : X.goodLaurent α = X.universallyLaurentInt α :=
  rfl

/-- The good Laurent polynomials of a positive space are those of the atlas of its charts, for
any coordinates on its tori. -/
theorem goodLaurent_eq_goodLaurent {E : Type*} (b : ∀ β : X.G, Module.Basis E ℤ (X.ψ.obj β).Λ) :
    X.goodLaurent α = FockGoncharov.goodLaurent (Checks.chartCoordinates X b α) :=
  (Checks.goodLaurent_chartCoordinates X b α).symm

end SharedLemmasB.GoodLaurentScheme
