/-
The two stated skein algebras of a marked surface.
-/
import Canon.Lemmas.Links5.Proofs.StatedBoundary.Algebra
import Canon.Lemmas.Links5.Proofs.StatedTangle.Reduced

/-!
# The two stated skein algebras of a marked surface

## Main definitions

* `Links5.markedSkeinEquiv`: the stated skein algebras of bands and of framed curves over the
  complement of the marked points are isomorphic.
-/

noncomputable section

open Set Skein
open scoped Manifold ContDiff

namespace Links5

variable {S : Canon.MarkedSurface} {R : Type*} [CommRing R] {r : Rˣ}

variable (S r) in
/-- The stated skein algebra of bands of a marked surface is that of framed curves. -/
def markedSkeinEquiv : Skein.StatedSkein (puncturedOrientation S) R r ≃ₐ[R]
    Canon.Skein.StatedSkeinAlgebra S.puncturedOrientation r :=
  statedSkeinAlgEquiv (puncturedOrientation S) r

/-- The class of a tangle of bands goes to that of the framed curves along it. -/
theorem markedSkeinEquiv_mk {α : Canon.Skein.StatedTangle S.punctured}
    {T : StatedSurfaceTangle (𝓡∂ 2) S.punctured} (hT : Thickens α T) :
    markedSkeinEquiv S r (Skein.StatedSkein.mk _ R r T) =
      Canon.Skein.StatedSkeinAlgebra.mk S.puncturedOrientation r α :=
  statedSkeinAlgEquiv_mk (o := puncturedOrientation S) hT

/-- The class of a tangle of bands goes to the corresponding class of framed curves. -/
theorem markedSkeinEquiv_mk_eq (T : StatedSurfaceTangle (𝓡∂ 2) S.punctured) :
    markedSkeinEquiv S r (Skein.StatedSkein.mk _ R r T) = Ideal.Quotient.mk _
      (MonoidAlgebra.single (tangleClassEquiv (puncturedOrientation S) (Quot.mk _ T)) 1) :=
  congrArg (Ideal.Quotient.mk _) (MonoidAlgebra.domCongr_single (R := R)
    (tangleClassEquiv (puncturedOrientation S)) (Quot.mk _ T) (1 : R))

end Links5
