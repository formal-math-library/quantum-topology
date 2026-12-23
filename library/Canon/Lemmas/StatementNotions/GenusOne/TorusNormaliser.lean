/-
The normaliser of a torus.
-/
import Canon.Lemmas.StatementNotions.CommutingPairs.Points

/-!
# The normaliser of a torus

The complex points of an affine group that normalise the points of a torus.

## Main definitions

* `StatementNotions.GenusOne.torusNormaliser`
-/

noncomputable section

open AffineGroup StatementNotions.CommutingPairs

namespace StatementNotions.GenusOne

/-- The points of the normaliser of a torus. -/
def torusNormaliser {H : Type*} [CommRing H] [HopfAlgebra ℂ H] {Λ : Type*} [AddCommGroup Λ]
    (φ₀ : H →ₐc[ℂ] AddMonoidAlgebra ℂ Λ) : Subgroup (Points ℂ H ℂ) :=
  Subgroup.normalizer (torusPoints φ₀ :
    Points ℂ (AddMonoidAlgebra ℂ Λ) ℂ →* Points ℂ H ℂ).range

end StatementNotions.GenusOne

end
