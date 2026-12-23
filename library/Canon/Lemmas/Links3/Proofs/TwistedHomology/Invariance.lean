import Canon.Lemmas.Links3.Proofs.TwistedHomology.Map
import Canon.Published3.TwistedHomology.Invariance

/-!
# Invariance of the homology with local coefficients

The proofs and the official definitions each have the isomorphism of the homology with local
coefficients for a path between two base points, and the one for a homeomorphism. They are equal.

## Main results

* `Published3.Links.TwistedInvariance.basePointHomologyIso_eq`
* `Published3.Links.TwistedInvariance.homeomorphHomologyIso_eq`
-/

universe u

open CategoryTheory AlgebraicTopology

namespace Published3.Links.TwistedInvariance

variable {k X Y : Type u} [CommRing k] [TopologicalSpace X] [TopologicalSpace Y]

/-- **The isomorphisms for a path between two base points agree.** -/
theorem basePointHomologyIso_eq {x₀ x₁ : X} (γ : Path x₀ x₁)
    (A : Rep.{u} k (FundamentalGroup X x₁)) (n : ℕ) :
    basePointTwistedHomologyIso k γ A n = basePointHomologyIso γ A n :=
  Iso.ext (congrArg (HomologicalComplex.homologyMap · n) (twistedChainsMap_eq _ _ _).symm)

/-- **The isomorphisms for a homeomorphism agree.** -/
theorem homeomorphHomologyIso_eq (h : X ≃ₜ Y) (x₀ : X)
    (A : Rep.{u} k (FundamentalGroup Y (h x₀))) (n : ℕ) :
    homeomorphTwistedHomologyIso k h x₀ A n = homeomorphHomologyIso h x₀ A n :=
  Iso.ext (congrArg (HomologicalComplex.homologyMap · n) (twistedChainsMap_eq _ _ _).symm)

end Published3.Links.TwistedInvariance
