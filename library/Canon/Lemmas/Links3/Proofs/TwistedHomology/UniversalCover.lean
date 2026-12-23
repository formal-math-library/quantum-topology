/-
The homology of a space with local coefficients through a universal covering space: the version of
the proofs and the official one.
-/
import Canon.Lemmas.Links3.Proofs.TwistedHomology.Map
import Canon.Published3.TwistedHomology.UniversalCover

/-!
# Homology with local coefficients through a universal covering space

The singular simplices of a simply connected covering space `E` of `X` are the simplices of `X` with
a path class to their first vertex.  The proofs and the official definition both read off from this
an isomorphism from the twisted homology of `E` to the homology of `X` with local coefficients, and
the two isomorphisms are equal.
-/

universe u

open AlgebraicTopology CategoryTheory

namespace Published3.Links

/-- The official isomorphism from the homology of a universal covering space with twisted
coefficients is the isomorphism `AlgebraicTopology.coveringTwistedHomologyIso` of the proofs. -/
theorem universalCoverHomologyIso_eq {k E G X : Type u} [CommRing k] [TopologicalSpace E]
    [TopologicalSpace X] [Group G] [MulAction G E] [ContinuousConstSMul G E]
    [SimplyConnectedSpace E] {p : E → X} (hp : IsQuotientCoveringMap p G) (e₀ : E)
    (A : Rep.{u} k (FundamentalGroup X (p e₀))) (n : ℕ) :
    Published3.universalCoverHomologyIso hp e₀ A n =
      AlgebraicTopology.coveringTwistedHomologyIso k hp e₀ A n :=
  Iso.ext (congrArg (HomologicalComplex.homologyMap · n) (twistedChainsMap_eq _ _ _))

end Published3.Links
