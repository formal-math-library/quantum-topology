/-
The intersection pairing on twisted relative cocycles, as a pairing on a type.
-/
import Canon.Lemmas.TopologicalFour.InfiniteRank.Blanchfield.Linking
import Canon.Lemmas.TopologicalFour.LTwoSignature.StableSignature

/-!
# The twisted intersection pairing on cocycles

The intersection numbers of twisted relative `2`-cocycles, as a pairing in the sense of the
theory of stable signatures.

## Main definitions

* `FarTopology.Rho.cocyclePairing a z S`: the pairing on the relative cocycles of `(X, S)`.
-/

open AlgebraicTopology TopManifold TopManifold.IsEquivariantL2Signature

noncomputable section

namespace FarTopology.Rho

variable {X : Type} [TopologicalSpace X] {Γ : Type} [Group Γ]

/-- The intersection pairing of a chain on the twisted `2`-cocycles that vanish on a subset. -/
abbrev cocyclePairing (a : singularCochain X Γ 1) (z : singularChain X 4) (S : Set X)
    (x y : equivariantCocycles a S) : MonoidAlgebra ℂ Γ :=
  equivariantPairing a z x.1 y.1

end FarTopology.Rho
