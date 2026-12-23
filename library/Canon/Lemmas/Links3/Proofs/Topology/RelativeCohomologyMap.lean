import Canon.Lemmas.StatementNotions.CompactSupport.Supported
import Canon.Published3.Topology.RelativeCohomologyMap

/-!
# Restrictions in relative cohomology

The restrictions between the relative cohomology groups of subsets of a space, of which the
cohomology with compact support is a limit, are the official ones.

* `Published3.Links.RelativeCohomologyMap.restrictAbs_eq`: the map `H^n(X, S) → H^n(X, S')`.
* `Published3.Links.RelativeCohomologyMap.restrictPair_eq`: the map `H^n(S, T) → H^n(S', T')`.
-/

namespace Published3.Links.RelativeCohomologyMap

variable (R : Type) [CommRing R] (A : Type) [AddCommGroup A] [Module R A] {X : Type}
  [TopologicalSpace X] (n : ℕ)

/-- **Restriction to a smaller subset.**  The map `H^n(X, S) → H^n(X, S')` for `S' ⊆ S` is the
official one. -/
theorem restrictAbs_eq {S S' : Set X} (h : S' ⊆ S) :
    StatementNotions.restrictAbs R A n h = RelativeCohomology.restrictSubset R A n h :=
  rfl

/-- **Restriction to a smaller pair.**  The map `H^n(S, T) → H^n(S', T')` for `S' ⊆ S` and `T' ⊆ T`
is the official one. -/
theorem restrictPair_eq {S S' T T' : Set X} (hS : S' ⊆ S) (hT : T' ⊆ T) :
    StatementNotions.restrictPair R A n hS hT = RelativeCohomology.restrict R A n hS hT :=
  rfl

end Published3.Links.RelativeCohomologyMap
