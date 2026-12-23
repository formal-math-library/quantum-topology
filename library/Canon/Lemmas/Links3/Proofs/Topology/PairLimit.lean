import Canon.Lemmas.StatementNotions.CompactSupport.Supported
import Canon.Published3.Topology.RelativeCohomologyLimit

/-!
# Direct limits of the relative cohomology of pairs of subsets

The proofs about cohomology with compact supports have their own copy of the direct limit of the
groups `H^n(S p, T p)` for two decreasing families of subsets.  It is the official direct limit.

## Main results

* `Published3.Links.PairLimits.exists_limitPair_equiv`
-/

namespace Published3.Links.PairLimits

variable (R : Type) [CommRing R] {X : Type} [TopologicalSpace X] (A : Type) [AddCommGroup A]
  [Module R A] {P : Type} [Preorder P] {S T : P → Set X} (hS : Antitone S) (hT : Antitone T) (n : ℕ)

/-- **Direct limits of pairs**: `StatementNotions.limitPair` is isomorphic to the official direct
limit, and the isomorphism takes the image of a class of `(S p, T p)` to the image of this class. -/
theorem exists_limitPair_equiv [inst : DecidableEq P] :
    ∃ e : StatementNotions.limitPair R A hS hT n ≃ₗ[R] RelativeCohomology.pairLimit R A hS hT n,
      ∀ p c, e (Module.DirectLimit.of R P _ _ p c) =
        letI := Classical.decEq P
        Module.DirectLimit.of R P _ _ p c := by
  obtain rfl : inst = Classical.decEq P := Subsingleton.elim _ _
  exact ⟨LinearEquiv.refl R _, fun _ _ => rfl⟩

end Published3.Links.PairLimits
