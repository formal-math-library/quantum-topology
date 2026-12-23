import Canon.Lemmas.StatementNotions.CompactSupport.Supported
import Canon.Published3.Topology.RelativeCohomologyLimit

/-!
# The limit of the exact sequences of triples

The proof that the cohomology with compact supports satisfies inclusion and exclusion uses the limit
of the exact sequences of the triples `T p ⊆ S p ⊆ X`.  Its three maps are the official ones.  The
proofs take any decidable equality on the index set; all of these are equal to the classical one.

## Main results

* `limitInclusion_eq`, `limitRestriction_eq`, `limitConnecting_eq`.
-/

namespace Published3.Links.CohomologyLimit

variable (R : Type) [CommRing R] {X : Type} [TopologicalSpace X] (A : Type) [AddCommGroup A]
  [Module R A] {P : Type} [Preorder P] {S T : P → Set X}

open Classical in
/-- **The first map.** -/
theorem limitInclusion_eq (hS : Antitone S) (hT : Antitone T) (hTS : ∀ p, T p ⊆ S p) (n : ℕ) :
    StatementNotions.limitInclusion R A hS hT hTS n =
      RelativeCohomology.limitInclusion hS hT hTS n :=
  rfl

open Classical in
/-- **The second map.** -/
theorem limitRestriction_eq (hS : Antitone S) (hT : Antitone T) (n : ℕ) :
    StatementNotions.limitRestriction R A hS hT n = RelativeCohomology.limitRestriction hS hT n :=
  rfl

open Classical in
/-- **The connecting map.** -/
theorem limitConnecting_eq (hS : Antitone S) (hT : Antitone T) (n : ℕ) :
    StatementNotions.limitConnecting R A hS hT n = RelativeCohomology.limitConnecting hS hT n :=
  rfl

end Published3.Links.CohomologyLimit
