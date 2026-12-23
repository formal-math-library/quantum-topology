import Canon.Lemmas.Port.Notions.Manifold.SingularHomology

/-!
# First cohomology with integer coefficients

The first integral cohomology group of a space is the group of homomorphisms from its first
singular homology group to the integers: by the universal coefficient theorem this is `H¹` for
every space, since the zeroth homology group is free.
-/

noncomputable section

namespace Port

/-- The first cohomology group `H¹(X; ℤ)` of a space: the homomorphisms from the first singular
homology group to `ℤ`, with pointwise addition.

-/
abbrev FirstCohomology (X : Type) [TopologicalSpace X] : Type :=
  singularHomology 1 X →+ ℤ

end Port
