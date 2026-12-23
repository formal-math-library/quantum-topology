import Canon.HigherCat.KMonoidal
import Canon.Lemmas.Supplements.HigherCat.EquivalenceCategory

/-!
# Strict monoids

## Main definition

* `Supplements.StrictMonoid n`: strict diagrams of spaces with `n` compatible multiplications.
-/

open CategoryTheory Opposite HigherCat

namespace Supplements

/-- The strict diagrams with `n` compatible multiplications, and their equivalences. -/
abbrev StrictMonoid (n : ℕ) : Type 1 :=
  EquivalenceCategory fun Y : NUpleSimplicialSpace.{0} n => IsKMonoidal n 0 Y

/-- The values of a strict monoid are Kan complexes. -/
theorem StrictMonoid.kanComplex {n : ℕ} (A : StrictMonoid n) (I) :
    SSet.KanComplex (((EquivalenceCategory.forget _).obj A).obj I) :=
  A.property.1.2.1 I.unop

end Supplements
