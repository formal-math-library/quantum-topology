import Canon.Other.Proofs.FiniteType.Vassiliev

/-!
# n-equivalence of knots

Two knots are `n`-equivalent when Vassiliev invariants of order at most `n`, with values in any
abelian group, do not tell them apart.
-/

namespace Canon

/-- `n`-equivalence of knots, also called `Vₙ`-equivalence: no invariant of order at most `n`
with values in any abelian group tells the two knots apart.


-/
def IsNEquivalent (n : ℤ) (K K' : Knot) : Prop :=
  ∀ (A : Type) [AddCommGroup A] (v : KnotType → A), IsVassiliev n v → v K.type = v K'.type

end Canon
