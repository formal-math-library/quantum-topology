import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Undotted

/-!
# Functors that forget no value

A functor on cobordisms without dots modulo S, T and 4Tu forgets no value if what it sends to zero
has value zero under Khovanov's TQFT. This is weaker than faithfulness: over rings where two is
not invertible some classes have value zero and are not zero.

## Main definitions

* `BarNatan.IsValueFaithful`.
-/

namespace Canon.BarNatan

open CategoryTheory Limits

/-- A functor forgets no value if the morphisms that it sends to zero have value zero. -/
class IsValueFaithful {k : Type*} [CommRing k] {C : Type*} [Category C] [HasZeroMorphisms C]
    (G : UndottedCob k 0 ⥤ C) : Prop where
  /-- A morphism sent to zero has value zero. -/
  localValue_eq_zero {X Y : UndottedCob k 0} (x : X ⟶ Y) (h : G.map x = 0) :
    localValue k X.smoothing Y.smoothing x.1 = 0

end Canon.BarNatan
