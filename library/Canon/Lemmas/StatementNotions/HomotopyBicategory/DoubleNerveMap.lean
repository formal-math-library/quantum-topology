/-
The map of double nerves of a monotone homomorphism.
-/
import Canon.Lemmas.CobordismLurie.HomotopyBicategory.DoubleNerve

/-!
# Maps of double nerves

A monotone homomorphism of preordered commutative monoids induces a map of their double nerves.

## Main definitions

* `StatementNotions.doubleNerveMap h hh`: the map of double nerves.
-/

universe u

open CategoryTheory HigherCat CobordismLurie Opposite

namespace StatementNotions

/-- The map of double nerves of a monotone homomorphism. -/
def doubleNerveMap {M N : Type u} [CommMonoid M] [Preorder M] [CommMonoid N] [Preorder N]
    (h : M →* N) (hh : Monotone h) : doubleNerveSpace M ⟶ doubleNerveSpace N :=
  Functor.whiskerRight (G := monoidNerveSet M) (H := monoidNerveSet N)
    { app := fun k => ↾fun c : Fin ((k.unop 1).len + 1) →o MonoidChain M (k.unop 0).len =>
        (MonoidChain.mapHom h hh (k.unop 0).len).comp c
      naturality := fun _ _ _ => rfl } discrete

end StatementNotions
