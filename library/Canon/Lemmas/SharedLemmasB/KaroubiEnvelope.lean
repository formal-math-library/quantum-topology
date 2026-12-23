import Canon.CategoryTheory.Idempotents.KaroubiEnvelope
import Canon.TensorCat.IdempotentCompletion.Basic

/-!
# The idempotent completion is the Karoubi envelope

The Karoubi envelope of a category has the idempotents as objects.  The idempotent completion of a
linear monoidal category is this category, with the linear and the monoidal structure of the given
one.

## Main results

* `SharedLemmasB.karoubiEnvelope_eq`: the two categories are the same.
-/

universe w v u

open CategoryTheory

namespace SharedLemmasB

variable {k : Type w} [Field k] (C : LinearMonoidalCat.{w, v, u} k)

/-- **The idempotent completion of a linear monoidal category is its Karoubi envelope.** -/
theorem karoubiEnvelope_eq : KaroubiEnvelope C = Cat.of (TensorCat.idempotentCompletion C) := rfl

/-- An object of the Karoubi envelope is the object of the idempotent completion that is given by
its idempotent. -/
theorem karoubiEnvelope_mk (P : KaroubiEnvelope C) :
    P = TensorCat.idempotentCompletion.mk P.X P.p P.idem := rfl

end SharedLemmasB
