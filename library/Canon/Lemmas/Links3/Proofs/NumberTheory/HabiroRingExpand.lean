import Canon.Lemmas.Links3.Proofs.NumberTheory.HabiroRingSeries
import Canon.Other.Proofs.Lemmas.QuantumInvariant.HabiroRing.SeriesValue
import Canon.Published3.HabiroRing.AdamsOperation

/-!
# The substitution of a power in the completion of `R[q]`

The substitution `f(q) ↦ f(q^m)` is the same endomorphism in both forms of the completion.
-/

namespace Published3.Links

/-- **The substitutions of `q^m` for `q` agree**, for every commutative ring `R` and every natural
number `m`. -/
theorem cyclotomicCompletionEquiv_expand (R : Type*) [CommRing R] (m : ℕ)
    (f : Canon.HabiroRing R) :
    cyclotomicCompletionEquiv R (Canon.HabiroRing.expand m f) =
      CyclotomicCompletion.expand R m (cyclotomicCompletionEquiv R f) :=
  rfl

end Published3.Links
