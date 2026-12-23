/-
Scalars that take the action of the weights away.
-/
import Canon.Lemmas.FurtherNotions.P1Number.Caps
import Canon.Lemmas.SpinTQFT.P1.FromWeights

/-!
# Scalars for theories with weights

Every surface with `p₁`-structure bounds, so an exchange invariant of closed manifolds gives scalars
for every logarithm `l`, and with them a spin theory whose weights act by the powers of `exp l`
becomes one on bordisms with `p₁`-structure.

## Main results

* `BordismB.P1Cobordism.exists_p1Scalars`: the scalars.
-/

namespace BordismB.P1Cobordism

/-- An exchange invariant of closed manifolds gives scalars for every logarithm. -/
theorem exists_p1Scalars {F : ∀ {M N : P1Surface}, P1Cobordism M N → ℝ}
    (hF : IsExchangeInvariant @F) (l : ℂ) : ∃ C : P1Scalars (Complex.exp l),
      ∀ X : P1Cobordism P1Surface.empty P1Surface.empty,
        C.c X emptyLagr emptyLagr = Complex.exp (l * F X) :=
  exists_p1Scalars_of_caps hF
    (fun _ => (FurtherNotions.P1.nonempty_p1Cobordism_of_isEmpty rfl).some)
    (fun _ => (FurtherNotions.P1.nonempty_p1Cobordism_to_isEmpty rfl).some) l

end BordismB.P1Cobordism
