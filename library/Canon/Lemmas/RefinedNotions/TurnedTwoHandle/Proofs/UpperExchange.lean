/-
Pairs of handlebodies of which the second ones differ by an exchange of circles.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Surgeries.Proofs.BodySurgeries

/-!
# Exchanges of the second handlebody

Two pairs of handlebodies have the same first handlebody, and some circles of a complete system of
the second handlebody are exchanged for dual ones.  The closed manifolds of the two pairs are joined
by two-handles, and nothing is asked of the structures with which the pairs are labelled.

## Main definitions

* `RefinedNotions.IsUpperExchange`: exchanges of the second handlebody of a pair.

## Main results

* `RefinedNotions.IsUpperExchange.move`: images under a diffeomorphism.
* `RefinedNotions.IsUpperExchange.bend`: pairs with one more handle.
-/

open Canon FurtherProofs.FloerNaturality BasedSurface
open scoped Manifold ContDiff

namespace RefinedNotions

variable {F F' : BasedSurface}

/-- The pairs have the same first handlebody, and some circles of a complete system of the second
handlebody are exchanged for dual ones. -/
structure IsUpperExchange (P Q : BodyPair F) : Prop where
  lower_eq : Q.lower = P.lower
  exists_system : ∃ (g : ℕ) (b b' : Fin g → SimpleClosedCurve (𝓡 2) F),
    IsExchangeSystem (⊤ : Body F) P.upper Q.upper b b'

namespace IsUpperExchange

/-- Diffeomorphisms carry exchanges of the second handlebody along. -/
theorem move (g : Diffeo F F') {P Q : BodyPair F} (h : IsUpperExchange P Q) :
    IsUpperExchange (BodyPair.move g P) (BodyPair.move g Q) where
  lower_eq := congrArg (Subgroup.map g.loops) h.lower_eq
  exists_system :=
    let ⟨n, _, _, hb⟩ := h.exists_system
    ⟨n, _, _, (hb.map inferInstance g).mono le_top⟩

/-- Exchanges of the second handlebody with one more handle. -/
theorem bend (K : Cut F) (e : K.Dual) {P Q : BodyPair K.base} (h : IsUpperExchange P Q) :
    IsUpperExchange (BodyPair.bend K e P) (BodyPair.bend K e Q) where
  lower_eq := congrArg K.addCut h.lower_eq
  exists_system :=
    let ⟨_, _, _, hb⟩ := h.exists_system
    let ⟨c, c', hc⟩ := (hb.exists_handle inferInstance e).2.1
    ⟨_, c, c', hc.mono le_top⟩

end IsUpperExchange

end RefinedNotions
