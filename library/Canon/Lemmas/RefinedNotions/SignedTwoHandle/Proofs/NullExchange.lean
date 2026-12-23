/-
Exchanges of the second handlebody for surgeries on null-homologous knots.
-/
import Canon.Lemmas.RefinedNotions.TurnedTwoHandle.Proofs.UpperExchange

/-!
# Exchanges of null-homologous circles

Two pairs of handlebodies have the same first handlebody, and some circles of the second one are
exchanged for dual ones.  When the knot of the exchange bounds a surface with its framing, each
winding that dies in the second handlebody of the first pair is a sum of one that dies in the first
handlebody and one that dies in the second handlebodies of both pairs.  Then the `Spin^c` structure
of each of the two closed manifolds determines that of the other one up to a multiple of the new
classes.

## Main definitions

* `RefinedNotions.IsNullExchange`: exchanges of null-homologous circles.

## Main results

* `RefinedNotions.IsNullExchange.move`: images under a diffeomorphism.
* `RefinedNotions.IsNullExchange.bend`: pairs with one more handle.
-/

open Canon FurtherProofs.FloerNaturality BasedSurface

namespace RefinedNotions

variable {F F' : BasedSurface}

/-- The pairs have the same first handlebody, and some circles of a complete system of the second
handlebody are exchanged for dual ones.  The windings that die in the second handlebody of the first
pair come from those that die in the common handlebody and those that die in both second ones. -/
structure IsNullExchange (P Q : BodyPair F) : Prop extends IsUpperExchange P Q where
  /-- The windings that die in the second handlebody of the first pair. -/
  windings_le : P.upper.windings ≤ P.lower.windings ⊔ (P.upper.windings ⊓ Q.upper.windings)

namespace IsNullExchange

/-- Diffeomorphisms carry null-homologous exchanges along. -/
theorem move (g : Diffeo F F') {P Q : BodyPair F} (h : IsNullExchange P Q) :
    IsNullExchange (BodyPair.move g P) (BodyPair.move g Q) where
  toIsUpperExchange := h.toIsUpperExchange.move g
  windings_le L hL := by
    obtain ⟨_, h₀, rfl⟩ := Body.mem_windings_map.1 hL
    obtain ⟨A, hA, B, hB, rfl⟩ := Submodule.mem_sup.1 (h.windings_le h₀)
    rw [LinearMap.add_comp]
    exact Submodule.add_mem_sup (Body.mem_windings_map.2 ⟨A, hA, rfl⟩)
      ⟨Body.mem_windings_map.2 ⟨B, hB.1, rfl⟩, Body.mem_windings_map.2 ⟨B, hB.2, rfl⟩⟩

/-- Null-homologous exchanges of the second handlebody with one more handle. -/
theorem bend (K : Cut F) (e : K.Dual) {P Q : BodyPair K.base} (h : IsNullExchange P Q) :
    IsNullExchange (BodyPair.bend K e P) (BodyPair.bend K e Q) where
  toIsUpperExchange := h.toIsUpperExchange.bend K e
  windings_le L hL := by
    obtain ⟨_, h₀, L₁, h₁, m, rfl⟩ := Cut.mem_windings_addDual.1 hL
    obtain ⟨A, hA, B, hB, rfl⟩ := Submodule.mem_sup.1 (h.windings_le h₀)
    obtain ⟨A₁, hA₁⟩ := Cut.exists_isWinding e hA
    obtain ⟨B₁, hB₁⟩ := Cut.exists_isWinding e hB.1
    have h0 := h₁.add (hA₁.add hB₁).neg
    rw [add_neg_cancel] at h0
    rw [add_neg_eq_zero.1 h0.eq_zero, add_assoc]
    exact Submodule.add_mem_sup
      (Cut.mem_windings_addCut.2 ⟨A, hA, hA₁.mono Set.subset_union_left⟩)
      ⟨Cut.mem_windings_addDual.2 ⟨B, hB.1, B₁, hB₁, m, rfl⟩,
        Cut.mem_windings_addDual.2 ⟨B, hB.2, B₁, hB₁, m, rfl⟩⟩

end IsNullExchange

end RefinedNotions
