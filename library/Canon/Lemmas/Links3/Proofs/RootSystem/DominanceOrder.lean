/-
The order of the weights of a root datum is the dominance order.
-/
import Canon.Other.Proofs.Lemmas.QuantumGroup.LoweredSpan
import Canon.Published3.RootSystem.DominanceOrder

/-!
# The order of the weights of a root datum

The proofs about weight representations compare weights by `Canon.WeightRepresentation.Above`, which
adds combinations of the simple roots with integer coefficients that are not negative.  This is the
official dominance order `Published3.DominanceLT`.

## Main results

* `Published3.Links.DominanceOrder.above_iff`.
-/

namespace Published3.Links.DominanceOrder

open Canon

variable {I X : Type*} [AddCommGroup X] {D : CartanDatum I} {R : RootDatum D X}

/-- The element of the root lattice with given natural coefficients. -/
theorem rootHom_mapRange (c : I →₀ ℕ) : R.rootHom (c.mapRange ((↑) : ℕ → ℤ) rfl) =
    c.sum fun i n => n • R.root i := by
  rw [RootDatum.rootHom, Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index (by simp)]
  simp

/-- **A weight lies above another one exactly when it is greater in the dominance order.** -/
theorem above_iff {μ ν : X} : WeightRepresentation.Above R μ ν ↔ DominanceLT R.root μ ν := by
  constructor
  · rintro ⟨η, h0, hne, rfl⟩
    have e : (η.mapRange Int.toNat rfl).mapRange ((↑) : ℕ → ℤ) rfl = η :=
      Finsupp.ext fun i => by simpa using h0 i
    exact ⟨η.mapRange Int.toNat rfl, fun h => hne (by rw [← e, h, Finsupp.mapRange_zero]),
      by rw [← rootHom_mapRange, e]⟩
  · rintro ⟨c, hne, rfl⟩
    exact ⟨c.mapRange ((↑) : ℕ → ℤ) rfl, fun i => by simp, fun h => hne (Finsupp.ext fun i => by
      simpa using DFunLike.congr_fun h i), by rw [rootHom_mapRange]⟩

end Published3.Links.DominanceOrder
