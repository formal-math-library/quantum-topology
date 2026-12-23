import Canon.Other.Proofs.QuantumGroup.CoordinateSL2
import Canon.RingTheory.HopfAlgebra.QuantumSLTwo

/-!
# The relations of the quantum coordinate algebra of `SL(2)`

The proofs read the defining relations of the quantum coordinate algebra at four elements of any
algebra, the official relations are between elements of the free algebra on the matrix entries.
Those of the proofs are the official ones with the four elements substituted for the entries.

## Main results

* `Published3.Links.QuantumSLTwo.rel_iff`: the relations at four elements of an algebra.
* `Published3.Links.QuantumSLTwo.rel_eq`: the relations on the free generators.
-/

universe u v

namespace Published3.Links.QuantumSLTwo

variable {k : Type u} [CommRing k] (q : kˣ)

/-- The relations of the proofs at `a`, `b`, `c`, `d` are the official relations with `a`, `b`, `c`,
`d` substituted for the matrix entries. -/
theorem rel_iff {A : Type v} [Ring A] [Algebra k A] (a b c d x y : A) :
    Canon.CoordinateSL2.Rel q a b c d x y ↔ ∃ r s, QuantumSLTwo.Rel k q r s ∧
      FreeAlgebra.lift k (fun e => !![a, b; c, d] e.1 e.2) r = x ∧
        FreeAlgebra.lift k (fun e => !![a, b; c, d] e.1 e.2) s = y := by
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩)
    exacts [⟨_, _, .ca, by simp⟩, ⟨_, _, .db, by simp⟩, ⟨_, _, .ba, by simp⟩, ⟨_, _, .dc, by simp⟩,
      ⟨_, _, .cb, by simp⟩, ⟨_, _, .ad, by simp⟩, ⟨_, _, .da, by simp⟩]
  · rintro ⟨_, _, ⟨⟩, rfl, rfl⟩ <;> simp [Canon.CoordinateSL2.Rel]

/-- On the free generators the two relations are the same. -/
theorem rel_eq : Canon.CoordinateSL2.freeRel q = QuantumSLTwo.Rel k q := by
  ext x y
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩)
    exacts [.ca, .db, .ba, .dc, .cb, .ad, .da]
  · rintro ⟨⟩ <;> simp [Canon.CoordinateSL2.freeRel, Canon.CoordinateSL2.Rel]

end Published3.Links.QuantumSLTwo
