/-
The value of a quantum trace on a vertical arc across a glued edge.
-/
import Canon.QuantumTrace.Trace

/-!
# The value of a quantum trace on an arc across an edge

For a quantum trace in the sense of Bonahon and Wong, the Elementary Cases give the value of the
trace on a vertical arc around a corner of a face (`Skein.IsQuantumTrace.cornerValue`).  A
vertical arc which crosses once an edge glued from two sides is cut by that edge into two such
arcs, and the State Sum Property then gives its value as a sum over the states of the crossing
point.  This file writes that sum in the Chekhov–Fock algebra of the triangulation.

## Main definitions

* `Skein.IsQuantumTrace.crossValue`: the element of the Chekhov–Fock algebra that the State Sum
  Property and the Elementary Cases attach to a vertical arc which crosses once an edge glued
  from two sides.

## Main statements

* `Skein.IsQuantumTrace.crossValue_eq_add`: the value as the sum of its two terms.
* `Skein.IsQuantumTrace.cornerValue_eq_ite`: the corner value with any decision procedure for
  the equality of edges.
-/

noncomputable section

namespace Skein

namespace IsQuantumTrace

open ChekhovFock

variable {F E : Type*} [Fintype F] {R : Type*} [CommRing R] (w : Rˣ) (side : F → Fin 3 → E)

open Classical in
/-- The element of the Chekhov–Fock algebra that the State Sum Property and the Elementary Cases
attach to a vertical arc which crosses once the edge of the side `l₁` of the face `g₁`, glued to
the side `l₂` of the face `g₂`: the arc runs from the side `l₁ + 1` (`κ₁ = true`) or `l₁ + 2`
(`κ₁ = false`) of `g₁`, where its state is `ε₁`, to the side `l₂ + 1` (`κ₂ = true`) or `l₂ + 2`
(`κ₂ = false`) of `g₂`, where its state is `ε₂`.  It is the sum over the states `μ` of the
crossing point for which neither piece of the arc has the value `0` in the Elementary Cases, of
the Weyl ordered monomials with the exponents `ε₁`, `μ`, `ε₂` at the three edges. -/
def crossValue (g₁ : F) (l₁ : Fin 3) (κ₁ : Bool) (g₂ : F) (l₂ : Fin 3) (κ₂ : Bool)
    (ε₁ ε₂ : ℤˣ) : ChekhovFock R w side :=
  ∑ μ : ℤˣ,
    if (if κ₁ then ε₁ = -1 ∧ μ = 1 else μ = -1 ∧ ε₁ = 1) ∨
        (if κ₂ then ε₂ = -1 ∧ μ = 1 else μ = -1 ∧ ε₂ = 1) then 0
    else ChekhovFock.monomial w side
      (Pi.single (side g₁ (if κ₁ then l₁ + 1 else l₁ + 2)) (ε₁ : ℤ) +
        Pi.single (side g₁ l₁) (μ : ℤ) +
        Pi.single (side g₂ (if κ₂ then l₂ + 1 else l₂ + 2)) (ε₂ : ℤ))

variable [DecidableEq E]

/-- The corner value of the Elementary Cases, written with any decision procedure for the
equality of edges. -/
theorem cornerValue_eq_ite (f : F) (k : Fin 3) (ε₁ ε₂ : ℤˣ) :
    cornerValue w side f k ε₁ ε₂ = if ε₁ = -1 ∧ ε₂ = 1 then (0 : ChekhovFock R w side)
      else ChekhovFock.monomial w side
        (Pi.single (side f (k + 1)) (ε₁ : ℤ) + Pi.single (side f k) (ε₂ : ℤ)) := by
  unfold cornerValue
  congr!

/-- The value of an arc across an edge, as the sum of its two terms. -/
theorem crossValue_eq_add (g₁ : F) (l₁ : Fin 3) (κ₁ : Bool) (g₂ : F) (l₂ : Fin 3) (κ₂ : Bool)
    (ε₁ ε₂ : ℤˣ) :
    crossValue w side g₁ l₁ κ₁ g₂ l₂ κ₂ ε₁ ε₂ =
      (if (if κ₁ then ε₁ = -1 ∧ (1 : ℤˣ) = 1 else (1 : ℤˣ) = -1 ∧ ε₁ = 1) ∨
          (if κ₂ then ε₂ = -1 ∧ (1 : ℤˣ) = 1 else (1 : ℤˣ) = -1 ∧ ε₂ = 1) then 0
        else ChekhovFock.monomial w side
          (Pi.single (side g₁ (if κ₁ then l₁ + 1 else l₁ + 2)) (ε₁ : ℤ) +
            Pi.single (side g₁ l₁) 1 +
            Pi.single (side g₂ (if κ₂ then l₂ + 1 else l₂ + 2)) (ε₂ : ℤ))) +
      (if (if κ₁ then ε₁ = -1 ∧ (-1 : ℤˣ) = 1 else (-1 : ℤˣ) = -1 ∧ ε₁ = 1) ∨
          (if κ₂ then ε₂ = -1 ∧ (-1 : ℤˣ) = 1 else (-1 : ℤˣ) = -1 ∧ ε₂ = 1) then 0
        else ChekhovFock.monomial w side
          (Pi.single (side g₁ (if κ₁ then l₁ + 1 else l₁ + 2)) (ε₁ : ℤ) +
            Pi.single (side g₁ l₁) (-1) +
            Pi.single (side g₂ (if κ₂ then l₂ + 1 else l₂ + 2)) (ε₂ : ℤ))) := by
  unfold crossValue
  rw [UnitsInt.univ, Finset.sum_pair (by decide)]
  congr!

end IsQuantumTrace

end Skein
