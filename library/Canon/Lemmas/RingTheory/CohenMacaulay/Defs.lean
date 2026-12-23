/-
Cohen-Macaulay local rings: the definition through regular sequences.
-/
import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.RingTheory.Noetherian.Defs
import Mathlib.RingTheory.Regular.RegularSequence

/-!
# Cohen-Macaulay local rings

A Noetherian local ring is *Cohen-Macaulay* when it has a regular sequence of non-units whose
length is its Krull dimension.

## Main definitions

* `IsCohenMacaulayLocalRing R`
-/

open RingTheory.Sequence

/-- A Noetherian local ring with a regular sequence of non-units of length its Krull
dimension. -/
def IsCohenMacaulayLocalRing (R : Type*) [CommRing R] : Prop :=
  IsLocalRing R ∧ IsNoetherianRing R ∧ ∃ rs : List R, IsRegular R rs ∧ (∀ r ∈ rs, ¬ IsUnit r) ∧
    ((rs.length : ℕ) : WithBot ℕ∞) = ringKrullDim R

/-- A Cohen-Macaulay local ring is local. -/
theorem IsCohenMacaulayLocalRing.isLocalRing {R : Type*} [CommRing R]
    (h : IsCohenMacaulayLocalRing R) : IsLocalRing R :=
  h.1

/-- A Cohen-Macaulay local ring is Noetherian. -/
theorem IsCohenMacaulayLocalRing.isNoetherianRing {R : Type*} [CommRing R]
    (h : IsCohenMacaulayLocalRing R) : IsNoetherianRing R :=
  h.2.1
