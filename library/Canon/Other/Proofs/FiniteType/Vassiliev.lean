import Canon.Other.Proofs.FiniteType.SingularKnot
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Algebra.Module.Pi

/-!
# Vassiliev invariants of knots

Finite type invariants of knots, and the filtration of the module of knot invariants by order.
-/

noncomputable section

namespace Canon

variable {A : Type*} [AddCommGroup A]

/-- A knot invariant with values in an abelian group is a Vassiliev invariant of order at most
`n` if on every singular knot with more than `n` double points the alternating sum of its values
over the complete resolutions vanishes.

-/
def IsVassiliev (n : ℤ) (v : KnotType → A) : Prop :=
  ∀ S : SingularKnot, n < S.numDoublePoints → ∀ K : (S.doublePoints → ℤˣ) → KnotType,
    (∀ ε, S.IsResolution ε (K ε)) → S.resolutionSum K v = 0

/-- A knot invariant with values in an abelian group is of finite type, or a Vassiliev invariant,
if it has order at most `n` for some natural number `n`.
-/
def IsFiniteType (v : KnotType → A) : Prop := ∃ n : ℕ, IsVassiliev n v

/-- The module of Vassiliev invariants of order at most `n` with values in `R`.

-/
def vassilievInvariants (R : Type*) [CommRing R] (n : ℤ) : Submodule R (KnotType → R) where
  carrier := {v | IsVassiliev n v}
  add_mem' {v w} hv hw S hS K hK := by
    simp only [SingularKnot.resolutionSum, Pi.add_apply, smul_add, Finset.sum_add_distrib]
    rw [← SingularKnot.resolutionSum, ← SingularKnot.resolutionSum, hv S hS K hK, hw S hS K hK,
      add_zero]
  zero_mem' S _ K _ := by simp [SingularKnot.resolutionSum]
  smul_mem' c v hv S hS K hK := by
    simp only [SingularKnot.resolutionSum, Pi.smul_apply, smul_comm _ c, ← Finset.smul_sum]
    rw [← SingularKnot.resolutionSum, hv S hS K hK, smul_zero]

end Canon
