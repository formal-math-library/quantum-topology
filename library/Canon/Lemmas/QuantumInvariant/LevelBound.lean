/-
A strong Kirby level of small order for every simple Lie algebra.
-/
import Canon.Lemmas.QuantumInvariant.LevelOneSimple
import Canon.Lemmas.Tilting.Modular.RootOfUnity

/-!
# The bound on the order of a level

Habiro and Lê determine when `Ω(ζ)` is a strong Kirby colour for the roots of unity `ζ` at which the
order of `ζ ^ (2 D)` is greater than `d (h^∨ - 1)`, where `D` is the determinant of the Cartan
matrix, `d` the lacing number and `h^∨` the dual Coxeter number.  It is one for other `ζ` too.

## Main results

* `WRT.Lie.exists_isStrongKirbyLevel_orderOf_le`
-/

namespace WRT.Lie

variable {I : Type*} [Fintype I] [DecidableEq I] {C : QuantumGroup.CartanDatum I}

/-- **A strong Kirby colour does not bound the order of the level.**  For every simple Lie algebra
there is a `ζ`, namely `1`, at which `Ω(ζ)` is a strong Kirby colour and `ζ ^ (2 D)` has an order of
at most `d (h^∨ - 1)`. -/
theorem exists_isStrongKirbyLevel_orderOf_le (hC : C.IsSimple) :
    ∃ ζ : ℂ, IsStrongKirbyLevel C ζ ∧
      orderOf (ζ ^ (2 * C.index)) ≤ C.lacingNumber * (C.dualCoxeterNumber - 1) := by
  refine ⟨1, isStrongKirbyLevel_one_of_isSimple C hC, ?_⟩
  rw [one_zpow, orderOf_one]
  exact Nat.mul_pos hC.lacingNumber_pos (Nat.sub_pos_of_lt hC.two_le_dualCoxeterNumber)

end WRT.Lie
