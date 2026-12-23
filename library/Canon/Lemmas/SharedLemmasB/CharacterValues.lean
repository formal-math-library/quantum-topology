import Canon.CharacterVariety.Character
import Canon.Skein.CharacterVariety.Trace

/-!
# The character of a representation as values of invariant functions

`CharacterVariety.character ρ` is the character of a representation `ρ` of a group in `SL₂(ℂ)`, a
function on the group.  `Skein.characterTrace` sends an element of the group to an invariant
function on all representations.  The character of `ρ` consists of the values of these functions
at `ρ`.

## Main results

* `SharedLemmasB.CharacterValues.lift_characterTrace`: the values at a representation.
-/

open Skein
open scoped MatrixGroups

namespace SharedLemmasB.CharacterValues

/-- **The two forms of the character agree.**  The value at a representation `ρ` of the invariant
function of an element `g` of the group is the value of the character of `ρ` at `g`. -/
theorem lift_characterTrace {G : Type*} [Group G] (ρ : G →* SL(2, ℂ)) (g : G) :
    SLRepRing.lift ρ (characterTrace ℂ 2 G g).1 = CharacterVariety.character ρ g := by
  change SLRepRing.lift ρ
    (∑ i, Ideal.Quotient.mk (slRepIdeal ℂ 2 G) (MvPolynomial.X (g, i, i))) = ∑ i, (ρ g).1 i i
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => MvPolynomial.aeval_X (R := ℂ)
    (fun y : G × Fin 2 × Fin 2 => (ρ y.1).1 y.2.1 y.2.2) (g, i, i)

end SharedLemmasB.CharacterValues
