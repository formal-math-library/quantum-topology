import Canon.Other.Proofs.Lemmas.DiagramAlgebra.VertexModel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The transfer operators of the Kauffman bracket

The vertex model of the Kauffman bracket in two letters: each crossing is `A` times the identity
plus `A⁻¹` times a cup-cap, or the other way round. It obeys the moves of regular isotopy.
-/

noncomputable section

namespace Canon.BracketTransfer

universe u

variable {R : Type u} [CommRing R]

/-- The value of a minimum on two letters. -/
def cupWeight (A : Rˣ) : Bool → Bool → R
  | true, false => A
  | false, true => -↑A⁻¹
  | _, _ => 0

/-- The value of a maximum on two letters. -/
def capWeight (A : Rˣ) : Bool → Bool → R
  | true, false => -A
  | false, true => ↑A⁻¹
  | _, _ => 0

/-- The vertex model of the Kauffman bracket. -/
def model (A : Rˣ) : VertexModel R Bool where
  cup := cupWeight A
  cap :=
    { toFun f := capWeight A true false * f true false + capWeight A false true * f false true
      map_add' f g := by simp; ring
      map_smul' c f := by simp; ring }
  cross o :=
    { toFun f p q :=
        let u : Rˣ := if o then A else A⁻¹
        (u : R) * f p q + ↑u⁻¹ * (cupWeight A p q *
          (capWeight A true false * f true false + capWeight A false true * f false true))
      map_add' f g := by funext p q; simp; ring
      map_smul' c f := by funext p q; simp; ring }

theorem isRegular (A : Rˣ) : (model A).IsRegular := by
  have h1 := A.mul_inv
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro g x
    cases x <;> simp [model, cupWeight, capWeight]
  · intro g x
    cases x <;> simp [model, cupWeight, capWeight]
  · intro o f
    funext p q
    cases o <;> cases p <;> cases q <;> simp [model, cupWeight, capWeight] <;> grind
  · intro o g p q s
    cases o <;> cases p <;> cases q <;> cases s <;> simp [model, cupWeight, capWeight] <;> grind
  · intro o f x
    cases o <;> cases x <;> simp [model, cupWeight, capWeight] <;> grind
  · intro f p q s
    cases p <;> cases q <;> cases s <;> simp [model, cupWeight, capWeight] <;> grind
  · intro o g x
    cases o <;> cases x <;> simp [model, cupWeight, capWeight] <;> grind

end Canon.BracketTransfer
