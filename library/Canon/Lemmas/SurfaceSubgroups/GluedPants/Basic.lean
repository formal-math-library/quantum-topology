import Canon.Lemmas.SurfaceSubgroups.GoodPants.Frame

/-!
# Glued pants in a subgroup of `SL(2, ℂ)`

The data that the construction of surface subgroups hands from counting to geometry. A slot is a
cuff of a pair of pants, with its frame at the foot of the seam to the next cuff of the same
pants: the first direction follows the cuff, the normal points along the seam. The rotation goes
to the next cuff, the pairing to the slot glued along the same geodesic.

The group is one of isometries, given by all its matrices: crossing a cuff and coming back is the
matrix `-1`.

## Main definitions

* `SurfaceSubgroups.seam`: the seam of a triple of complex half lengths.
* `SurfaceSubgroups.GluedPants`: slots, frames, complex half lengths and shears, with the
  relations modulo the group.
* `SurfaceSubgroups.GluedPants.IsGood`: half lengths within `ε` of `R` and shears within `ε / R`
  of one.

## Main results

* `SurfaceSubgroups.GluedPants.neg_one_mem`: the group contains `-1`.
-/

open scoped MatrixGroups
open Matrix

noncomputable section

namespace SurfaceSubgroups

open Hyperbolic.GoodPants (axisShift coe_axisShift coe_flip seamShift seamLength)

/-- The complex length of the seam between the cuffs of half lengths `l₁` and `l₂` in pants whose
third half length is `l₃`. -/
def seam (l₁ l₂ l₃ : ℂ) : ℂ :=
  seamLength (2 * Complex.cosh l₁) (2 * Complex.cosh l₂) (2 * Complex.cosh l₃)

/-- A shift along an axis followed by the flip squares to the central element. -/
theorem axisShift_flip_sq (z : ℂ) :
    axisShift z * Hyperbolic.GoodPants.flip * (axisShift z * Hyperbolic.GoodPants.flip) = -1 := by
  have h : Complex.exp (z / 2) * Complex.exp (-(z / 2)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [coe_axisShift, coe_flip, Matrix.mul_apply, h, mul_comm]

/-- Pants glued along their cuffs, realised by frames in `SL(2, ℂ)` modulo the subgroup `Γ`: all
the matrices of a group of isometries.  A subgroup without `-1` has only the empty gluing
(`GluedPants.neg_one_mem`). -/
structure GluedPants (Γ : Subgroup SL(2, ℂ)) where
  /-- The cuffs of the pants, each with the foot of its seam to the next cuff. -/
  Slot : Type
  [finite : Finite Slot]
  /-- The next cuff of the same pants. -/
  rot : Equiv.Perm Slot
  /-- The cuff glued to a cuff. -/
  pair : Equiv.Perm Slot
  /-- The pants have three cuffs. -/
  rot_rot_rot : ∀ s, rot (rot (rot s)) = s
  /-- The rotation fixes no slot. -/
  rot_ne : ∀ s, rot s ≠ s
  /-- The pairing is an involution. -/
  pair_pair : ∀ s, pair (pair s) = s
  /-- No cuff is glued to itself. -/
  pair_ne : ∀ s, pair s ≠ s
  /-- The complex half length of the cuff. -/
  halfLength : Slot → ℂ
  /-- The shear along the cuff to the foot on the other side. -/
  shear : Slot → ℂ
  /-- Glued cuffs have one half length. -/
  halfLength_pair : ∀ s, halfLength (pair s) = halfLength s
  /-- The shear does not depend on the side. -/
  shear_pair : ∀ s, shear (pair s) = shear s
  /-- The frame at the foot. -/
  frame : Slot → SL(2, ℂ)
  /-- A cuff is a closed geodesic: its translation belongs to the group. -/
  cuff_mem : ∀ s, frame s * axisShift (2 * halfLength s) * (frame s)⁻¹ ∈ Γ
  /-- The frame of the next cuff, reached along the seam and half of that cuff. -/
  rot_mem : ∀ s, frame (rot s) *
    (frame s *
      seamShift (seam (halfLength s) (halfLength (rot s)) (halfLength (rot (rot s)))) *
      Hyperbolic.GoodPants.flip * axisShift (halfLength (rot s)))⁻¹ ∈ Γ
  /-- The frame across the cuff, moved by the shear and reversed. -/
  pair_mem : ∀ s,
    frame (pair s) * (frame s * axisShift (shear s) * Hyperbolic.GoodPants.flip)⁻¹ ∈ Γ

namespace GluedPants

variable {Γ : Subgroup SL(2, ℂ)}

instance (S : GluedPants Γ) : Finite S.Slot := S.finite

/-- Crossing a cuff and coming back gives `-1`, which is therefore in the group. -/
theorem neg_one_mem (S : GluedPants Γ) (s : S.Slot) : -1 ∈ Γ := by
  have h := Γ.inv_mem (Γ.mul_mem (S.pair_mem (S.pair s)) (S.pair_mem s))
  rw [S.pair_pair, S.shear_pair, mul_assoc (S.frame _), mul_assoc (S.frame _)] at h
  rw [show (-1 : SL(2, ℂ)) = S.frame s * -1 * (S.frame s)⁻¹ by simp,
    ← axisShift_flip_sq (S.shear s)]
  convert h using 1
  group

/-- Good glued pants: half lengths within `ε` of `R` and shears within `ε / R` of one. -/
structure IsGood (S : GluedPants Γ) (R ε : ℝ) : Prop where
  /-- The half lengths are within `ε` of `R`. -/
  norm_halfLength_sub_le : ∀ s, ‖S.halfLength s - R‖ ≤ ε
  /-- The shears are within `ε / R` of one, in the real and in the turning part. -/
  norm_shear_sub_one_le : ∀ s, ‖S.shear s - 1‖ ≤ ε / R

end GluedPants

end SurfaceSubgroups
