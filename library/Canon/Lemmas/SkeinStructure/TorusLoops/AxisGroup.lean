/-
Braids round an axis and the trace of their toroidal closures.
-/
import Canon.Lemmas.Braid.GammaGroup.Shift
import Canon.Lemmas.Braid.NatFamily
import Canon.Lemmas.SkeinStructure.TorusLoops.Braids

/-!
# Braids round an axis

A braid of `n + 2` strands which fixes the slot `0` is a braid of `n + 1` strands round an axis.
These form a group containing the braids of the `n + 1` strands and the turn `σ₀²` of the inner
strand once round the axis; the toroidal closure is a trace on it.

## Main definitions

* `SkeinStructure.TorusLoops.axisGroup n`: the group.
* `SkeinStructure.TorusLoops.strands n`: the braids of the strands in it.
* `SkeinStructure.TorusLoops.turn n`: the turn of the inner strand.
* `SkeinStructure.TorusLoops.value a z δ n`: the toroidal closure.

## Main results

* `SkeinStructure.TorusLoops.value_mul_comm`: the closure is a trace.
* `SkeinStructure.TorusLoops.turn_mul_strands`: the turn commutes with the outer generators.
* `SkeinStructure.TorusLoops.turn_strands_turn_strands`: its relation with the first generator.
-/

noncomputable section

namespace SkeinStructure.TorusLoops

open Braid Braid.BraidGroup

/-- The braids of `n + 2` strands which fix the slot `0` of the axis. -/
def axisGroup (n : ℕ) : Subgroup (BraidGroup (n + 2)) :=
  (MulAction.stabilizer (Equiv.Perm (Fin (n + 2))) (0 : Fin (n + 2))).comap (toPerm (n + 2))

/-- Membership of the group of braids round the axis. -/
theorem mem_axisGroup {n : ℕ} {β : BraidGroup (n + 2)} :
    β ∈ axisGroup n ↔ toPerm (n + 2) β 0 = 0 :=
  Iff.rfl

/-- The braids of the strands other than the axis fix the axis. -/
theorem shiftHom_one_mem_axisGroup (n : ℕ) (b : BraidGroup (n + 1)) :
    shiftHom 1 (show 1 + (n + 1) ≤ n + 2 by omega) b ∈ axisGroup n :=
  mem_axisGroup.2 (toPerm_shiftHom_apply_of_notMem _ b 0 (Or.inl (by simp)))

/-- The braids of the strands other than the axis, as braids round the axis. -/
def strands (n : ℕ) : BraidGroup (n + 1) →* axisGroup n :=
  (shiftHom 1 (show 1 + (n + 1) ≤ n + 2 by omega)).codRestrict (axisGroup n)
    (shiftHom_one_mem_axisGroup n)

/-- The generators of the strands are the generators after the first. -/
theorem coe_strands_σNat {n i : ℕ} (hi : i < n) :
    (strands n (σNat (n + 1) i) : BraidGroup (n + 2)) = σNat (n + 2) (i + 1) := by
  rw [σNat_of_lt (show i < n + 1 - 1 by omega),
    σNat_of_lt (show i + 1 < n + 2 - 1 by omega)]
  show shiftHom 1 _ (σ _) = _
  rw [shiftHom_σ]
  exact congrArg σ (Fin.ext (by simp [add_comm]))

/-- The full turn of the axis and the inner strand fixes the axis. -/
theorem σ_zero_mul_self_mem_axisGroup (n : ℕ) :
    (σ ⟨0, by omega⟩ * σ ⟨0, by omega⟩ : BraidGroup (n + 2)) ∈ axisGroup n := by
  rw [mem_axisGroup, map_mul, toPerm, lift_σ]
  simp [adjSwap]

/-- The turn of the inner strand once round the axis. -/
def turn (n : ℕ) : axisGroup n :=
  ⟨σ ⟨0, by omega⟩ * σ ⟨0, by omega⟩, σ_zero_mul_self_mem_axisGroup n⟩

/-- The turn commutes with the generators away from the inner strand. -/
theorem turn_mul_strands {n i : ℕ} (h0 : 0 < i) (hi : i < n) :
    turn n * strands n (σNat (n + 1) i) = strands n (σNat (n + 1) i) * turn n := by
  refine Subtype.ext ?_
  have h : Commute (σ ⟨0, by omega⟩ : BraidGroup (n + 2)) (σNat (n + 2) (i + 1)) := by
    rw [σNat_of_lt (show i + 1 < n + 2 - 1 by omega)]
    exact σ_comm (by show 0 + 2 ≤ i + 1; omega)
  simpa [turn, coe_strands_σNat hi] using (h.mul_left h).eq

/-- The turn and the first generator satisfy the relation of type `B`. -/
theorem turn_strands_turn_strands {n : ℕ} (hn : 0 < n) :
    turn n * strands n (σNat (n + 1) 0) * turn n * strands n (σNat (n + 1) 0) =
      strands n (σNat (n + 1) 0) * turn n * strands n (σNat (n + 1) 0) * turn n := by
  refine Subtype.ext ?_
  simp only [Subgroup.coe_mul, turn, coe_strands_σNat hn,
    σNat_of_lt (show 0 + 1 < n + 2 - 1 by omega)]
  set a : BraidGroup (n + 2) := σ ⟨0, by omega⟩
  set b : BraidGroup (n + 2) := σ ⟨0 + 1, by omega⟩
  have hab : a * b * a = b * a * b := σ_braid (by simp)
  calc a * a * b * (a * a) * b = a * (a * b * a) * a * b := by group
    _ = a * (b * a * b) * a * b := by rw [hab]
    _ = (a * b * a) * (b * a * b) := by group
    _ = (b * a * b) * (a * b * a) := by rw [hab]
    _ = b * a * (b * a * b) * a := by group
    _ = b * a * (a * b * a) * a := by rw [hab]
    _ = b * (a * a) * b * (a * a) := by group

variable {R : Type*} [CommRing R] (a z δ : R)

/-- The toroidal closure of a braid round the axis, in the skein of the thickened torus. -/
def value (n : ℕ) (g : axisGroup n) :
    Homfly.FramedSkeinAlgebra Surface.torusOrientation a z δ :=
  closure a z δ (0 : Fin (n + 2)) g

/-- The toroidal closure is a trace. -/
theorem value_mul_comm (n : ℕ) (g h : axisGroup n) :
    value a z δ n (g * h) = value a z δ n (h * g) :=
  closure_mul_comm a z δ (h : BraidGroup (n + 2)) (mem_axisGroup.1 g.2)

end SkeinStructure.TorusLoops

end
