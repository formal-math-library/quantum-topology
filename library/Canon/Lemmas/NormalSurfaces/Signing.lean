/-
Signs of the tetrahedra of a gluing.
-/
import Canon.Topology.PiecewiseLinear.Pachner
import Mathlib.Data.ZMod.Basic

/-!
# Signs of the tetrahedra

A signing gives every tetrahedron of a gluing a sign in `ZMod 2` such that two glued tetrahedra
have equal signs exactly if the bijection of their labels is odd, as orientations do.

## Main definitions

* `NormalSurfaces.signBit`: the parity of a relabelling, in `ZMod 2`.
* `NormalSurfaces.IsSigning`: signs that go over across every face.

This file contains lemmas and auxiliary definitions only.
-/

open Equiv

namespace NormalSurfaces

/-- The parity of a relabelling. -/
def signBit (e : Perm (Fin 4)) : ZMod 2 := if Perm.sign e = 1 then 0 else 1

/-- The parity of a composite is the sum of the parities. -/
theorem signBit_mul (e e' : Perm (Fin 4)) : signBit (e * e') = signBit e + signBit e' := by
  rcases Int.units_eq_one_or (Perm.sign e) with h | h <;>
    rcases Int.units_eq_one_or (Perm.sign e') with h' | h' <;>
      simp [signBit, h, h', show (1 : ZMod 2) + 1 = 0 from rfl]

/-- The parity of an inverse. -/
theorem signBit_inv (e : Perm (Fin 4)) : signBit e⁻¹ = signBit e := by
  simp [signBit]

/-- A transposition is odd. -/
theorem signBit_swap {a b : Fin 4} (h : a ≠ b) : signBit (swap a b) = 1 := by
  simp [signBit, Perm.sign_swap h]

variable {τ : Type} (g : TetrahedralGluing τ)

/-- The signs go over across every face as orientations do. -/
def IsSigning (μ : τ → ZMod 2) : Prop :=
  ∀ f : τ × Fin 4, μ (g.partner f).1 = μ f.1 + if Perm.sign (g.vertexMap f) = 1 then 1 else 0

end NormalSurfaces
