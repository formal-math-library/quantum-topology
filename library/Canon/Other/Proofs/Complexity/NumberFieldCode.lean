import Mathlib.LinearAlgebra.Basis.Defs
import Canon.Other.Proofs.Complexity.Encoding

/-!
# Codes of rational numbers and of coordinate vectors

Exact values in a number field with a chosen basis over ℚ are written by their rational
coordinates, each as a reduced fraction in binary.
-/

namespace Canon.Complexity

/-- The code of a rational number: the numerator, with its sign, and the positive denominator of
the reduced fraction, both in binary. -/
def ratCode (q : ℚ) : List Bool :=
  pairCode (intCode q.num) (Computability.encodeNat q.den)

/-- The code of an element of a ℚ-vector space with a finite ordered basis: the list of the codes
of its coordinates, in the order of the basis. -/
noncomputable def coordCode {V : Type*} [AddCommGroup V] [Module ℚ V] {d : ℕ}
    (β : Module.Basis (Fin d) ℚ V) (z : V) : List Bool :=
  listCode ratCode (List.ofFn fun i => β.repr z i)

/-- A string with zeros appended up to the length `n`, unchanged if it is already that long. On
numbers, whose low bit comes first, these are leading zeros. -/
def padTo (n : ℕ) (x : List Bool) : List Bool :=
  x ++ List.replicate (n - x.length) false

/-- The code of an element by its coordinates, as `coordCode`, but with every numerator, its sign
bit included, and every denominator padded by leading zeros to the width `n`. -/
noncomputable def paddedCoordCode {V : Type*} [AddCommGroup V] [Module ℚ V] {d : ℕ}
    (β : Module.Basis (Fin d) ℚ V) (n : ℕ) (z : V) : List Bool :=
  listCode (fun q : ℚ => pairCode (padTo n (intCode q.num))
    (padTo n (Computability.encodeNat q.den))) (List.ofFn fun i => β.repr z i)

theorem paddedCoordCode_zero {V : Type*} [AddCommGroup V] [Module ℚ V] {d : ℕ}
    (β : Module.Basis (Fin d) ℚ V) (z : V) : paddedCoordCode β 0 z = coordCode β z := by
  have h : ∀ x, padTo 0 x = x := fun x => by simp [padTo]
  simp only [paddedCoordCode, coordCode, h]
  rfl

theorem ratCode_injective : Function.Injective ratCode := fun a b h => by
  obtain ⟨h₁, h₂⟩ := pairCode_inj.1 h
  refine Rat.ext (intCode_injective h₁) ?_
  simpa using congrArg Computability.decodeNat h₂

theorem coordCode_injective {V : Type*} [AddCommGroup V] [Module ℚ V] {d : ℕ}
    (β : Module.Basis (Fin d) ℚ V) : Function.Injective (coordCode β) := fun _ _ h =>
  β.ext_elem (congrFun (List.ofFn_injective (listCode_injective ratCode_injective h)))

end Canon.Complexity
