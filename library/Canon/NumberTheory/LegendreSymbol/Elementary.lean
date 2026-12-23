import Canon.Data.ZMod.Elementary
import Canon.NumberTheory.BinaryQuadraticForm.Basic
import Mathlib.Algebra.Group.Subgroup.Even
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.RingTheory.AdjoinRoot


open Polynomial

namespace ZMod

def IsQuadraticResidue (n : ℕ) (a : ℤ) : Prop :=
  IsUnit (a : ZMod n) ∧ IsSquare (a : ZMod n)

def IsQuadraticNonresidue (n : ℕ) (a : ℤ) : Prop :=
  IsUnit (a : ZMod n) ∧ ¬IsSquare (a : ZMod n)

abbrev AdjoinSqrt (n : ℕ) (a : ZMod n) : Type :=
  AdjoinRoot (X ^ 2 - C a)

noncomputable def cipollaTrial (p : ℕ) [Fact p.Prime] (a z : ZMod p) : Option (ZMod p) :=
  let w : (ZMod p)[X] := AdjoinRoot.modByMonicHom (monic_X_pow_sub_C a two_ne_zero)
    ((1 + AdjoinRoot.of (X ^ 2 - C a) z * AdjoinRoot.root (X ^ 2 - C a)) ^ ((p - 1) / 2))
  let u := w.coeff 0
  let v := w.coeff 1
  if v = 0 then none else [-u / v, (1 - u) / v, (-1 - u) / v].find? (fun b => b ^ 2 = a)

end ZMod

namespace Nat

def IsPrimitiveSqAddSq (n : ℕ) (x y : ℤ) : Prop :=
  x ^ 2 + y ^ 2 = n ∧ Int.gcd x y = 1

end Nat
