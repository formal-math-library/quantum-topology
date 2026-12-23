import Canon.FieldTheory.Galois.Infinite
import Mathlib.NumberTheory.Cyclotomic.Basic

open Polynomial

namespace Algebra

variable (K L : Type*) [Field K] [Field L] [Algebra K L]

def IsCyclotomic : Prop :=
  ∃ n : ℕ, n ≠ 0 ∧ Nonempty (L →ₐ[K] (X ^ n - 1 : K[X]).SplittingField)

end Algebra

namespace NumberField

def cyclotomicEta {R : Type*} [CommRing R] (ζ : R) (i : ℕ) : R := 1 - (1 - ζ) ^ i

end NumberField
