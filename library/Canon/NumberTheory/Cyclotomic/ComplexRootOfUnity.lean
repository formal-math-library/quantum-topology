import Mathlib.Analysis.Complex.Basic

/-!
# Complex roots of unity

A complex number is a root of unity when one of its positive powers is `1`; its order is the least
such exponent. Over `ℂ` these are Mathlib's `IsOfFinOrder` and `orderOf`; the tests prove both
identifications.
-/

namespace Complex

/-- A complex number `ζ` is a root of unity (a root of `1`) when `ζ ^ n = 1` for some positive
integer `n`.

See more: fkl-dimension-trace p.3
See more: fkl-unicity p.11 -/
def IsRootOfUnity (ζ : ℂ) : Prop :=
  ∃ n : ℕ, 0 < n ∧ ζ ^ n = 1

/-- The order of a complex number `ζ`: the least positive integer `n` with `ζ ^ n = 1`. When `ζ` is
not a root of unity there is no such `n`, and the value is `0`. -/
noncomputable def rootOfUnityOrder (ζ : ℂ) : ℕ :=
  sInf {n : ℕ | 0 < n ∧ ζ ^ n = 1}

end Complex
