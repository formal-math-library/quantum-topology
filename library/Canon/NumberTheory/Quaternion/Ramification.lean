import Mathlib.Algebra.Central.Defs
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.RingTheory.SimpleRing.Defs
import Mathlib.RingTheory.TensorProduct.Basic

universe u v

open scoped TensorProduct

namespace Rat

/-- A `ℚ`-algebra `B` is *ramified at the place with completion `K`* (`K = ℚ_[q]` for a prime `q`,
`K = ℝ` for the infinite place) when `K ⊗[ℚ] B` is a division algebra: it is not the zero ring and
every nonzero element is a unit. For a quaternion algebra this is one side of the dichotomy
described in the source; the predicate itself makes sense for any field `K` over `ℚ` and any
`ℚ`-algebra `B`. The zero algebra is ramified nowhere.
See more: J.
Catalogue: nt-def-quaternion-algebra-ramified-at-p-and-infinity. -/
def IsRamifiedAt (K : Type u) [Field K] [Algebra ℚ K] (B : Type v) [Ring B] [Algebra ℚ B] :
    Prop :=
  Nontrivial (K ⊗[ℚ] B) ∧ ∀ x : K ⊗[ℚ] B, x ≠ 0 → IsUnit x

/-- `B` is a *quaternion algebra over `ℚ` ramified exactly at `p` and `∞`*: a central simple
`ℚ`-algebra of dimension 4 such that `B ⊗[ℚ] ℚ_v` is a division algebra exactly for `v ∈ {p, ∞}`,
that is, `ℝ ⊗[ℚ] B` is a division algebra (`B` is definite) and, for every prime `q`,
`ℚ_[q] ⊗[ℚ] B` is a division algebra if and only if `q = p`.
Existence and uniqueness up to isomorphism of such `B` (Hasse) are theorems, not part of the
definition; for `p = 2` it is the Hamilton quaternions `(-1, -1)_ℚ`.
See more: J.
Catalogue: nt-def-quaternion-algebra-ramified-at-p-and-infinity. -/
structure IsQuaternionAlgebraRamifiedAtPrimeAndInfinity (B : Type v) [Ring B] [Algebra ℚ B]
    (p : ℕ) [Fact p.Prime] : Prop where
  /-- The centre of `B` is `ℚ` (Mathlib's `Algebra.IsCentral`). -/
  isCentral : Algebra.IsCentral ℚ B
  /-- `B` has no two-sided ideals other than `0` and `B` (Mathlib's `IsSimpleRing`). -/
  isSimpleRing : IsSimpleRing B
  /-- `B` has dimension 4 over `ℚ`. -/
  finrank_eq_four : Module.finrank ℚ B = 4
  /-- `ℝ ⊗[ℚ] B` is a division algebra: `B` is ramified at `∞` (`B` is definite). -/
  isRamifiedAt_real : IsRamifiedAt ℝ B
  /-- For every prime `q`, `ℚ_[q] ⊗[ℚ] B` is a division algebra if and only if `q = p`. -/
  isRamifiedAt_padic_iff (q : ℕ) [Fact q.Prime] : IsRamifiedAt ℚ_[q] B ↔ q = p

end Rat
