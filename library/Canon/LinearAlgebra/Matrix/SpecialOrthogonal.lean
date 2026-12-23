/-
The special orthogonal group of real square matrices.
-/
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# The special orthogonal group `SO(n)`

The orthogonal group `O(n)` of real `n × n` matrices is Mathlib's
`Matrix.orthogonalGroup (Fin n) ℝ`.  The determinant takes the values `1` and `-1` on it, and
`SO(n)` is the subgroup of determinant `1`.

## Main definition

* `Matrix.SO n`: the special orthogonal group of real `n × n` matrices.
-/

namespace Matrix

/-- The special orthogonal group `SO(n)`: the real `n × n` matrices `A` with `A * Aᵀ = 1` and
`det A = 1`, in other words the kernel of the determinant on the orthogonal group `O(n)`.  It is
Mathlib's `Matrix.specialOrthogonalGroup` for the index type `Fin n` and real entries; its
elements form a group under matrix multiplication.  The definition makes sense for every natural
number `n`; for `n = 0` both `O(0)` and `SO(0)` are the trivial group.

See more: lurie-elliptic-survey p.36 -/
abbrev SO (n : ℕ) : Submonoid (Matrix (Fin n) (Fin n) ℝ) :=
  specialOrthogonalGroup (Fin n) ℝ

end Matrix
