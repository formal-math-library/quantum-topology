import Mathlib.Algebra.Group.End
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Data.Int.Init

/-!
# The polygon of two directions of finite type

The words of mutations along the long side of the polygon of two directions `k` and `l` of an
exchange matrix with `-(b_kl b_lk)` equal to `1`, `2` or `3`, and the relabelling between the ends
of its two sides.
-/

namespace SharedLemmas.ClusterType

variable {ι : Type*}

/-- The word of the given length that alternates between `k` and `l`, starting with `k`. -/
def polygonWord (k l : ι) : ℕ → List ι
  | 0 => []
  | n + 1 => k :: polygonWord l k n

/-- The length of the long side of the polygon of the directions `k` and `l`. -/
def polygonLength (B : Matrix ι ι ℤ) (k l : ι) : ℕ :=
  if -(B k l * B l k) = 1 then 3 else if -(B k l * B l k) = 2 then 4 else 6

/-- The relabelling between the two ends of the polygon. -/
def polygonPerm [DecidableEq ι] (B : Matrix ι ι ℤ) (k l : ι) : Equiv.Perm ι :=
  if -(B k l * B l k) = 1 then Equiv.swap k l else 1

end SharedLemmas.ClusterType
