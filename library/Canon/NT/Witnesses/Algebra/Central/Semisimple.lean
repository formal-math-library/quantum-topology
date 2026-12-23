import Canon.Algebra.Central.Semisimple
import Mathlib.Algebra.Quaternion

open Quaternion

namespace NT.Witnesses.Algebra.Central.Semisimple

/-- Hamilton's rational quaternions `ℍ[ℚ]`, the `4`-dimensional `ℚ`-algebra with basis
`1, i, j, k` and `i² = j² = -1`, `i j = -j i = k`, are a division ring: `0 ≠ 1`, and every
nonzero `q` is a unit, with inverse `q̄ / N(q)` where `N(q) = a² + b² + c² + d² > 0`. -/
theorem hamiltonRat : IsDivisionRing ℍ[ℚ] where
  exists_pair_ne := ⟨0, 1, zero_ne_one⟩
  isUnit_of_ne_zero ha := ha.isUnit

end NT.Witnesses.Algebra.Central.Semisimple
