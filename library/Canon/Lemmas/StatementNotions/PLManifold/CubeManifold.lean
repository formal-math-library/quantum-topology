import Canon.StatementNotions.PLCompactManifold

/-!
# The cube as a compact piecewise-linear manifold

## Main definitions

* `PLBlob.cubeManifold k`: the cube `[0, 1]ᵏ`.
-/

namespace PLBlob

/-- The cube `[0, 1]ᵏ` as a manifold. -/
abbrev cubeManifold (k : ℕ) : Manifold k where
  ambientDim := k
  carrier := cube k
  isCompact := isCompact_Icc
  isLocallyCube _ _ := isLocallyCube_cube

end PLBlob
