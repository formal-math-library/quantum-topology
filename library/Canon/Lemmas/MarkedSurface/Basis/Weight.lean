/-
The total weight of a weighted collection of curves on a marked surface.
-/
import Canon.MarkedSurface.Lamination

/-!
# The total weight of a lamination

The total weight of a weighted collection of curves is the sum of its multiplicities.  The band
and the bracelet of an integer lamination are its bangle plus a combination of bangles of
laminations of smaller total weight, which is how the bands and the bracelets are compared with
the bangles.

## Main definitions

* `MarkedSurface.weight μ`: the total weight of the weighted collection `μ`.
-/

namespace MarkedSurface

variable {S : Type*}

/-- The total weight of a weighted collection of curves: the sum of the multiplicities. -/
def weight (μ : Set S →₀ ℕ) : ℕ :=
  μ.sum fun _ a => a

end MarkedSurface
