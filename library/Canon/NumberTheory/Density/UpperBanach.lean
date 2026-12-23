import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Order.LiminfLimsup
import Mathlib.Order.Lattice.Nat

namespace Set

variable {d : ℕ}

/-- The **upper Banach density** of a set `E ⊆ ℤ^d` (with `ℤ^d = Fin d → ℤ`):
`d*(E) = limsup_{N → ∞} (max_{x ∈ ℤ^d} |E ∩ (x + [0, N)^d)|) / N^d`, where
`x + [0, N)^d = ∏ᵢ [x i, x i + N)` is the translated cube of side `N` with `N^d` lattice points.
The maximum over translates is attained (the counts are bounded by `N^d`) and the sequence
converges, so the `limsup` is the limit of the source; it lies in `[0, 1]`, is `0` for `E = ∅` and
`1` for `E = ℤ^d` (every `d`, including `d = 0`, where `ℤ^0` is a point).
See more: H.
Catalogue: nt-def-upper-banach-density. -/
noncomputable def upperBanachDensity (E : Set (Fin d → ℤ)) : ℝ :=
  Filter.limsup
    (fun N : ℕ ↦
      ((⨆ x : Fin d → ℤ, (E ∩ Set.univ.pi fun i ↦ Set.Ico (x i) (x i + N)).ncard : ℕ) : ℝ) /
        (N : ℝ) ^ d)
    Filter.atTop

end Set
