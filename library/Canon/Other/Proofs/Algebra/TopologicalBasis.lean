import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Topological bases of modules over formal power series

A family in an `ℏ`-adically complete module over `k[[ℏ]]` is a topological basis when every
element is, in exactly one way, an `ℏ`-adically convergent combination of it.
-/

noncomputable section

namespace Canon

/-- A family `b` in a module `M` over `k[[ℏ]]` is a topological basis when `M` is `ℏ`-adically
separated and complete and for each `x` in `M` there is exactly one family of coefficients `c` that
tends to `0` `ℏ`-adically and has `∑ c σ • b σ` converging to `x`: for every `N`, outside some
finite set `s` all `c σ` are divisible by `ℏ ^ N`, and the sum over `s` differs from `x` by a
multiple of `ℏ ^ N`.

-/
structure IsTopologicalBasis {k : Type*} [CommRing k] {M : Type*} [AddCommGroup M]
    [Module (PowerSeries k) M] {ι : Type*} (b : ι → M) : Prop where
  /-- The module is `ℏ`-adically separated and complete. -/
  isAdicComplete : IsAdicComplete (Ideal.span {(PowerSeries.X : PowerSeries k)}) M
  /-- Every element is in exactly one way a convergent combination of the family. -/
  existsUnique : ∀ x : M, ∃! c : ι → PowerSeries k, ∀ N : ℕ, ∃ s : Finset ι,
    (∀ σ ∉ s, (PowerSeries.X : PowerSeries k) ^ N ∣ c σ) ∧
      ∃ y : M, x - ∑ σ ∈ s, c σ • b σ = (PowerSeries.X : PowerSeries k) ^ N • y

end Canon

end
