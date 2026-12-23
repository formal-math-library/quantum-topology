import Mathlib.Algebra.Category.AlgCat.Basic
import Mathlib.LinearAlgebra.TensorPower.Basic

/-!
# The tensor algebra as the direct sum of the tensor powers

The tensor algebra of a module `M` over a commutative ring `R` is the direct sum
`T(M) = R ⊕ M ⊕ M^{⊗2} ⊕ ⋯` of the tensor powers of `M`, multiplied by concatenation of tensors.
Mathlib builds the tensor algebra `TensorAlgebra R M` as a quotient of a free algebra and, in
`Mathlib.LinearAlgebra.TensorAlgebra.ToTensorPower`, identifies it with this direct sum
(`TensorAlgebra.equivDirectSum`). This file names the direct sum itself, as an `R`-algebra.

## Main definitions

* `tensorPowerAlgebra R M`: the `R`-algebra `⨁ n, M^{⊗n}`.
-/

open scoped DirectSum TensorProduct

universe u v

/-- The tensor algebra `T(M) = R ⊕ M ⊕ M^{⊗2} ⊕ M^{⊗3} ⊕ ⋯ = ⨁_{n ≥ 0} M^{⊗n}` of a module `M`
over a commutative ring `R`, as an `R`-algebra: the direct sum of the tensor powers `M^{⊗n}` of
`M` over `R`, where `M^{⊗0} = R`, with the multiplication and the scalars that Mathlib gives to
the direct sum of the graded algebra of tensor powers (`TensorPower.gsemiring`,
`TensorPower.galgebra`). The product sends `M^{⊗m} × M^{⊗n}` to `M^{⊗(m + n)}` by
`(x₁ ⊗ ⋯ ⊗ x_m) · (y₁ ⊗ ⋯ ⊗ y_n) = x₁ ⊗ ⋯ ⊗ x_m ⊗ y₁ ⊗ ⋯ ⊗ y_n`, extended bilinearly, and the unit
is `1 ∈ R = M^{⊗0}`. The summand `M^{⊗n}` is the piece of degree `n` of this `ℕ`-graded algebra.

See more: frenkel-langlands-loop-groups p.389
See more: cdm-vassiliev-book p.467 -/
noncomputable def tensorPowerAlgebra (R : Type u) (M : Type v) [CommRing R] [AddCommMonoid M]
    [Module R M] : AlgCat.{max u v} R :=
  letI : Ring (⨁ n : ℕ, ⨂[R]^n M) := Algebra.semiringToRing R
  AlgCat.of R (⨁ n : ℕ, ⨂[R]^n M)
