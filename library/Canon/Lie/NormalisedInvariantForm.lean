import Canon.Lie.Casimir
import Mathlib.Algebra.Lie.Basis.Basic
import Mathlib.Algebra.Lie.Semisimple.Defs
import Mathlib.LinearAlgebra.BilinearForm.Properties

/-!
# The normalised invariant form of a simple Lie algebra and its Casimir tensor

A simple Lie algebra `𝔤` of finite dimension has, up to a scalar, one invariant symmetric
bilinear form. Chevalley generators `e i`, `f i`, `h i` of `𝔤` fix the scalar: the Cartan matrix
`a i j` is symmetrized by relatively prime positive integers `d i`, and the form is normalised
by `d i * B (e i) (f i) = 1`. The form, being nondegenerate, has a dual tensor in `𝔤 ⊗ 𝔤`, the
Casimir tensor `∑ a, x a ⊗ x' a` of a basis `x` of `𝔤` and its dual basis `x'` for the form.

## Main definition

* `LieAlgebra.Basis.IsNormalisedFormAndCasimir b B t`: the form `B` is the normalised invariant
  form of the simple Lie algebra with Chevalley generators `b`, and `t` is its Casimir tensor.
-/

open scoped TensorProduct

namespace LieAlgebra.Basis

variable {ι K g : Type*} [Finite ι] [Field K] [LieRing g] [LieAlgebra K g]
  {H : LieSubalgebra K g}

/-- The bilinear form `B` is the **normalised invariant form**, and `t` is the associated
**Casimir tensor**, of the simple Lie algebra `𝔤` of finite dimension with Chevalley generators
`e i`, `f i`, `h i` (a `LieAlgebra.Basis` `b` of Mathlib) and Cartan matrix `a i j`,
`⁅h i, e j⁆ = a i j • e j`: the form `B` is symmetric, nondegenerate and invariant,
`B ⁅x, y⁆ z = B x ⁅y, z⁆`, with `d i * B (e i) (f i) = 1` for all `i`, where the `d i` are the
relatively prime positive integers that symmetrize the Cartan matrix, `d i * a i j = d j * a j i`;
and `t` is the element of `𝔤 ⊗ 𝔤` dual to `B`, which is `∑ a, x a ⊗ x' a` for every basis `x`
of `𝔤` and the basis `x'` with `B (x a) (x' c) = δ a c`.

See more: standard textbooks
Convention: the Cartan matrix of the page is `a i j = α_j (h i)`, the transpose of Mathlib's `b.A i j = α_i (h j)`. Relatively prime means that the `d i` have no common divisor but `1`. Any field of characteristic zero may take the place of `ℂ`. -/
def IsNormalisedFormAndCasimir [CharZero K] [LieAlgebra.IsSimple K g] [FiniteDimensional K g]
    (b : LieAlgebra.Basis ι H) (B : LinearMap.BilinForm K g) (t : g ⊗[K] g) : Prop :=
  B.IsSymm ∧ B.Nondegenerate ∧ (∀ x y z : g, B ⁅x, y⁆ z = B x ⁅y, z⁆) ∧
    (∃ d : ι → ℕ+, (∀ m : ℕ, (∀ i, m ∣ d i) → m = 1) ∧
      (∀ i j, (d i : ℤ) * b.A j i = d j * b.A i j) ∧ ∀ i, (d i : K) * B (b.e i) (b.f i) = 1) ∧
    t = LieAlgebra.casimirTensor B

end LieAlgebra.Basis
