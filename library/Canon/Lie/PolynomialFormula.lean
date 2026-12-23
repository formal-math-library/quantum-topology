import Canon.Lie.UniversalFormula

/-!
# Universal formulas in a two-tensor of a Lie algebra

An element of `U(g)^{⊗ n}[[ℏ]]` is given by a universal formula in a tensor `t` of `g ⊗ g` when it
is the value at `(g, t)` of one series in `ℏ` whose coefficients are polynomial expressions in `t`
that do not depend on `(g, t)`.

## Main definitions

* `LieAlgebra.UniversalFormula k n`: the universal formulas, with their values in `U(g)^{⊗ n}[[ℏ]]`
  at each
  Lie algebra `g` over `k`, in the universe of `k`, and each `t` in `g ⊗ g`.
-/

open scoped TensorProduct

universe u

attribute [local instance] LieRing.ofAssociativeRing

namespace LieAlgebra

/-- A universal formula in `t` for an element of `U(g)^{⊗ n}[[ℏ]]`: a series in `ℏ` whose
coefficients are polynomial expressions in `t`, fixed once for all Lie algebras `g` over `k` and all
tensors `t` in `g ⊗ g`.  The expression is written in the components of `t`.  The coefficient of
`ℏ ^ m` has a fixed part `term m e` for each `e < degree m`, a polynomial in symbols `x j` and `y j`
with `j < e`: an element of `U(L)^{⊗ n}` for the free Lie algebra `L` on these symbols, where `x j`
is `FreeLieAlgebra.of k (Sum.inl j)` and `y j` is `FreeLieAlgebra.of k (Sum.inr j)`.  Its value at a
tensor written as the sum of the `a i ⊗ b i` is the sum, over all choices of `e` terms
`a (i j) ⊗ b (i j)` of this tensor, of the polynomial with `a (i j)` put for `x j` and `b (i j)` for
`y j`.  For `n = 2` the element `t₁₂` is given by `x 0 ⊗ y 0`, and for `n = 3` the product `t₁₂ t₂₃`
is given by `x 0 ⊗ y 0 x 1 ⊗ y 1`.  As the value is a function of `t`, it depends only on the sum of
the `a i ⊗ b i`, not on the way in which `t` is written as a sum.

Convention: a universal formula in t is one expression for all (g, t), written in the components of t: for t the sum of the a_i ⊗ b_i, each coefficient is a sum over all choices of terms of t of a fixed polynomial in their components. Series in the t_ij with fixed coefficients are of this kind; so is the sum of the a_i b_i in one factor.

See more: egno-tensor-categories p.285 -/
structure UniversalFormula (k : Type u) [CommRing k] (n : ℕ) where
  /-- The coefficient of `ℏ ^ m` has parts with fewer than `degree m` terms of `t`. -/
  degree (m : ℕ) : ℕ
  /-- The polynomial in the components of `e` terms of `t`, in the coefficient of `ℏ ^ m`. -/
  term (m e : ℕ) : ⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k (FreeLieAlgebra k (Fin e ⊕ Fin e))
  /-- The value of the formula at the Lie algebra `g` and the tensor `t`. -/
  value :
    ∀ (g : Type u) [LieRing g] [LieAlgebra k g],
      g ⊗[k] g → PowerSeries (⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k g)
  /-- The coefficient of `ℏ ^ m` in the value at the sum of the `a i ⊗ b i` is the sum of the
  polynomials over all choices of terms. -/
  value_eq : ∀ (g : Type u) [LieRing g] [LieAlgebra k g] (r : ℕ) (a b : Fin r → g),
    value g (∑ i, a i ⊗ₜ[k] b i) = PowerSeries.mk fun m =>
      ∑ e ∈ Finset.range (degree m), ∑ i : Fin e → Fin r,
        UniversalEnvelopingAlgebra.mapTensorPower k
          (FreeLieAlgebra.lift k (Sum.elim (a ∘ i) (b ∘ i))) n (term m e)

end LieAlgebra
