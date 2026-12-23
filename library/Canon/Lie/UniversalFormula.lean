import Mathlib.Algebra.Lie.Free
import Mathlib.RingTheory.PowerSeries.Basic
import Canon.Lie.EnvelopingTensorPower

/-!
# Natural formulas in a two-tensor of a Lie algebra

An element of `U(g)^{⊗ n}[[ℏ]]` is given by a natural formula in a tensor `t` of `g ⊗ g` when it is
the value at `(g, t)` of a family that commutes with the homomorphisms of Lie algebras.  The family
is written in the components of `t`: when `t` is a sum of `r` terms `a i ⊗ b i`, it is a series in
symbols `x i`, `y i` that stand for the `a i` and the `b i`, and its value is found by substitution.
The universal formulas are defined in `Canon.Lie.PolynomialFormula`.

## Main definitions

* `UniversalEnvelopingAlgebra.mapTensorPower k f n`: the homomorphism of `n`-th tensor powers of
  enveloping algebras induced by a homomorphism `f` of Lie algebras.
* `LieAlgebra.NaturalFormula k n`: the natural formulas, with their values in `U(g)^{⊗ n}[[ℏ]]` at
  each Lie algebra `g` over `k`, in the universe of `k`, and each `t` in `g ⊗ g`.
-/

open scoped TensorProduct

universe u

attribute [local instance] LieRing.ofAssociativeRing

namespace UniversalEnvelopingAlgebra

variable (k : Type u) [CommRing k] {g g' : Type u} [LieRing g] [LieAlgebra k g] [LieRing g']
  [LieAlgebra k g']

/-- The homomorphism `U(g)^{⊗ n} → U(g')^{⊗ n}` induced by a homomorphism `f : g → g'` of Lie
algebras: an element `x` of `g` placed in a factor goes to `f x` placed in the same factor. -/
noncomputable def mapTensorPower (f : g →ₗ⁅k⁆ g') (n : ℕ) :
    (⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k g) →ₐ[k]
      ⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k g' :=
  PiTensorProduct.liftCommute (ι := Fin n) (A := fun _ => UniversalEnvelopingAlgebra k g)
    (fun i => (PiTensorProduct.singleAlgHom (R := k)
      (A := fun _ : Fin n => UniversalEnvelopingAlgebra k g') i).comp (lift k ((ι k).comp f)))
    (fun _ _ hij _ _ => single_commute k g' n hij _ _)

end UniversalEnvelopingAlgebra

namespace LieAlgebra

/-- A natural formula in `t` for an element of `U(g)^{⊗ n}[[ℏ]]`: an element for each Lie algebra
`g` over `k` and each tensor `t` in `g ⊗ g`, written in the components of `t`; the values are given
for the Lie algebras in the universe of `k`.  For each `r` there is a series `expr r` in symbols
`x i` and `y i`, `i < r`: an element of `U(L)^{⊗ n}[[ℏ]]` for the free Lie algebra `L` on these
symbols, where `x i` is `FreeLieAlgebra.of k (Sum.inl i)` and `y i` is
`FreeLieAlgebra.of k (Sum.inr i)`.  The value at a tensor written as the sum of the `a i ⊗ b i` is
`expr r` with `a i` put for `x i` and `b i` for `y i`.  As the value is a function of `t`, the
series obtained from `expr r` in this way depends only on the sum of the `a i ⊗ b i`, not on the way
in which `t` is written as a sum: for `n = 1` and `k = ℚ` the symbol `x 0` is not the expression of
a natural formula, while for `n = 2` the sum of the `x i ⊗ y i`, which is `t₁₂`, is one.  These are
the families that commute with the homomorphisms of Lie algebras
(`LieAlgebra.NaturalFormula.existsUnique_value_eq_iff`).  Their expressions for different `r` need
not come from one polynomial in `t`; those of a `LieAlgebra.UniversalFormula` do. -/
structure NaturalFormula (k : Type u) [CommRing k] (n : ℕ) where
  /-- The expression in the symbols `x i`, `y i` with `i < r`, for each number `r` of terms. -/
  expr (r : ℕ) : PowerSeries (⨂[k] (_ : Fin n),
    UniversalEnvelopingAlgebra k (FreeLieAlgebra k (Fin r ⊕ Fin r)))
  /-- The value of the formula at the Lie algebra `g` and the tensor `t`. -/
  value :
    ∀ (g : Type u) [LieRing g] [LieAlgebra k g],
      g ⊗[k] g → PowerSeries (⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k g)
  /-- The value at the sum of the `a i ⊗ b i` is the expression with `a i` put for `x i` and
  `b i` for `y i`. -/
  value_eq : ∀ (g : Type u) [LieRing g] [LieAlgebra k g] (r : ℕ) (a b : Fin r → g),
    value g (∑ i, a i ⊗ₜ[k] b i) =
      PowerSeries.map (UniversalEnvelopingAlgebra.mapTensorPower k
        (FreeLieAlgebra.lift k (Sum.elim a b)) n).toRingHom (expr r)

/-- The span of `1` and of the generators of a free Lie algebra, each placed in one of the `n`
factors of the tensor power of its enveloping algebra.  So the `d`-th power of this span consists of
the polynomials of degree at most `d` in the generators. -/
noncomputable def symbolSpan (k : Type u) [CommRing k] (X : Type*) (n : ℕ) : Submodule k
    (⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k (FreeLieAlgebra k X)) :=
  Submodule.span k (insert 1 (Set.range fun z : Fin n × X =>
    UniversalEnvelopingAlgebra.legι k (FreeLieAlgebra k X) n z.1 (FreeLieAlgebra.of k z.2)))

end LieAlgebra
