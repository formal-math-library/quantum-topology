import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Graded factorizations over a graded polynomial ring

Let `R = k[x_i : i ∈ ι]` be a polynomial ring over a field, graded by giving the variable `x_i`
the degree `wt i`, and let `w ∈ R` be homogeneous of degree `2 (n + 1)`.  A graded, or
homogeneous, factorization of the potential `w` is a pair of free graded `R`-modules `M⁰`, `M¹`
with maps `d⁰ : M⁰ → M¹` and `d¹ : M¹ → M⁰`, both homogeneous of degree `n + 1`, whose two
composites are the multiplication by `w`.  This is the graded form of a matrix factorization,
introduced by Khovanov and Rozansky in section 5 of *Matrix factorizations and link homology*.

## Main definitions

* `MatrixFactorization.IsHomogeneousMap`: a linear map between free graded modules is homogeneous
  of a given degree.
* `MatrixFactorization.HomogeneousFactorization`: a graded factorization of a potential.

A free graded module is a module with a basis whose elements carry degrees; its elements of
degree `m` are the combinations of basis elements `e` with homogeneous coefficients of degree
`m - deg e`.
-/

namespace MatrixFactorization

/-- A linear map `f : M → N` between free graded modules over `k[x_i : i ∈ ι]`, where `x_i` has
degree `wt i`, is homogeneous of degree `j`.  The gradings are given by bases `b` of `M` and `c`
of `N` whose elements have the degrees `db` and `dc`; the condition is that the coefficient of
`c h` in `f (b g)` is a homogeneous polynomial of degree `db g + j - dc h`, so that `f` sends the
basis element `b g`, of degree `db g`, to an element of degree `db g + j`. -/
def IsHomogeneousMap {k ι : Type} [Field k] (wt : ι → ℤ) {M N : Type} [AddCommGroup M]
    [Module (MvPolynomial ι k) M] [AddCommGroup N] [Module (MvPolynomial ι k) N] {G H : Type}
    (b : Module.Basis G (MvPolynomial ι k) M) (db : G → ℤ)
    (c : Module.Basis H (MvPolynomial ι k) N) (dc : H → ℤ) (f : M →ₗ[MvPolynomial ι k] N)
    (j : ℤ) : Prop :=
  ∀ g h, MvPolynomial.IsWeightedHomogeneous wt (c.repr (f (b g)) h) (db g + j - dc h)

/-- A graded (or homogeneous) factorization with potential `w` over the polynomial ring
`R = k[x_i : i ∈ ι]` over a field `k`, graded by `deg x_i = wt i`, for an integer `n`: the
potential `w` is homogeneous of degree `2 (n + 1)`, and the factorization consists of free graded
`R`-modules `M⁰` and `M¹` together with `R`-linear maps `d⁰ : M⁰ → M¹` and `d¹ : M¹ → M⁰`, each
homogeneous of degree `n + 1`, such that `d¹ ∘ d⁰` is the multiplication by `w` on `M⁰` and
`d⁰ ∘ d¹` is the multiplication by `w` on `M¹`:
`M⁰ --d⁰--> M¹ --d¹--> M⁰`.

A free graded module is given with a homogeneous basis: `basis₀` and `basis₁` are bases of `M⁰`
and `M¹`, of any cardinality, and `deg₀`, `deg₁` are the degrees of their elements.

See more: khovanov-rozansky-matrix-factorizations-i p.45
See more: khovanov-rozansky-matrix-factorizations-i p.45
Convention: the degrees `wt i` of the variables may be any integers, where the source takes positive ones; a free graded module is a module with a basis whose elements carry degrees; both composites are required to be `w`, since the second does not follow from the first. -/
structure HomogeneousFactorization (k ι : Type) [Field k] (wt : ι → ℤ) (n : ℤ)
    (w : MvPolynomial ι k) where
  /-- the potential is homogeneous of degree `2 (n + 1)` -/
  potential_homogeneous : MvPolynomial.IsWeightedHomogeneous wt w (2 * (n + 1))
  /-- the module `M⁰` -/
  M₀ : Type
  /-- the module `M¹` -/
  M₁ : Type
  [addCommGroup₀ : AddCommGroup M₀]
  [module₀ : Module (MvPolynomial ι k) M₀]
  [addCommGroup₁ : AddCommGroup M₁]
  [module₁ : Module (MvPolynomial ι k) M₁]
  /-- the index set of a homogeneous basis of `M⁰` -/
  G₀ : Type
  /-- the index set of a homogeneous basis of `M¹` -/
  G₁ : Type
  /-- a homogeneous basis of `M⁰` -/
  basis₀ : Module.Basis G₀ (MvPolynomial ι k) M₀
  /-- a homogeneous basis of `M¹` -/
  basis₁ : Module.Basis G₁ (MvPolynomial ι k) M₁
  /-- the degrees of the basis elements of `M⁰` -/
  deg₀ : G₀ → ℤ
  /-- the degrees of the basis elements of `M¹` -/
  deg₁ : G₁ → ℤ
  /-- the map `d⁰ : M⁰ → M¹` -/
  d₀ : M₀ →ₗ[MvPolynomial ι k] M₁
  /-- the map `d¹ : M¹ → M⁰` -/
  d₁ : M₁ →ₗ[MvPolynomial ι k] M₀
  d₀_homogeneous : IsHomogeneousMap wt basis₀ deg₀ basis₁ deg₁ d₀ (n + 1)
  d₁_homogeneous : IsHomogeneousMap wt basis₁ deg₁ basis₀ deg₀ d₁ (n + 1)
  d₁_d₀ : ∀ m, d₁ (d₀ m) = w • m
  d₀_d₁ : ∀ m, d₀ (d₁ m) = w • m

namespace HomogeneousFactorization

variable {k ι : Type} [Field k] {wt : ι → ℤ} {n : ℤ} {w : MvPolynomial ι k}

instance (M : HomogeneousFactorization k ι wt n w) : AddCommGroup M.M₀ := M.addCommGroup₀

instance (M : HomogeneousFactorization k ι wt n w) : Module (MvPolynomial ι k) M.M₀ := M.module₀

instance (M : HomogeneousFactorization k ι wt n w) : AddCommGroup M.M₁ := M.addCommGroup₁

instance (M : HomogeneousFactorization k ι wt n w) : Module (MvPolynomial ι k) M.M₁ := M.module₁

end HomogeneousFactorization

end MatrixFactorization
