/-
The integral Melvin–Morton expansion of a knot, through Habiro's ring `Λ`.
-/
import Canon.ColoredJones.OfLink
import Canon.MelvinMorton.IntegralExpansion

/-!
# The integral Melvin–Morton expansion of a knot

The coloured Jones polynomials of a knot of the 3-sphere are the values at `t = q ^ N`,
`N = 1, 2, …`, of one element of the ring `Λ`, the inverse limit of the rings
`ℤ[q, q⁻¹][α²] / (σₖ)` with `α² = t + t⁻¹ - 2` and
`σₖ = ∏ j ∈ {1, …, k}, (t + t⁻¹ - q ^ j - q ^ (-j))`.  The products `σₖ` tend to `0` in the
power series in `q - 1` and `α²`, so that an element of `Λ` has an image in these series, and
the image of that element is the integral Melvin–Morton expansion of the knot.

## Main definitions

* `MelvinMorton.sigma`: the polynomial `σₖ` in `α²` over `ℤ[q, q⁻¹]`.
* `MelvinMorton.Lambda`: the ring `Λ`.
* `MelvinMorton.Lambda.IsValue`: the value of an element of `Λ` at `t = q ^ N`.
* `MelvinMorton.toDoubleSeries`: a polynomial in `α²` over `ℤ[q, q⁻¹]` as a series in `q - 1` and
  `α²`.
* `MelvinMorton.Lambda.IsImage`: the image of an element of `Λ` in the series in `q - 1` and
  `α²`.
* `MelvinMorton.IsUnifiedInvariant`: an element of `Λ` is the two-variable coloured Jones
  invariant of a knot.
* `MelvinMorton.IsIntegralExpansionOfKnot`: a series in `q - 1` and `α²` is the integral
  Melvin–Morton expansion of a knot.

The values at `t = q ^ N` and the image are the ring homomorphisms `MelvinMorton.Lambda.eval`
and `MelvinMorton.Lambda.gamma` of `Canon.Lemmas.MelvinMorton.UnifiedExpansion`.
-/

open scoped Manifold

namespace MelvinMorton

open PowerSeries

/-- The polynomial `σₖ = ∏ j ∈ {1, …, k}, (t + t⁻¹ - q ^ j - q ^ (-j))`, written in the variable
`α² = t + t⁻¹ - 2` as `∏ j ∈ {1, …, k}, (α² - q ^ j - q ^ (-j) + 2)`: a polynomial in `α²` over
the Laurent polynomials in `q` with integer coefficients.  The empty product `σ₀` is `1`.

See more: habiro-unified-wrt p.24
Convention: the variable of the polynomial ring stands for `α² = t + t⁻¹ - 2`, and the variable of the Laurent polynomials for `q`. -/
noncomputable def sigma (k : ℕ) : Polynomial (LaurentPolynomial ℤ) :=
  ∏ j ∈ Finset.range k, (Polynomial.X - Polynomial.C
    (LaurentPolynomial.T ((j + 1 : ℕ) : ℤ) + LaurentPolynomial.T (-((j + 1 : ℕ) : ℤ)) - 2))

/-- The ring `Λ`, the inverse limit over `k` of the quotient rings `ℤ[q, q⁻¹][α²] / (σₖ)`: the
subring of their product formed by the families `x` such that, for `j ≤ k`, the projection from
the quotient by `σₖ` to the quotient by `σⱼ`, which divides `σₖ`, carries `x k` to `x j`.

See more: habiro-unified-wrt p.24
Convention: the inverse limit is given as the ring of the compatible families of residue classes; `q` and `α²` are the variables of `MelvinMorton.sigma`. -/
def Lambda : Subring (∀ k : ℕ, Polynomial (LaurentPolynomial ℤ) ⧸ Ideal.span {sigma k}) where
  carrier := {x | ∀ (j k : ℕ) (h : j ≤ k), Ideal.Quotient.factor
    (Ideal.span_singleton_le_span_singleton.2 (show sigma j ∣ sigma k from
      Finset.prod_dvd_prod_of_subset _ _ _ (Finset.range_subset_range.2 h))) (x k) = x j}
  one_mem' := fun j k h => map_one _
  mul_mem' := fun {a b} ha hb j k h => by
    rw [Pi.mul_apply, map_mul, ha j k h, hb j k h]
    rfl
  zero_mem' := fun j k h => map_zero _
  add_mem' := fun {a b} ha hb j k h => by
    rw [Pi.add_apply, map_add, ha j k h, hb j k h]
    rfl
  neg_mem' := fun {a} ha j k h => by
    rw [Pi.neg_apply, map_neg, ha j k h]
    rfl

/-- The Laurent polynomial `V` in `q` is the value at `t = q ^ N` of the element `x` of `Λ`:
every polynomial in the residue class of `x` modulo `σ_N` has the value `V` at
`α² = q ^ N + q ^ (-N) - 2`, that is, at `t + t⁻¹ = q ^ N + q ^ (-N)`.  For `N ≥ 1` the polynomial
`σ_N` vanishes there, and the values are those of a ring homomorphism from `Λ` to the Laurent
polynomials in `q`; for `N = 0` no element has a value. -/
def Lambda.IsValue (N : ℕ) (x : Lambda) (V : LaurentPolynomial ℤ) : Prop :=
  ∀ p : Polynomial (LaurentPolynomial ℤ), Ideal.Quotient.mk (Ideal.span {sigma N}) p = x.1 N →
    Polynomial.eval (LaurentPolynomial.T (N : ℤ) + LaurentPolynomial.T (-(N : ℤ)) - 2) p = V

/-- A polynomial in `α²` over the Laurent polynomials in `q`, as a power series in `q - 1` whose
coefficients are power series in `α²`: the ring homomorphism that expands the coefficients in
powers of `q - 1` (`q` goes to `1 + (q - 1)`, which is invertible) and keeps `α²`. -/
noncomputable def toDoubleSeries :
    Polynomial (LaurentPolynomial ℤ) →+* PowerSeries (PowerSeries ℤ) :=
  Polynomial.eval₂RingHom ((PowerSeries.map (PowerSeries.C (R := ℤ))).comp expandAtOne)
    (PowerSeries.C X)

/-- The series `F` in `q - 1` and `α²` is the image of the element `x` of `Λ` under the
homomorphism `γ` that the identity of `ℤ[q, q⁻¹][α²]` induces: for every `k`, every polynomial
in the residue class of `x` modulo `σₖ` has, as a series in `q - 1` and `α²`, the same
coefficient of `(q - 1) ^ m * (α²) ^ i` as `F` whenever `m + 2 * i < 2 * k`.  The series of
`σₖ` has no such coefficient: it lies in the `k`-th power of the ideal generated by `α²` and
`(q - 1) ^ 2`.  So `F` is the limit of the series of the residue classes of `x`, and every
element of `Λ` has exactly one image. -/
def Lambda.IsImage (x : Lambda) (F : PowerSeries (PowerSeries ℤ)) : Prop :=
  ∀ (k : ℕ) (p : Polynomial (LaurentPolynomial ℤ)),
    Ideal.Quotient.mk (Ideal.span {sigma k}) p = x.1 k →
      ∀ m i : ℕ, m + 2 * i < 2 * k →
        coeff i (coeff m F) = coeff i (coeff m (toDoubleSeries p))

/-- The element `J` of `Λ` is the *two-variable coloured Jones invariant* `J_K(t, q)` of the
knot `K` of the 3-sphere, also called its unified coloured Jones invariant: for every `N ≥ 1`
the value of `J` at `t = q ^ N`, its image under the homomorphism from `Λ` to `ℤ[q, q⁻¹]` that
sends `t + t⁻¹` to `q ^ N + q ^ (-N)`, is the coloured Jones polynomial
`ColoredJones.ofLink K N` of `K` for the irreducible representation of dimension `N`, with the
value `1` on the unknot.  That polynomial is written in `T = q^{1/4}`; the Laurent polynomial in
`q` gives it when `q` is replaced by `T⁴`.

An element of `Λ` is determined by these values, so a knot has at most one such element.

See more: habiro-unified-wrt p.25
Convention: the invariant is given by its values at `t = q ^ N`, `N ≥ 1`, which determine it, not by the source's construction from a bottom knot; `q` is that of `ColoredJones.ofLink`: the left-handed trefoil has `q + q³ - q⁴` for `N = 2`; `K` is a smooth oriented knot of `S³ ⊂ ℝ⁴`. -/
def IsUnifiedInvariant
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (J : Lambda) : Prop :=
  ∀ N : ℕ, N ≠ 0 → ∃ V : LaurentPolynomial ℤ, Lambda.IsValue N J V ∧
    AddMonoidAlgebra.mapDomain (fun k : ℤ => 4 * k) V = ColoredJones.ofLink K N

/-- `F`, a power series in `q - 1` whose coefficients are power series in `α²` with integer
coefficients, is the *integral Melvin–Morton expansion* `J_K^MMR` of the knot `K` of the
3-sphere, Rozansky's integral version of the Melvin–Morton expansion: it is the image `γ(J_K)`
of the unified coloured Jones invariant `J_K` of `K`.  Here `J_K` lies in the inverse limit `Λ`
of the rings `ℤ[q, q⁻¹][α²] / (σₖ)`, where `α² = t + t⁻¹ - 2` and
`σₖ = ∏ j ∈ {1, …, k}, (t + t⁻¹ - q ^ j - q ^ (-j))`; its value at
`t + t⁻¹ = q ^ N + q ^ (-N)` is the coloured Jones polynomial of `K` for the representation of
dimension `N`, for every `N ≥ 1`; and `γ` is the ring homomorphism from `Λ` to the series in
`q - 1` and `α²` induced by the identity of `ℤ[q, q⁻¹][α²]`.

A knot has at most one such series.

See more: habiro-unified-wrt p.26
See more: habiro-unified-wrt p.26
Convention: a series in `q - 1` and `α²` is a power series in `q - 1` over the power series in `α²`; `q` is that of `ColoredJones.ofLink`, the inverse of the variable of the Jones polynomial: the left-handed trefoil has `q + q³ - q⁴` for `N = 2`; `K` is a smooth oriented knot of `S³ ⊂ ℝ⁴`. -/
def IsIntegralExpansionOfKnot
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (F : PowerSeries (PowerSeries ℤ)) : Prop :=
  ∃ J : Lambda, IsUnifiedInvariant K J ∧ Lambda.IsImage J F

end MelvinMorton
