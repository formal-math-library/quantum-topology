import Mathlib.Algebra.MvPolynomial.Rename
import Canon.Lemmas.QHolonomic.SubfieldRelations

/-!
# Recursions along flats: definitions

The proof that a discrete function whose extension by zero has spaces of shifts of growth
`(m + 1) ^ r` is determined by its recursion relations, read at the points with non-negative
coordinates only, and finitely many of its values goes through recursions along the directions
of flats of the lattice.  This file fixes the vocabulary of that proof:

* `QHolonomic.Orthant.scaleVar w i`: the automorphism of a polynomial ring that multiplies the
  variable `i` by `w`;
* `QHolonomic.Orthant.specializeOff G`: the substitution of `1` for the variables in `G`;
* `QHolonomic.Orthant.latticeFlat W P`: the lattice points `n` with `n - P` in the rational
  subspace `W`;
* `QHolonomic.Orthant.charSum v₀ c`: the combination of characters `n ↦ ∑ c a * v₀ ^ (a ⬝ n)`;
* `QHolonomic.Orthant.HasRelationsAlongFlats v₀ F`: along every lattice direction `u` of every
  flat the function `F` satisfies, at all lattice points, a recursion in the shifts by the
  multiples of `u` whose top coefficient on the flat vanishes on finitely many hyperplanes only.

Everything here is a helper for proofs; no notion of the library is defined in this file.
-/

open Finset

noncomputable section

namespace QHolonomic.Orthant

variable {K₀ : Type*} [Field K₀]

section Polynomials

variable {ι : Type*}

/-- The endomorphism of the polynomial ring `K₀[X_j : j ∈ ι]` that multiplies the variable `X_i`
by `w` and fixes the other variables. -/
def scaleVar [DecidableEq ι] (w : K₀) (i : ι) : MvPolynomial ι K₀ →ₐ[K₀] MvPolynomial ι K₀ :=
  MvPolynomial.aeval fun j => if j = i then MvPolynomial.C w * MvPolynomial.X j
    else MvPolynomial.X j

/-- The substitution of `1` for the variables `X_l`, `l ∈ G`, with values in the polynomial ring
in the other variables. -/
def specializeOff [DecidableEq ι] (G : Finset ι) :
    MvPolynomial ι K₀ →ₐ[K₀] MvPolynomial {l // l ∉ G} K₀ :=
  MvPolynomial.aeval fun l => if h : l ∈ G then 1 else MvPolynomial.X ⟨l, h⟩

end Polynomials

variable {K : Type*} [Field K] [Algebra K₀ K] {ι : Type*} [Fintype ι]

/-- The flat through the lattice point `P` with direction space `W`: the lattice points `n` such
that `n - P` lies in the subspace `W` of `ι → ℚ`. -/
def latticeFlat (W : Submodule ℚ (ι → ℚ)) (P : ι → ℤ) : Set (ι → ℤ) :=
  {n | (fun i => ((n i - P i : ℤ) : ℚ)) ∈ W}

/-- The value at the lattice point `n` of the combination of characters with the finitely
supported family of coefficients `c`: the sum of the `c a * v₀ ^ (a ⬝ n)`. -/
def charSum (v₀ : K₀ˣ) (c : (ι → ℤ) →₀ K₀) (n : ι → ℤ) : K₀ :=
  c.sum fun a r => r * qchar v₀ a n

/-- The function `F` on the lattice has recursions along the directions of the flats: for every
flat `latticeFlat W P` and every lattice vector `u ≠ 0` in `W` there are families of coefficients
`c 0, …, c M` with non-negative exponent vectors such that
`∑ k ≤ M, (∑ c k a * v₀ ^ (a ⬝ n)) F (n + k u) = 0` at all lattice points `n`, while on the
flat the coefficients `c k` with `k > k₁` vanish and the zeros of the coefficient `c k₁` lie on
finitely many hyperplanes `z.1 ⬝ n = z.2` whose linear forms do not vanish on `W`. -/
def HasRelationsAlongFlats (v₀ : K₀ˣ) (F : (ι → ℤ) → K) : Prop :=
  ∀ (W : Submodule ℚ (ι → ℚ)) (P u : ι → ℤ), (fun i => (u i : ℚ)) ∈ W → u ≠ 0 →
    ∃ (k₁ M : ℕ) (c : ℕ → ((ι → ℤ) →₀ K₀)) (Z : Finset ((ι → ℤ) × ℤ)),
      (∀ k, ∀ a ∈ (c k).support, 0 ≤ a) ∧
      (∀ n : ι → ℤ, ∑ k ∈ Finset.range (M + 1),
        algebraMap K₀ K (charSum v₀ (c k) n) * F (n + k • u) = 0) ∧
      k₁ ≤ M ∧
      (∀ n ∈ latticeFlat W P, ∀ k, k₁ < k → charSum v₀ (c k) n = 0) ∧
      (∀ z ∈ Z, ∃ w ∈ W, ∑ i, (z.1 i : ℚ) * w i ≠ 0) ∧
      (∀ n ∈ latticeFlat W P, charSum v₀ (c k₁) n = 0 → ∃ z ∈ Z, ∑ i, z.1 i * n i = z.2)

end QHolonomic.Orthant

end
