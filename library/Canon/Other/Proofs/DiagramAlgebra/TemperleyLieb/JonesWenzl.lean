import Canon.Other.Proofs.DiagramAlgebra.TemperleyLieb.Algebra
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.RingTheory.TwoSidedIdeal.Operations

/-!
# Internal clasps and Jones–Wenzl idempotents

Two characterisations of the Jones–Wenzl idempotent of the Temperley–Lieb algebra, as properties
of an element, and Wenzl's recursion, which produces it where the values of the Chebyshev
polynomials that are inverted are units.
-/

noncomputable section

universe u

namespace Canon.TL

open CategoryTheory Polynomial

variable {R : Type u} [CommRing R] {δ : R} {n : ℕ}

/-- An internal clasp of size `n`: the identity diagram has coefficient `1` in `P`, and the
product of `P` with each other diagram, `P` on the left, vanishes.


-/
structure IsInternalClasp (P : TemperleyLieb δ n) : Prop where
  idCoeff_eq_one : idCoeff P = 1
  mul_diagram : ∀ D : PlanarMatching n n, D ≠ PlanarMatching.id n →
    P * End.of (diagram δ D) = 0

/-- A Jones–Wenzl idempotent: an idempotent that differs from the identity by an element of the
two-sided ideal of the generators and that every generator annihilates from both sides.


-/
structure IsJonesWenzl (f : TemperleyLieb δ n) : Prop where
  isIdempotentElem : IsIdempotentElem f
  one_sub_mem : 1 - f ∈ TwoSidedIdeal.span (Set.range (e δ (n := n)))
  e_mul : ∀ i, e δ i * f = 0
  mul_e : ∀ i, f * e δ i = 0

variable (δ)

/-- The generators of the Temperley–Lieb algebra on `n` strands indexed by all natural numbers,
with `0` from index `n - 1` on. -/
def eNat (n k : ℕ) : TemperleyLieb δ n :=
  if h : k < n - 1 then e δ ⟨k, h⟩ else 0

/-- Wenzl's sequence inside the algebra on `n` strands: its term of index `k` is the
Jones–Wenzl idempotent of the first `k` strands next to `n - k` vertical strands. -/
def wenzlSeq (n : ℕ) : ℕ → TemperleyLieb δ n
  | 0 => 1
  | 1 => 1
  | k + 2 =>
    wenzlSeq n (k + 1) -
      ((Chebyshev.S R k).eval δ * Ring.inverse ((Chebyshev.S R (k + 1 : ℕ)).eval δ)) •
        (wenzlSeq n (k + 1) * eNat δ n k * wenzlSeq n (k + 1))

/-- The Jones–Wenzl idempotent on `n` strands, defined by Wenzl's recursion
`f (k + 2) = f (k + 1) - (Δ k / Δ (k + 1)) • f (k + 1) * e k * f (k + 1)` from `f 1 = 1`, where
`Δ k` is the value at `δ` of the Chebyshev polynomial `S k`. For `δ = -q² - q⁻²` the coefficient
`-Δ k / Δ (k + 1)` is `[k + 1] / [k + 2]`, with quantum integers in `q²`.


-/
def jonesWenzl (n : ℕ) : TemperleyLieb δ n :=
  wenzlSeq δ n n

end Canon.TL
