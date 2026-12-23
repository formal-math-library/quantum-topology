/-
Condition (∗) of Friedl and Vidussi on a 3-manifold with a first cohomology class.
-/
import Canon.Manifold3.ThurstonNormOfHom
import Canon.AlgebraicTopology.BettiNumber
import Canon.TwistedAlexander.Basic
import Canon.TwistedAlexander.Divisibility
import Canon.Algebra.LaurentBreadth

/-!
# Condition (∗) for twisted Alexander polynomials

Let `N` be a compact, connected, oriented 3-manifold whose boundary is empty or a union of tori,
and let `φ : π₁(N) → ℤ` be a non-trivial homomorphism, that is, a non-zero class in `H¹(N; ℤ)`.
A surjection `α` of `π₁(N)` onto a finite group `G` makes `π₁(N)` act on the group ring `ℤ[G]`
by left multiplication, and the first twisted Alexander polynomial of `(N, φ)` for this
representation is written `Δ^α_{N,φ}`.  Friedl and Vidussi call *Condition (∗)* the requirement
that each `Δ^α_{N,φ}` be monic of breadth `|G| ‖φ‖_T + (1 + b₃(N)) div φ_α`.  Fibred classes
have this property, except on `S¹ × S²` and on `S¹ × D²`, and the theorem of Friedl and Vidussi
is that no other class has it.

## Main definition

* `Manifold3.SatisfiesConditionStar φ`: the pair `(N, φ)` satisfies Condition (∗).
-/

namespace Manifold3

/-- The pair `(N, φ)`, a space `N` with base point `x₀` and a homomorphism
`φ : π₁(N, x₀) → ℤ`, satisfies *Condition (∗)* of Friedl and Vidussi: whenever `α` maps
`π₁(N, x₀)` onto a finite group `G`, the twisted Alexander polynomial `Δ^α_{N,φ}` is monic and
its breadth is `|G| ‖φ‖_T + (1 + b₃(N)) div φ_α`.

Here `Δ^α_{N,φ}` is the twisted Alexander polynomial of degree one of `(N, φ)` over `ℤ` for the
representation of `π₁(N, x₀)` on `ℤ[G]` in which `g` multiplies on the left by `α g`.  It is
determined up to a unit `± t^k` of `ℤ[t^{±1}]`.  Monic means that the top coefficient is `1`
or `-1`, and the breadth, which the source writes `deg`, is the highest exponent minus the
lowest one, and `⊥` for the zero polynomial; neither changes under units, and the definition
asks for one representative `Δ` with both properties.  The number `‖φ‖_T` is the Thurston norm
of `φ`, an element of `ℕ∞`, the number `b₃(N)` is the third Betti number of `N`, and
`div φ_α` is the divisibility of the restriction of `φ` to the kernel of `α`.  The degree
equation is an equation in `WithBot ℕ∞`.

The source states the condition for a compact, connected, oriented 3-manifold `N` with empty or
toroidal boundary and for `φ ≠ 0`.  The definition is the same formula for every pointed space
and every `φ`.

See more: friedl-vidussi-twisted-alexander-fibered p.4
Convention: α ranges over surjections onto finite groups, the page's departure; one representative Δ of the polynomial, defined up to units, is monic of the stated breadth; N is any pointed space, φ may be trivial; b₃ counts as 0 when the rank of H₃(N; ℤ) is infinite. -/
def SatisfiesConditionStar {N : Type} [TopologicalSpace N] {x₀ : N}
    (φ : FundamentalGroup N x₀ →* Multiplicative ℤ) : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (α : FundamentalGroup N x₀ →* G), Function.Surjective α →
    ∃ Δ : LaurentPolynomial ℤ,
      IsTwistedAlexanderPolynomial φ ((Representation.leftRegular ℤ G).comp α) 1 Δ ∧ Δ.IsMonic ∧
      WithBot.map (Nat.cast : ℕ → ℕ∞) Δ.breadth =
        ((Nat.card G * thurstonNormOfHom φ +
          ((1 + (AlgebraicTopology.bettiNumber 3 N).toNat) *
            (φ.comp α.ker.subtype).divisibility : ℕ) : ℕ∞) : WithBot ℕ∞)

end Manifold3
