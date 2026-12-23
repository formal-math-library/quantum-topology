/-
The Alexander polynomial in the free abelianisation and the Alexander norm.
-/
import Canon.Alexander.Multivariable
import Canon.Manifold3.RealClass
import Mathlib.GroupTheory.Torsion

/-!
# The Alexander polynomial and the Alexander norm

For a connected space `X` with base point `x₀` let `H` be the first homology modulo torsion, the
universal free abelian quotient of `π₁(X, x₀)` when that quotient is finitely generated.  The
covering of `X` that belongs to the kernel of `π₁(X, x₀) → H` has deck group `H`, its first
homology is a module over `ℤ[H]`, and an order of this module is an Alexander polynomial of `X`.
The Alexander norm of a real class `φ` is the width of the support of such a polynomial measured
by `φ`.

## Main definitions

* `Manifold3.FreeFirstHomology X x₀`: the group `H`.
* `Manifold3.IsAlexanderPolynomial x₀ Δ`: the element `Δ` of `ℤ[H]` is an Alexander polynomial.
* `Manifold3.alexanderNorm hΔ φ`: the Alexander norm of `φ` read from the Alexander polynomial
  `Δ`, where `hΔ : IsAlexanderPolynomial x₀ Δ`.
-/

universe u

namespace Manifold3

/-- **First homology modulo torsion** `H₁(X; ℤ)/torsion` of a path-connected space `X` with base
point `x₀`: the abelianisation of `π₁(X, x₀)` divided by its elements of finite order. It is the
first singular homology modulo torsion (`Manifold3.exists_addEquiv_freeFirstHomology`).

See more: kitayama-survey-thurston-norm p.11
Convention: `H₁(X; ℤ)` is read as the abelianised fundamental group, as for `Manifold3.RealFirstHomology`; `X` is any space with a base point. -/
abbrev FreeFirstHomology (X : Type u) [TopologicalSpace X] (x₀ : X) : Type u :=
  Additive (Abelianization (FundamentalGroup X x₀)) ⧸
    AddCommGroup.torsion (Additive (Abelianization (FundamentalGroup X x₀)))

variable {X : Type u} [TopologicalSpace X] {x₀ : X}

/-- The map of a loop to its class modulo torsion. -/
noncomputable def freeClass : Additive (Abelianization (FundamentalGroup X x₀)) →+ FreeFirstHomology X x₀ :=
  QuotientAddGroup.mk' _

/-- The homomorphism on `π₁` along which conjugation is the deck action.  In Mathlib's group
`g * h` runs through `h` first, so conjugation of a loop by `g` is the deck translation of the
inverse of the class of `g`. -/
noncomputable def deckClass (X : Type u) [TopologicalSpace X] (x₀ : X) :
    FundamentalGroup X x₀ →* Multiplicative (FreeFirstHomology X x₀) :=
  AddMonoidHom.toMultiplicativeRight
    ((-freeClass).comp (MonoidHom.toAdditive Abelianization.of))

theorem deckClass_surjective : Function.Surjective (deckClass X x₀) := by
  intro y
  obtain ⟨c, hc⟩ := QuotientAddGroup.mk'_surjective _ y.toAdd
  obtain ⟨g, hg⟩ : ∃ g, Additive.ofMul (Abelianization.of g) = c :=
    QuotientGroup.mk_surjective c.toMul
  refine ⟨g⁻¹, ?_⟩
  apply Multiplicative.toAdd.injective
  rw [← hc, ← hg]
  simp [deckClass, freeClass]

/-- The element `Δ` of `ℤ[H]`, where `H = H₁(X; ℤ)/torsion`, is an **Alexander polynomial** of the
space `X` with base point `x₀`: it is an order of the first homology, as a module over `ℤ[H]`, of
the covering of `X` that belongs to the kernel of `π₁(X, x₀) → H`, by
`Checks.AlexanderNorm.isAlexanderPolynomial_iff_isOrderB_homology`.  That homology is taken as the
abelianised kernel, a class `h` acting as conjugation by a loop of class `h`, which is its deck
transformation.  By `Manifold3.isAlexanderPolynomial_iff_isIdealGCD` the Alexander polynomials of a
3-manifold with `H ≠ 0` are the greatest common divisors of the first elementary ideal of the
homology of this covering relative to a fibre.  A space with finitely generated fundamental group
has an Alexander polynomial, and the others are its products with `± h`
(`Manifold3.exists_isAlexanderPolynomial_iff`).

See more: kitayama-survey-thurston-norm p.11, dunfield-alexander-thurston-norms p.8
Convention: the order of the homology of the cover, by the gcd of the maximal minors; Dunfield notes that the gcd of `E₁` of the relative module is the same; `h` acts by the deck translation of a loop of class `h`, in loop order. -/
noncomputable def IsAlexanderPolynomial (x₀ : X)
    (Δ : AddMonoidAlgebra ℤ (FreeFirstHomology X x₀)) : Prop :=
  Module.IsOrderB (AddMonoidAlgebra ℤ (FreeFirstHomology X x₀))
    (Alexander.MultiModule (deckClass X x₀) deckClass_surjective) Δ

/-- A real class, as a homomorphism on first homology modulo torsion: it vanishes on torsion
because `ℝ` has none. -/
noncomputable def freeEval (φ : RealFirstCohomology X x₀) : FreeFirstHomology X x₀ →+ ℝ :=
  QuotientAddGroup.lift _ (abelianEval φ) fun c hc => by
    obtain ⟨n, hn, hnc⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 hc
    have h := congrArg (abelianEval φ) hnc
    rw [map_nsmul, map_zero, nsmul_eq_mul, mul_eq_zero] at h
    exact h.resolve_left (Nat.cast_ne_zero.2 hn.ne')

/-- The width of an element `Δ = ∑ a_h h` of `ℤ[H]` seen by the real class `φ`: the largest
difference `φ h - φ h'` over the pairs `h`, `h'` with `a_h ≠ 0` and `a_h' ≠ 0`, and `0` when
`Δ = 0`. -/
noncomputable def supportWidth (Δ : AddMonoidAlgebra ℤ (FreeFirstHomology X x₀))
    (φ : RealFirstCohomology X x₀) : ℝ :=
  if h : Δ.coeff.support.Nonempty then
    (Δ.coeff.support ×ˢ Δ.coeff.support).sup' (h.product h)
      fun p => freeEval φ p.1 - freeEval φ p.2
  else 0

/-- The **Alexander norm** of a real class `φ`, read from an Alexander polynomial `Δ = ∑ a_h h` of
`X`, for `H = H₁(X; ℤ)/torsion`: the largest difference `φ h - φ h'` over the pairs `h`, `h'` with
`a_h ≠ 0` and `a_h' ≠ 0`, and `0` when `Δ = 0`.  A space with finitely generated fundamental group
has Alexander polynomials, and all of them give one norm (`Manifold3.existsUnique_alexanderNorm`),
the width of the Newton polytope (`Checks.AlexanderNorm.isLUB_alexanderNorm`).

See more: dunfield-alexander-thurston-norms p.2, kitayama-survey-thurston-norm p.12
Convention: an Alexander polynomial of `X` is an argument, given with the proof that it is one, so that no representative has to be chosen; the value at `Δ = 0` is `0`. -/
noncomputable def alexanderNorm {Δ : AddMonoidAlgebra ℤ (FreeFirstHomology X x₀)}
    (_hΔ : IsAlexanderPolynomial x₀ Δ) (φ : RealFirstCohomology X x₀) : ℝ :=
  supportWidth Δ φ

end Manifold3
