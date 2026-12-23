/-
The twisted Alexander polynomials of a space through its universal covering.
-/
import Canon.Lemmas.RingTheory.ModuleOrderTransport
import Canon.Lemmas.TwistedAlexander.CoveringChains
import Canon.TwistedAlexander.Basic

/-!
# The twisted Alexander polynomials through the universal covering

Friedl and Vidussi define the twisted Alexander polynomials of `(N, α, φ)` by the universal covering
`Ñ` of `N`: the module `H_i(C_*(Ñ) ⊗_{ℤ[π₁(N)]} V[t^{±1}])` over `R[t^{±1}]` has a free presentation
with a matrix `S`, and the polynomial is the greatest common divisor of the maximal minors of `S`.
`IsTwistedAlexanderPolynomial` takes the singular simplices of `Ñ` as simplices of `N` together with
classes of paths. For every universal covering it gives the polynomials of the source.

* `isTwistedAlexanderPolynomial_iff_minors`
-/

open AlgebraicTopology
open scoped LaurentPolynomial

/-- **The twisted Alexander polynomials through the universal covering.** Let `p : Ñ → N` be the
universal covering of the space `N`: the space `Ñ` is simply connected, and `N` is its quotient by
the group `G` of deck transformations, which is the fundamental group of `N`. Let `S` be the matrix
of a free presentation `R[t^{±1}]^r → R[t^{±1}]^s → H_i(N; V[t^{±1}]) → 0` of the homology of the
complex `C_*(Ñ) ⊗_{ℤ[G]} V[t^{±1}]`. The `i`-th twisted Alexander polynomials of `(N, α, φ)` are the
greatest common divisors of the `s × s` minors of `S`. -/
theorem isTwistedAlexanderPolynomial_iff_minors {Ñ N G : Type} [TopologicalSpace Ñ]
    [SimplyConnectedSpace Ñ] [TopologicalSpace N] [Group G] [MulAction G Ñ]
    [ContinuousConstSMul G Ñ] {p : Ñ → N} (hp : IsQuotientCoveringMap p G) (x : Ñ) {R V : Type}
    [CommRing R] [AddCommGroup V] [Module R V] (φ : FundamentalGroup N (p x) →* Multiplicative ℤ)
    (α : Representation R (FundamentalGroup N (p x)) V) (i : ℕ) {s r : ℕ}
    (S : Matrix (Fin s) (Fin r) R[T;T⁻¹])
    (hS : Module.IsPresentationMatrix R[T;T⁻¹] ((Rep.twistedChains
      (Rep.res (deckEquiv hp x).toMonoidHom (Rep.of (TwistedAlexanderB.coefficientRep φ α)))
      (singularAction G Ñ)).homology i) S) (Δ : R[T;T⁻¹]) :
    IsTwistedAlexanderPolynomial φ α i Δ ↔ (∀ c : Fin s ↪ Fin r, Δ ∣ (S.submatrix id c).det) ∧
      ∀ d : R[T;T⁻¹], (∀ c : Fin s ↪ Fin r, d ∣ (S.submatrix id c).det) → d ∣ Δ := by
  have e := (coveringTwistedHomologyIso R[T;T⁻¹] hp x
    (Rep.of (TwistedAlexanderB.coefficientRep φ α)) i).toLinearEquiv
  rw [← Module.isOrder_iff_of_isPresentationMatrix S hS]
  exact ⟨fun h => h.map_linearEquiv e.symm, fun h => h.map_linearEquiv e⟩
