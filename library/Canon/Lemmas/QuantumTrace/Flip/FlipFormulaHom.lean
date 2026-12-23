import Canon.Lemmas.QuantumTrace.Flip.FlipFormula
import Canon.Lemmas.QuantumTrace.Components.RestrictChain

/-!
# The flip formula as a homomorphism of the balanced Chekhov–Fock algebra

When the diagonal of a square is a side at two places only and there are finitely many edges,
Hiatt's coordinate change for the exchange of the diagonal exists, so the flip formula
(`Skein.ChekhovFock.flipFormula`) is multiplicative on the balanced Laurent polynomials of the
labelling after the exchange.  This file packages it as an algebra homomorphism and derives the
principle by which the quantum traces before and after a diagonal exchange are compared: it is
enough to compare them on generators.

## Main definitions

* `Skein.ChekhovFock.flipFormulaHom`: the flip formula as an algebra homomorphism from the
  balanced Chekhov–Fock algebra of the labelling after the exchange to the skew field of
  fractions of the Chekhov–Fock algebra of the labelling before the exchange.

## Main statements

* `Skein.ChekhovFock.flipFormula_apply_of_adjoin_eq_top`: two algebra homomorphisms into the
  balanced Chekhov–Fock algebras after and before the exchange are intertwined by the flip
  formula as soon as they are on a set of generators.
-/

namespace Skein

namespace ChekhovFock

open QuantumTorus

variable {F E : Type*} [Fintype F] [DecidableEq F] [DecidableEq E] [Finite E] {R : Type*}
  [CommRing R] [IsDomain R] (ω : Rˣ) {side side' : F → Fin 3 → E} {f₁ f₂ : F} {k₁ k₂ : Fin 3}
  (hf : f₁ ≠ f₂) (h₁₂ : side f₁ k₁ = side f₂ k₂)
  (hi : ∀ f k, side f k = side f₁ k₁ → (f = f₁ ∧ k = k₁) ∨ (f = f₂ ∧ k = k₂))
  (hside : side' = Surface.flipSide side f₁ k₁ f₂ k₂)

/-- The flip formula as an algebra homomorphism: for the labelling `side'` after the exchange of
a diagonal of `side` which is a side at two places only, the restriction of the flip formula to
the balanced Chekhov–Fock algebra of `side'` is a homomorphism of algebras into the skew field
of fractions of the Chekhov–Fock algebra of `side`. -/
noncomputable def flipFormulaHom :
    balanced (R := R) ω side' →ₐ[R] QuantumTorus.FractionField R ω (Surface.edgeForm side) :=
  AlgHom.ofLinearMap
    (flipFormula ω side side' f₁ k₁ f₂ k₂ ∘ₗ (balanced (R := R) ω side').val.toLinearMap)
    (exists_isHiattFlip ω hf h₁₂ hi hside).choose_spec.flipFormula_one
    fun P Q => (exists_isHiattFlip ω hf h₁₂ hi hside).choose_spec.flipFormula_mul P.2 Q.2

include hf h₁₂ hi hside in
/-- **Comparison on generators.**  Let `φ'` and `φ` be homomorphisms from an algebra `A` to the
balanced Chekhov–Fock algebras of the labellings after and before the exchange of a diagonal
which is a side at two places only.  If the flip formula sends `φ' g` to `φ g`, read as a
fraction, for every `g` in a set generating `A` as an algebra, then it does so for every element
of `A`. -/
theorem flipFormula_apply_of_adjoin_eq_top {A : Type*} [Semiring A] [Algebra R A]
    (φ' : A →ₐ[R] balanced (R := R) ω side') (φ : A →ₐ[R] balanced (R := R) ω side)
    {s : Set A} (hs : Algebra.adjoin R s = ⊤)
    (h : ∀ g ∈ s, flipFormula ω side side' f₁ k₁ f₂ k₂ (φ' g : ChekhovFock R ω side') =
      toFractionField ω (Surface.edgeForm side) (φ g : ChekhovFock R ω side)) (x : A) :
    flipFormula ω side side' f₁ k₁ f₂ k₂ (φ' x : ChekhovFock R ω side') =
      toFractionField ω (Surface.edgeForm side) (φ x : ChekhovFock R ω side) :=
  DFunLike.congr_fun
    (AlgHom.ext_of_adjoin_eq_top (φ₁ := (flipFormulaHom ω hf h₁₂ hi hside).comp φ')
      (φ₂ := ((toFractionField ω (Surface.edgeForm side)).comp
        (balanced (R := R) ω side).val).comp φ) hs h) x

end ChekhovFock

end Skein
