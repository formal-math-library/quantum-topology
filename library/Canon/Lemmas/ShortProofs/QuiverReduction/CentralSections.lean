/-
The reduced algebras for an arbitrary central homomorphism.
-/
import Canon.QuantumGroup.QuantumQuiver.Reduction

/-!
# Sections for an arbitrary central homomorphism

The proofs compare the reduced algebras over `M_fr(Q, d)°` with those over the spectrum of the
centre of `D_q(Mat(Q, d))°`.  So they take a central homomorphism `Fr` from any algebra `Z` with an
action of `GL_d`, and any ideal `I` of it.

## Main definitions

* `QuantumGroup.CentralSections hℓ hℓ1 hq ξ hFr f`: the degree zero part of `R[(Fr f)⁻¹]`.
* `QuantumGroup.CentralSections.IsFraction s r k`: `s` is the fraction `r / (Fr f)^k`.
-/

noncomputable section

universe u v

namespace QuantumGroup

open SourceTargetQuiver

variable {Q : SourceTargetQuiver.{u, v}} {d : Q.I₀ → ℕ} [DecidableEq Q.I₀] [LinearOrder Q.I₁]
  [Fintype Q.I₁] {q : ℂˣ} {ℓ : ℕ} {Z : Type*} [CommRing Z] [Algebra ℂ Z] {σ : GlModuleAlgebra d Z}
  {I : Ideal Z} {θ : Q.I₀ → ℤ} {m : ℕ} {Fr : Z →ₐ[ℂ] DetLocalizedQuantumQuiverAlgebra q Q d}

-- The ring and algebra structures are those of the subalgebra itself.
set_option backward.inferInstanceAs.wrap false in
/-- The degree zero part of `R[(Fr f)⁻¹]`, for a semi-invariant `f` of `Z`. -/
def CentralSections (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ) (hq : IsPrimitiveRoot (q : ℂ) ℓ) (ξ : Q.I₀ → ℂˣ)
    (_hFr : ∀ z b, Fr z * b = b * Fr z) (f : σ.semiInvariants I θ m) : Type _ :=
  ↥(fractionAlgebra hℓ hℓ1 hq ξ θ m (Fr f))
deriving Ring, Algebra ℂ

variable {hℓ : Odd ℓ} {hℓ1 : 1 < ℓ} {hq : IsPrimitiveRoot (q : ℂ) ℓ} {ξ : Q.I₀ → ℂˣ}
  {hFr : ∀ z b, Fr z * b = b * Fr z} {f : σ.semiInvariants I θ m}

/-- The endomorphism of `D_q[(Fr f)⁻¹] / I_q[(Fr f)⁻¹]` given by a section. -/
def CentralSections.toEnd (s : CentralSections hℓ hℓ1 hq ξ hFr f) :
    Module.End (CentralLocalization (Fr f))
      (CentralLocalization (Fr f) ⧸ localizedIdeal (Fr f) (reductionIdeal q ξ)) :=
  (Subtype.val s).unop

/-- The section `s` is the fraction `r / (Fr f)^k`. -/
def CentralSections.IsFraction (s : CentralSections hℓ hℓ1 hq ξ hFr f)
    (r : DetLocalizedQuantumQuiverAlgebra q Q d) (k : ℕ) : Prop :=
  s.toEnd (Submodule.Quotient.mk 1) = fractionClass (Fr f) (reductionIdeal q ξ) r k

end QuantumGroup

end
