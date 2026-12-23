import Canon.Lemmas.Algebra.LaurentSymmetric
import Canon.Skein.LocalizedModule

/-!
# Localized skein modules over the invariants of `M ↦ M⁻¹`

Let `D = ℂ[t^{±1}, M^{±1}]`, let `D^σ` be the ring of its elements that are fixed by `M ↦ M⁻¹`, and
let `D̄` be the localization of `D` at `(1 + t)`.  Lê and Tran define the localized skein module of
a knot complement as `S ⊗ D̄` over `D^σ`, where the meridian acts on the skein module `S` as
`-(M + M⁻¹)`.  Polynomials in the meridian give the same condition of finiteness.

See more: Lê and Tran, *On the AJ conjecture for knots*, Sections 3.4 and 3.5.

## Main results

* `Skein.isLocalizedFinite_iff_finite_tensor_invariants`
-/

open LaurentPolynomial
open scoped TensorProduct

/-- A tensor product over a ring `P` is one over any quotient `A` of `P` through which `P` acts on
both factors, so it is finitely generated over the first factor exactly if this one is. -/
theorem Module.finite_tensorProduct_iff_of_surjective {P A B S : Type*} [CommRing P] [CommRing A]
    [CommRing B] [Algebra P B] [Algebra A B] [AddCommGroup S] [Module P S] [Module A S]
    {φ : P →+* A} (hφ : Function.Surjective φ)
    (hB : ∀ p, algebraMap P B p = algebraMap A B (φ p)) (hS : ∀ p (s : S), p • s = φ p • s) :
    Module.Finite B (B ⊗[P] S) ↔ Module.Finite B (B ⊗[A] S) := by
  have hB' (p : P) (b : B) : p • b = φ p • b := by
    rw [Algebra.smul_def, Algebra.smul_def, hB]
  have : SMulCommClass A P B := ⟨fun a p b => by rw [hB', hB', smul_comm]⟩
  have : TensorProduct.CompatibleSMul A P B S :=
    ⟨fun p b s => by rw [hB', hS, TensorProduct.smul_tmul]⟩
  have : TensorProduct.CompatibleSMul P A B S := ⟨fun a b s => by
    obtain ⟨p, rfl⟩ := hφ a
    rw [← hB', ← hS, TensorProduct.smul_tmul]⟩
  have e := TensorProduct.equivOfCompatibleSMul A P B B S
  exact ⟨fun h => Module.Finite.equiv e, fun h => Module.Finite.equiv e.symm⟩

namespace Skein

/-- The ring homomorphism to the local ring factors through the polynomials in `-(M + M⁻¹)`. -/
theorem meridianHom_apply (p : Polynomial (LaurentPolynomial ℂ)) :
    meridianHom p = algebraMap _ LocalCoefficientRing (symmHom (-1) p) := by
  have h : meridianHom = (algebraMap (LaurentPolynomial (LaurentPolynomial ℂ))
      LocalCoefficientRing).comp (symmHom (-1)) :=
    Polynomial.ringHom_ext (fun a => by simp [meridianHom, symmHom_C])
      (by simp [meridianHom, symmHom_X])
  exact congrArg (fun φ : Polynomial (LaurentPolynomial ℂ) →+* _ => φ p) h

/-- **Finiteness of the localized skein module, over the ring `D^σ` of invariants.**  Let `S` be a
module over the ring `A` of the elements of `ℂ[t^{±1}, M^{±1}]` that are fixed by `M ↦ M⁻¹`, and let
the variable `x` act on it as `-(M + M⁻¹)`.  Then `S` is finitely generated after localization if
and only if `D̄ ⊗ S`, the tensor product being taken over `A`, is finitely generated over `D̄`. -/
theorem isLocalizedFinite_iff_finite_tensor_invariants
    {A : Subalgebra (LaurentPolynomial ℂ) (LaurentPolynomial (LaurentPolynomial ℂ))}
    (hA : ∀ f, f ∈ A ↔ invert f = f) {S : Type*} [AddCommGroup S] [Module (LaurentPolynomial ℂ) S]
    [Module (Polynomial (LaurentPolynomial ℂ)) S] [Module A S]
    [IsScalarTower (LaurentPolynomial ℂ) (Polynomial (LaurentPolynomial ℂ)) S]
    [IsScalarTower (LaurentPolynomial ℂ) A S]
    (hX : ∀ a : A, (a : LaurentPolynomial (LaurentPolynomial ℂ)) = -(T 1 + T (-1)) →
      ∀ s : S, (Polynomial.X : Polynomial (LaurentPolynomial ℂ)) • s = a • s) :
    IsLocalizedFinite S ↔ Module.Finite LocalCoefficientRing (LocalCoefficientRing ⊗[A] S) := by
  let φ : Polynomial (LaurentPolynomial ℂ) →+* A :=
    (symmHom (-1)).codRestrict A fun p => (hA _).2 (invert_symmHom _ p)
  have h : Module.toAddMonoidEnd (Polynomial (LaurentPolynomial ℂ)) S =
      (Module.toAddMonoidEnd A S).comp φ := by
    refine Polynomial.ringHom_ext (fun a => AddMonoidHom.ext fun s => ?_)
      (AddMonoidHom.ext (hX _ ((symmHom_X _).trans (by simp))))
    have ha : φ (Polynomial.C a) = algebraMap _ A a := Subtype.ext (symmHom_C _ a)
    change Polynomial.C a • s = φ (Polynomial.C a) • s
    rw [ha, algebraMap_smul]
    exact algebraMap_smul _ a s
  refine @Module.finite_tensorProduct_iff_of_surjective _ A LocalCoefficientRing S _ _ _
    meridianHom.toAlgebra _ _ _ _ φ (fun a => ?_) (fun p => meridianHom_apply p)
    fun p s => DFunLike.congr_fun (DFunLike.congr_fun h p) s
  obtain ⟨p, hp⟩ := (range_symmHom (-1)).ge ((hA _).1 a.2)
  exact ⟨p, Subtype.ext hp⟩

end Skein
