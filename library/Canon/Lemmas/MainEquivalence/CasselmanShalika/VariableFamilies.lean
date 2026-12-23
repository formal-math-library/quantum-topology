import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Polynomials in families of variables

Maps of algebras from the polynomials in several families of variables are families of such maps.

## Main results

* `MvPolynomial.existsUnique_algHom_sigma`: maps from polynomials in several families of variables.
-/

/-- **Maps of algebras** from polynomials in several families of variables are families of such maps
that agree on the coefficients. -/
theorem MvPolynomial.existsUnique_algHom_sigma {k R A I : Type*} [CommRing k] [CommRing R]
    [Algebra k R] [CommRing A] [Algebra k A] {σ : I → Type*} {φ : R →ₐ[k] A}
    {f : ∀ i, MvPolynomial (σ i) R →ₐ[k] A}
    (hf : ∀ i, (f i).comp (IsScalarTower.toAlgHom k R _) = φ) :
    ∃! g : MvPolynomial (Σ i, σ i) R →ₐ[k] A, g.comp (IsScalarTower.toAlgHom k R _) = φ ∧
      ∀ i, g.comp ((rename (Sigma.mk i)).restrictScalars k) = f i := by
  let : Algebra R A := φ.toRingHom.toAlgebra
  have : IsScalarTower k R A := .of_algebraMap_eq' φ.comp_algebraMap.symm
  have hf' (i : I) (r : R) : f i (C r) = φ r := DFunLike.congr_fun (hf i) r
  let g := (aeval (R := R) fun x : Σ i, σ i ↦ f x.1 (X x.2)).restrictScalars k
  have hg (r : R) : g (C r) = φ r := (aeval _).commutes r
  refine ⟨g, ⟨AlgHom.ext hg, fun i ↦ ?_⟩, fun g' ⟨h, h'⟩ ↦ ?_⟩
  · refine AlgHom.coe_ringHom_injective (ringHom_ext (fun r ↦ ?_) fun x ↦ ?_)
    · simp [hg, hf']
    · simp [g]
  · refine AlgHom.coe_ringHom_injective (ringHom_ext (fun r ↦ ?_) fun x ↦ ?_)
    · exact (DFunLike.congr_fun h r).trans (hg r).symm
    · have := DFunLike.congr_fun (h' x.1) (X x.2)
      simpa [g] using this
