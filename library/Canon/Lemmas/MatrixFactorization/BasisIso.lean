import Canon.Lemmas.MatrixFactorization.TensorIso

/-!
# Isomorphisms of graded factorizations from maps of bases

A linear map between the modules of two graded factorizations that takes every element of the
homogeneous basis of the first to an element of the homogeneous basis of the second, of the same
parity and degree, preserves parity and has degree `0`
(`MatrixFactorization.isGradedMap_of_apply_basis`).  If moreover the elements of the two bases
correspond bijectively and the map commutes with the differentials, it is an isomorphism of
graded factorizations.  Most comparison isomorphisms between constructions on graded
factorizations (restrictions, base changes, tensor products, direct sums) are of this kind.

## Main definitions

* `MatrixFactorization.GradedFactorization.isoOfBasisEquiv`: the isomorphism of graded
  factorizations given by such a map.
-/

open CategoryTheory

namespace MatrixFactorization

variable {ι : Type}

namespace GradedFactorization

variable {n : ℕ} {w : MvPolynomial ι ℚ}

/-- A linear map between the modules of two graded factorizations that commutes with the
differentials and takes the basis of the first to the basis of the second, along a bijection of
the index sets that keeps parities and degrees, is an isomorphism of graded factorizations. -/
noncomputable def isoOfBasisEquiv {M N : GradedFactorization ι n w}
    (f : M.carrier →ₗ[MvPolynomial ι ℚ] N.carrier) (σ : M.Gen ≃ N.Gen)
    (hf : ∀ g, f (M.basis g) = N.basis (σ g)) (hp : ∀ g, N.parity (σ g) = M.parity g)
    (hdeg : ∀ g, N.deg (σ g) = M.deg g) (hd : ∀ x, f (M.d x) = N.d (f x)) : M ≅ N :=
  have hinv : ∀ h, N.basis.constr ℕ (fun h => M.basis (σ.symm h)) (N.basis h)
      = M.basis (σ.symm h) := fun h => N.basis.constr_basis ℕ _ h
  have hleft : N.basis.constr ℕ (fun h => M.basis (σ.symm h)) ∘ₗ f = LinearMap.id :=
    M.basis.ext fun g => by
      rw [LinearMap.comp_apply, hf, hinv, Equiv.symm_apply_apply, LinearMap.id_apply]
  have hright : f ∘ₗ N.basis.constr ℕ (fun h => M.basis (σ.symm h)) = LinearMap.id :=
    N.basis.ext fun h => by
      rw [LinearMap.comp_apply, hinv, hf, Equiv.apply_symm_apply, LinearMap.id_apply]
  { hom := ⟨f, isGradedMap_of_apply_basis σ hf hp hdeg, LinearMap.ext hd⟩
    inv := ⟨N.basis.constr ℕ fun h => M.basis (σ.symm h),
      isGradedMap_of_apply_basis σ.symm hinv
        (fun h => by rw [← hp, Equiv.apply_symm_apply])
        (fun h => by rw [← hdeg, Equiv.apply_symm_apply]),
      LinearMap.ext fun y => by
        have hy : f (N.basis.constr ℕ (fun h => M.basis (σ.symm h)) y) = y :=
          LinearMap.congr_fun hright y
        have h1 : N.basis.constr ℕ (fun h => M.basis (σ.symm h))
            (f (M.d (N.basis.constr ℕ (fun h => M.basis (σ.symm h)) y)))
            = M.d (N.basis.constr ℕ (fun h => M.basis (σ.symm h)) y) :=
          LinearMap.congr_fun hleft _
        rw [LinearMap.comp_apply, LinearMap.comp_apply, ← h1, hd, hy]⟩
    hom_inv_id := Subtype.ext hleft
    inv_hom_id := Subtype.ext hright }

/-- The underlying map of the isomorphism made from a map of bases. -/
@[simp]
theorem isoOfBasisEquiv_hom_val {M N : GradedFactorization ι n w}
    (f : M.carrier →ₗ[MvPolynomial ι ℚ] N.carrier) (σ : M.Gen ≃ N.Gen)
    (hf : ∀ g, f (M.basis g) = N.basis (σ g)) (hp : ∀ g, N.parity (σ g) = M.parity g)
    (hdeg : ∀ g, N.deg (σ g) = M.deg g) (hd : ∀ x, f (M.d x) = N.d (f x)) :
    (isoOfBasisEquiv f σ hf hp hdeg hd).hom.1 = f :=
  rfl

/-- Two homomorphisms of graded factorizations are equal when their underlying maps agree on
every element. -/
theorem hom_ext_apply {M N : GradedFactorization ι n w} {φ ψ : M ⟶ N}
    (h : ∀ x, φ.1 x = ψ.1 x) : φ = ψ :=
  Subtype.ext (LinearMap.ext h)

end GradedFactorization

end MatrixFactorization
