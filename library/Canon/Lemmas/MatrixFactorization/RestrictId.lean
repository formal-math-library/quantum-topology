import Canon.Lemmas.MatrixFactorization.RestrictComp

/-!
# Restriction of the variables along the identity

Restricting a graded factorization over the polynomial ring in the variables `κ` along the
identity of `κ` gives the factorization back: no variable lies outside the image of the
identity, so the basis of the restriction is the basis of the factorization, and the
isomorphism is the identity of the underlying module.

## Main definitions

* `MatrixFactorization.GradedFactorization.restrictIdIso`: the isomorphism for one graded
  factorization.

## Main results

* `MatrixFactorization.nonempty_iso_ofEqFunctor_restrictFunctor_id`: restriction along the
  identity is the identity functor, up to the rewriting of the potential.
-/

open CategoryTheory

namespace MatrixFactorization

variable {κ : Type} {n : ℕ}

/-- The identity of a module over the polynomial ring in the variables `κ`, from its restriction
along the identity of `κ`. -/
noncomputable def restrictIdLinearMap (N : Type) [AddCommGroup N] [Module (MvPolynomial κ ℚ) N] :
    RestrictVariables (id : κ → κ) N →ₗ[MvPolynomial κ ℚ] N where
  toFun x := x
  map_add' _ _ := rfl
  map_smul' p x := by
    have h : ∀ y : N, MvPolynomial.rename (id : κ → κ) p • y = p • y := fun y => by
      rw [MvPolynomial.rename_id_apply]
    exact h x

/-- No variable lies outside the image of the identity. -/
instance isEmpty_compl_range_id : IsEmpty {i // i ∉ Set.range (id : κ → κ)} :=
  ⟨fun x => x.2 ⟨x.1, rfl⟩⟩

/-- The basis of a module restricted along the identity is the basis of the module. -/
theorem restrictBasis_id_apply {N G : Type} [AddCommGroup N] [Module (MvPolynomial κ ℚ) N]
    (c : Module.Basis G (MvPolynomial κ ℚ) N) (g : G)
    (m : {i // i ∉ Set.range (id : κ → κ)} →₀ ℕ) :
    restrictIdLinearMap N (restrictBasis Function.injective_id c (g, m)) = c g := by
  obtain rfl : m = 0 := Subsingleton.elim _ _
  rw [restrictBasis_apply, splitVariables_symm_monomial_one, Finsupp.mapDomain_zero]
  exact one_smul _ _

/-- **Restriction along the identity**, for one graded factorization: it is the factorization
itself, by the identity of the underlying module. -/
noncomputable def GradedFactorization.restrictIdIso {w w' : MvPolynomial κ ℚ}
    (M : GradedFactorization κ n w') (h : w' = MvPolynomial.rename id w) (h' : w' = w) :
    (M.ofEq h).restrict id Function.injective_id ≅ M.ofEq h' :=
  GradedFactorization.isoOfBasisEquiv (M := (M.ofEq h).restrict id Function.injective_id)
    (N := M.ofEq h') (restrictIdLinearMap M.carrier) (Equiv.prodUnique M.Gen _)
    (fun x => restrictBasis_id_apply M.basis x.1 x.2)
    (fun _ => rfl)
    (fun x => by
      show M.deg x.1 = M.deg x.1 + 2 * ((Finsupp.degree x.2 : ℕ) : ℤ)
      rw [show x.2 = 0 from Subsingleton.elim _ _, map_zero]
      simp)
    (fun _ => rfl)

/-- **Restriction along the identity** is the identity functor, up to the rewriting of the
potential. -/
theorem nonempty_iso_ofEqFunctor_restrictFunctor_id {w w' : MvPolynomial κ ℚ}
    (h : w' = MvPolynomial.rename id w) (h' : w' = w) :
    Nonempty (ofEqFunctor h ⋙ restrictFunctor id Function.injective_id n w ≅ ofEqFunctor h') :=
  ⟨NatIso.ofComponents (fun M => M.restrictIdIso h h') fun _ =>
    Subtype.ext (LinearMap.ext fun _ => rfl)⟩

end MatrixFactorization
