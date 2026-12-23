import Canon.Lemmas.MatrixFactorization.BaseChangeIso
import Canon.Lemmas.MatrixFactorization.GluePushout
import Canon.Lemmas.MatrixFactorization.RestrictId

/-!
# The projection formula for complexes of graded factorizations

For an injective map `f : κ → ι` of variables, a complex `X` of graded factorizations over the
variables `ι` whose potential lies in the variables `κ`, and a complex `Y` over the variables
`κ`: the tensor product of `X` with the renamed complex `Y`, seen over the variables `κ`, is
the tensor product of `X` seen over the variables `κ` with `Y`.  This is the gluing formula over
a pushout of variable sets (`MatrixFactorization.complexEquiv_glueComplex_of_pushout`) for the
pushout of `f` along the identity; renaming and restriction along the identity are the identity
up to the rewriting of the potential.

## Main results

* `MatrixFactorization.ofEqFunctorIsoRenameFunctorId`: renaming along the identity.
* `MatrixFactorization.complexEquiv_restrict_tensorComplex_rename`: the projection formula.
-/

open CategoryTheory

namespace MatrixFactorization

variable {ι κ : Type} {n : ℕ}

/-- Renaming the variables along the identity is the identity functor, up to the rewriting of
the potential. -/
noncomputable def ofEqFunctorIsoRenameFunctorId {v : MvPolynomial ι ℚ}
    (e : v = MvPolynomial.rename id v) : ofEqFunctor (n := n) e ≅ renameFunctor id n v :=
  NatIso.ofComponents
    (fun M => GradedFactorization.isoBaseChange (MvPolynomial.rename id) (hasDegree_rename_X id)
      e M M (Equiv.refl _) (fun _ => rfl) (fun _ => rfl)
      (fun _ _ => (MvPolynomial.rename_id_apply _).symm))
    (fun φ => GradedFactorization.isoBaseChange_hom_naturality (MvPolynomial.rename id)
      (hasDegree_rename_X id) e (Equiv.refl _) (Equiv.refl _) (fun _ => rfl) (fun _ => rfl)
      (fun _ _ => (MvPolynomial.rename_id_apply _).symm) (fun _ => rfl) (fun _ => rfl)
      (fun _ _ => (MvPolynomial.rename_id_apply _).symm) φ φ
      (fun _ _ => (MvPolynomial.rename_id_apply _).symm))

/-- Rewriting the potential along an equation of a polynomial with itself does not change a
complex. -/
theorem complexEquiv_ofEq_self {v : MvPolynomial ι ℚ} (h : v = v)
    (X : CochainComplex (GradedFactorization ι n v) ℤ) :
    ComplexEquiv (((ofEqFunctor h).mapHomologicalComplex (ComplexShape.up ℤ)).obj X) X :=
  ComplexEquiv.refl X

/-- The tensor product of complexes commutes with the rewriting of the potential of the first
factor. -/
theorem complexEquiv_tensorComplex_ofEq_left {v v' v₂ : MvPolynomial ι ℚ} (e : v = v')
    (e' : v + v₂ = v' + v₂) (X : CochainComplex (GradedFactorization ι n v) ℤ)
    (Y : CochainComplex (GradedFactorization ι n v₂) ℤ) :
    ComplexEquiv
      (tensorComplex (((ofEqFunctor e).mapHomologicalComplex (ComplexShape.up ℤ)).obj X) Y)
      (((ofEqFunctor e').mapHomologicalComplex (ComplexShape.up ℤ)).obj (tensorComplex X Y)) := by
  subst e
  exact ((complexEquiv_ofEq_self rfl X).tensorComplex (ComplexEquiv.refl Y)).trans
    (complexEquiv_ofEq_self e' (tensorComplex X Y)).symm

/-- Two rewritings of the potential followed by the restriction of the variables are one
rewriting followed by the restriction. -/
theorem complexEquiv_ofEq_restrict_ofEq {f : κ → ι} (hf : Function.Injective f)
    {v v' : MvPolynomial ι ℚ} {w : MvPolynomial κ ℚ} (e : v = v')
    (h' : v' = MvPolynomial.rename f w) (h : v = MvPolynomial.rename f w)
    (Z : CochainComplex (GradedFactorization ι n v) ℤ) :
    ComplexEquiv
      (((ofEqFunctor h' ⋙ restrictFunctor f hf n w).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj
        (((ofEqFunctor e).mapHomologicalComplex (ComplexShape.up ℤ)).obj Z))
      (((ofEqFunctor h ⋙ restrictFunctor f hf n w).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj Z) := by
  subst e
  exact ComplexEquiv.refl _

/-- The tensor product with the first factor renamed along the identity is the tensor product,
up to the rewriting of the potential. -/
theorem complexEquiv_tensorComplex_rename_id {v v₂ : MvPolynomial ι ℚ}
    (e' : v + v₂ = MvPolynomial.rename id v + v₂)
    (X : CochainComplex (GradedFactorization ι n v) ℤ)
    (Y : CochainComplex (GradedFactorization ι n v₂) ℤ) :
    ComplexEquiv
      (tensorComplex (((renameFunctor id n v).mapHomologicalComplex (ComplexShape.up ℤ)).obj X)
        Y)
      (((ofEqFunctor e').mapHomologicalComplex (ComplexShape.up ℤ)).obj (tensorComplex X Y)) :=
  have e : v = MvPolynomial.rename id v := (MvPolynomial.rename_id_apply _).symm
  (ComplexEquiv.tensorComplex (ComplexEquiv.of_iso
      ((NatIso.mapHomologicalComplex (ofEqFunctorIsoRenameFunctorId e)
        (ComplexShape.up ℤ)).app X).symm) (ComplexEquiv.refl Y)).trans
    (complexEquiv_tensorComplex_ofEq_left e e' X Y)

/-- Gluing along the identities of the variables is the tensor product, up to the rewriting of the
potential. -/
theorem complexEquiv_glueComplex_id {v v₂ w : MvPolynomial ι ℚ}
    (X : CochainComplex (GradedFactorization ι n v₂) ℤ)
    (Z : CochainComplex (GradedFactorization ι n v) ℤ)
    (h' : MvPolynomial.rename id v + v₂ = MvPolynomial.rename id w) (h : v + v₂ = w) :
    ComplexEquiv (glueComplex id id Function.injective_id X h' Z)
      (((ofEqFunctor h).mapHomologicalComplex (ComplexShape.up ℤ)).obj (tensorComplex Z X)) := by
  have e : v = MvPolynomial.rename id v := (MvPolynomial.rename_id_apply _).symm
  have e' : w = MvPolynomial.rename id w := (MvPolynomial.rename_id_apply _).symm
  obtain ⟨ε⟩ := nonempty_iso_ofEqFunctor_restrictFunctor_id (n := n)
    (h.trans e' : v + v₂ = MvPolynomial.rename id w) h
  unfold glueComplex
  refine (ComplexEquiv.ofEq_restrict Function.injective_id h' ?_).trans
    ((complexEquiv_ofEq_restrict_ofEq Function.injective_id (congrArg (· + v₂) e) h' (h.trans e')
      (tensorComplex Z X)).trans
      (ComplexEquiv.of_iso ((NatIso.mapHomologicalComplex ε (ComplexShape.up ℤ)).app _)))
  exact complexEquiv_tensorComplex_rename_id (congrArg (· + v₂) e) Z X

/-- **The projection formula for complexes of graded factorizations.**  For an injective map
`f : κ → ι` of variables, a complex `X` over the variables `ι` whose potential lies in the
variables `κ` and a complex `Y` over the variables `κ`, the tensor product of `X` with the
renamed complex `Y`, seen over the variables `κ`, is equivalent to the tensor product with `Y`
of the complex `X` seen over the variables `κ`. -/
theorem complexEquiv_restrict_tensorComplex_rename {f : κ → ι} (hf : Function.Injective f)
    {u₁ : MvPolynomial ι ℚ} {w₁ u₀ w : MvPolynomial κ ℚ}
    (X : CochainComplex (GradedFactorization ι n u₁) ℤ)
    (Y : CochainComplex (GradedFactorization κ n u₀) ℤ)
    (hu₁ : u₁ = MvPolynomial.rename f w₁) (hB : w₁ + u₀ = w)
    (hA : u₁ + MvPolynomial.rename f u₀ = MvPolynomial.rename f w) :
    ComplexEquiv
      (((ofEqFunctor hA ⋙ restrictFunctor f hf n w).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj
        (tensorComplex X
          (((renameFunctor f n u₀).mapHomologicalComplex (ComplexShape.up ℤ)).obj Y)))
      (((ofEqFunctor hB).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (tensorComplex
          (((ofEqFunctor hu₁ ⋙ restrictFunctor f hf n w₁).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj X) Y)) := by
  have e₁ : u₁ = MvPolynomial.rename id u₁ := (MvPolynomial.rename_id_apply _).symm
  have hB' : MvPolynomial.rename id w₁ + u₀ = MvPolynomial.rename id w := by
    rw [MvPolynomial.rename_id_apply, MvPolynomial.rename_id_apply]
    exact hB
  have hA' : MvPolynomial.rename id u₁ + MvPolynomial.rename f u₀
      = MvPolynomial.rename f w := by
    rw [← e₁]
    exact hA
  -- renaming `X` along the identity
  refine (complexEquiv_ofEq_restrict_ofEq hf
    (congrArg (· + MvPolynomial.rename f u₀) e₁) hA' hA _).symm.trans ?_
  refine (ComplexEquiv.ofEq_restrict hf hA' (complexEquiv_tensorComplex_rename_id _ X _).symm).trans
    ?_
  -- the gluing formula for the pushout of `f` along the identity
  exact (complexEquiv_glueComplex_of_pushout (n := n) f id f id id hf Function.injective_id
    hf Function.injective_id (fun _ => rfl) (fun x => Or.inl ⟨x, rfl⟩)
    (fun x y h => ⟨y, h.symm⟩) X Y hu₁ hB' hA').trans (complexEquiv_glueComplex_id Y _ hB' hB)

end MatrixFactorization
