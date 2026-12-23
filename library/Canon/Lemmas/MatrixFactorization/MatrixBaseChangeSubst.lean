import Canon.Lemmas.MatrixFactorization.MatrixRepComp
import Mathlib.LinearAlgebra.Matrix.Reindex

/-!
# Base change along changes of variables followed by a matrix representation

The base change of a graded factorization along two homomorphisms `φ₁`, `φ₂` of polynomial
algebras, followed by the base change along a graded matrix representation `ρ`, is the base
change along any representation `ρ'` that agrees with `ρ ∘ φ₂ ∘ φ₁` on the variables, up to a
bijection of the index sets that keeps the degrees.  The isomorphism is strict: it takes the
generator at `(g, c)` to the generator at `(g, e c)`.  It is natural in the graded factorization
and compatible with the homomorphisms given by intertwining matrices that correspond under the
bijections.

## Main definitions

* `MatrixFactorization.GradedFactorization.matBaseChangeSubstIso`: the isomorphism.
-/

open CategoryTheory

namespace MatrixFactorization

variable {ι ι₁ ι₂ κ : Type} {n : ℕ} {w : MvPolynomial ι ℚ} {w' : MvPolynomial κ ℚ}

namespace GradedFactorization

/-- The matrix of the homomorphism of base changes induced by a homomorphism of graded
factorizations is the image of its matrix under the change of variables. -/
theorem baseChangeMap_repr (ψ : MvPolynomial ι ℚ →ₐ[ℚ] MvPolynomial κ ℚ)
    (hψ : ∀ i, HasDegree (ψ (MvPolynomial.X i)) 2) {M N : GradedFactorization ι n w}
    (f : M ⟶ N) (g : M.Gen) (g' : N.Gen) :
    (N.baseChange ψ hψ).basis.repr ((baseChangeMap ψ hψ f).1 ((M.baseChange ψ hψ).basis g)) g'
      = ψ (N.basis.repr (f.1 (M.basis g)) g') := by
  show (Finsupp.basisSingleOne (R := MvPolynomial κ ℚ) (ι := N.Gen)).repr
      (baseChangeLinearMap ψ M.basis N.basis f.1
        ((Finsupp.basisSingleOne (R := MvPolynomial κ ℚ) (ι := M.Gen)) g)) g' = _
  rw [Finsupp.coe_basisSingleOne, baseChangeLinearMap_single, Finsupp.basisSingleOne_repr]
  rfl

/-- If a representation `ρ'` agrees with `ρ ∘ φ₂ ∘ φ₁` on the variables, up to a bijection `e`
of the index sets, it does so on every polynomial. -/
theorem toAlgHom_apply_equiv_of_forall_X (φ₁ : MvPolynomial ι ℚ →ₐ[ℚ] MvPolynomial ι₁ ℚ)
    (φ₂ : MvPolynomial ι₁ ℚ →ₐ[ℚ] MvPolynomial ι₂ ℚ)
    (ρ : MatRep ι₂ κ (φ₂ (φ₁ w)) w') (ρ' : MatRep ι κ w w') (e : ρ.C ≃ ρ'.C)
    (hX : ∀ i c c', ρ'.toAlgHom (MvPolynomial.X i) (e c) (e c')
      = ρ.toAlgHom (φ₂ (φ₁ (MvPolynomial.X i))) c c')
    (p : MvPolynomial ι ℚ) (c c' : ρ.C) :
    ρ'.toAlgHom p (e c) (e c') = ρ.toAlgHom (φ₂ (φ₁ p)) c c' := by
  have h : ((Matrix.reindexAlgEquiv ℚ (MvPolynomial κ ℚ) e.symm).toAlgHom.comp ρ'.toAlgHom)
      = ρ.toAlgHom.comp (φ₂.comp φ₁) := by
    refine MvPolynomial.algHom_ext fun i => Matrix.ext fun c c' => ?_
    exact hX i c c'
  exact congrFun (congrFun (DFunLike.congr_fun h p) c) c'

/-- If the representation `ρ'` is `ρ ∘ φ₂ ∘ φ₁` up to the bijection `e` of the index sets, the
base change along `φ₁`, then `φ₂`, then `ρ` is the base change along `ρ'`: the generator
`(g, c)` goes to `(g, e c)`. -/
noncomputable def matBaseChangeSubstIso (φ₁ : MvPolynomial ι ℚ →ₐ[ℚ] MvPolynomial ι₁ ℚ)
    (hφ₁ : ∀ i, HasDegree (φ₁ (MvPolynomial.X i)) 2)
    (φ₂ : MvPolynomial ι₁ ℚ →ₐ[ℚ] MvPolynomial ι₂ ℚ)
    (hφ₂ : ∀ i, HasDegree (φ₂ (MvPolynomial.X i)) 2)
    (ρ : MatRep ι₂ κ (φ₂ (φ₁ w)) w') (ρ' : MatRep ι κ w w') (e : ρ.C ≃ ρ'.C)
    (hdeg : ∀ c, ρ'.deg (e c) = ρ.deg c)
    (hX : ∀ i c c', ρ'.toAlgHom (MvPolynomial.X i) (e c) (e c')
      = ρ.toAlgHom (φ₂ (φ₁ (MvPolynomial.X i))) c c')
    (M : GradedFactorization ι n w) :
    ((M.baseChange φ₁ hφ₁).baseChange φ₂ hφ₂).matBaseChange ρ ≅ M.matBaseChange ρ' :=
  isoOfBasisEquiv
    ((((M.baseChange φ₁ hφ₁).baseChange φ₂ hφ₂).matBaseChange ρ).basis.equiv
      (M.matBaseChange ρ').basis ((Equiv.refl M.Gen).prodCongr e)).toLinearMap
    ((Equiv.refl M.Gen).prodCongr e)
    (fun g => Module.Basis.equiv_apply _ _ _ _)
    (fun _ => rfl)
    (fun g => congrArg (M.deg g.1 + ·) (hdeg g.2))
    (fun x => basisEquiv_comm _ _ _ _ _ _ _ _ (by
      rintro ⟨g, a⟩ ⟨g', a'⟩
      refine (matBaseChange_repr_d ρ' M g g' (e a) (e a')).trans ?_
      refine Eq.trans ?_ (matBaseChange_repr_d ρ ((M.baseChange φ₁ hφ₁).baseChange φ₂ hφ₂)
        g g' a a').symm
      rw [baseChange_repr_d φ₂ hφ₂ (M.baseChange φ₁ hφ₁) g g', baseChange_repr_d φ₁ hφ₁ M g g']
      exact toAlgHom_apply_equiv_of_forall_X φ₁ φ₂ ρ ρ' e hX _ a' a) x)

/-- The isomorphism `matBaseChangeSubstIso` is natural in the graded factorization. -/
theorem matBaseChangeSubstIso_hom_naturality (φ₁ : MvPolynomial ι ℚ →ₐ[ℚ] MvPolynomial ι₁ ℚ)
    (hφ₁ : ∀ i, HasDegree (φ₁ (MvPolynomial.X i)) 2)
    (φ₂ : MvPolynomial ι₁ ℚ →ₐ[ℚ] MvPolynomial ι₂ ℚ)
    (hφ₂ : ∀ i, HasDegree (φ₂ (MvPolynomial.X i)) 2)
    (ρ : MatRep ι₂ κ (φ₂ (φ₁ w)) w') (ρ' : MatRep ι κ w w') (e : ρ.C ≃ ρ'.C)
    (hdeg : ∀ c, ρ'.deg (e c) = ρ.deg c)
    (hX : ∀ i c c', ρ'.toAlgHom (MvPolynomial.X i) (e c) (e c')
      = ρ.toAlgHom (φ₂ (φ₁ (MvPolynomial.X i))) c c')
    {M N : GradedFactorization ι n w} (f : M ⟶ N) :
    matBaseChangeMap ρ (baseChangeMap φ₂ hφ₂ (baseChangeMap φ₁ hφ₁ f))
        ≫ (matBaseChangeSubstIso φ₁ hφ₁ φ₂ hφ₂ ρ ρ' e hdeg hX N).hom
      = (matBaseChangeSubstIso φ₁ hφ₁ φ₂ hφ₂ ρ ρ' e hdeg hX M).hom ≫ matBaseChangeMap ρ' f := by
  refine Subtype.ext (LinearMap.ext fun x => ?_)
  refine basisEquiv_comm (((M.baseChange φ₁ hφ₁).baseChange φ₂ hφ₂).matBaseChange ρ).basis
    (((N.baseChange φ₁ hφ₁).baseChange φ₂ hφ₂).matBaseChange ρ).basis (M.matBaseChange ρ').basis
    (N.matBaseChange ρ').basis ((Equiv.refl M.Gen).prodCongr e) ((Equiv.refl N.Gen).prodCongr e)
    (matBaseChangeMap ρ (baseChangeMap φ₂ hφ₂ (baseChangeMap φ₁ hφ₁ f))).1
    (matBaseChangeMap ρ' f).1 ?_ x
  rintro ⟨g, a⟩ ⟨g', a'⟩
  refine (matBaseChangeMap_repr ρ' f g g' (e a) (e a')).trans ?_
  refine Eq.trans ?_ (matBaseChangeMap_repr ρ (baseChangeMap φ₂ hφ₂ (baseChangeMap φ₁ hφ₁ f))
    g g' a a').symm
  rw [baseChangeMap_repr φ₂ hφ₂ (baseChangeMap φ₁ hφ₁ f) g g', baseChangeMap_repr φ₁ hφ₁ f g g']
  exact toAlgHom_apply_equiv_of_forall_X φ₁ φ₂ ρ ρ' e hX _ a' a

/-- The isomorphisms `matBaseChangeSubstIso` commute with the homomorphisms given by
intertwining matrices that correspond under the bijections of the index sets. -/
theorem matBaseChangeSubstIso_hom_comm (φ₁ : MvPolynomial ι ℚ →ₐ[ℚ] MvPolynomial ι₁ ℚ)
    (hφ₁ : ∀ i, HasDegree (φ₁ (MvPolynomial.X i)) 2)
    (φ₂ : MvPolynomial ι₁ ℚ →ₐ[ℚ] MvPolynomial ι₂ ℚ)
    (hφ₂ : ∀ i, HasDegree (φ₂ (MvPolynomial.X i)) 2)
    {ρ₁ ρ₂ : MatRep ι₂ κ (φ₂ (φ₁ w)) w'} {ρ₁' ρ₂' : MatRep ι κ w w'} (e₁ : ρ₁.C ≃ ρ₁'.C)
    (e₂ : ρ₂.C ≃ ρ₂'.C)
    (hdeg₁ : ∀ c, ρ₁'.deg (e₁ c) = ρ₁.deg c) (hdeg₂ : ∀ c, ρ₂'.deg (e₂ c) = ρ₂.deg c)
    (hX₁ : ∀ i c c', ρ₁'.toAlgHom (MvPolynomial.X i) (e₁ c) (e₁ c')
      = ρ₁.toAlgHom (φ₂ (φ₁ (MvPolynomial.X i))) c c')
    (hX₂ : ∀ i c c', ρ₂'.toAlgHom (MvPolynomial.X i) (e₂ c) (e₂ c')
      = ρ₂.toAlgHom (φ₂ (φ₁ (MvPolynomial.X i))) c c')
    (Φ : ρ₁ ⟶ ρ₂) (Φ' : ρ₁' ⟶ ρ₂')
    (hΦ : ∀ c' c, Φ'.1 (e₂ c') (e₁ c) = Φ.1 c' c) (M : GradedFactorization ι n w) :
    matBaseChangeHom Φ ((M.baseChange φ₁ hφ₁).baseChange φ₂ hφ₂)
        ≫ (matBaseChangeSubstIso φ₁ hφ₁ φ₂ hφ₂ ρ₂ ρ₂' e₂ hdeg₂ hX₂ M).hom
      = (matBaseChangeSubstIso φ₁ hφ₁ φ₂ hφ₂ ρ₁ ρ₁' e₁ hdeg₁ hX₁ M).hom
        ≫ matBaseChangeHom Φ' M := by
  classical
  refine Subtype.ext (LinearMap.ext fun x => ?_)
  refine basisEquiv_comm (((M.baseChange φ₁ hφ₁).baseChange φ₂ hφ₂).matBaseChange ρ₁).basis
    (((M.baseChange φ₁ hφ₁).baseChange φ₂ hφ₂).matBaseChange ρ₂).basis
    (M.matBaseChange ρ₁').basis (M.matBaseChange ρ₂').basis
    ((Equiv.refl M.Gen).prodCongr e₁) ((Equiv.refl M.Gen).prodCongr e₂)
    (matBaseChangeHom Φ ((M.baseChange φ₁ hφ₁).baseChange φ₂ hφ₂)).1
    (matBaseChangeHom Φ' M).1 ?_ x
  rintro ⟨g, a⟩ ⟨g', a'⟩
  refine (matBaseChangeHom_repr Φ' M g g' (e₁ a) (e₂ a')).trans ?_
  refine Eq.trans ?_ (matBaseChangeHom_repr Φ ((M.baseChange φ₁ hφ₁).baseChange φ₂ hφ₂)
    g g' a a').symm
  rw [hΦ]
  congr

end GradedFactorization

end MatrixFactorization
