import Canon.Lemmas.Homology.DoubleIso
import Canon.Lemmas.MatrixFactorization.BaseChangeIso
import Canon.Lemmas.MatrixFactorization.MatrixForm

/-!
# The complex of two Koszul factorizations of rank one

For polynomials `α`, `β`, `γ` the Koszul factorizations `{α β, γ}` and `{α, β γ}` have the same
potential `α β γ`, and the diagonal maps `(β, 1) : {α β, γ} → {α, β γ}` and
`(1, β) : {α, β γ} → {α β, γ}` are homomorphisms.  The complexes of two terms that they form,
with the grading shifts of the complex of a crossing, are the first tensor factors of the normal
forms of the complexes of a positive and of a negative crossing.  This file defines them over any
polynomial ring and shows that a base change takes them to the complexes of the images of `α`,
`β`, `γ`.

* `MatrixFactorization.koszulRowZero`, `koszulRowOne`: the factorizations `{α β, γ}`,
  `{α, β γ}`.
* `MatrixFactorization.koszulRowChiZero`, `koszulRowChiOne`: the maps `(β, 1)` and `(1, β)`.
* `MatrixFactorization.koszulRowComplex`: the complex of two terms.
* `MatrixFactorization.nonempty_iso_baseChange_koszulRowComplex`: its base change.
-/

open CategoryTheory

namespace MatrixFactorization

variable {ι κ : Type} (n : ℕ) {α β γ : MvPolynomial ι ℚ}
  (hα : HasDegree α (2 * n - 2)) (hβ : HasDegree β 2) (hγ : HasDegree γ 2)

/-- The Koszul factorization `{α β, γ}` of the potential `α β γ`. -/
noncomputable def koszulRowZero : GradedFactorization ι n (α * (β * γ)) :=
  (koszul n (α * β) γ (2 * n) ((hα.mul hβ).congr (by ring)) (hγ.congr (by ring))).ofEq
    (mul_assoc _ _ _)

/-- The Koszul factorization `{α, β γ}` of the potential `α β γ`. -/
noncomputable def koszulRowOne : GradedFactorization ι n (α * (β * γ)) :=
  (koszul n α (β * γ) (2 * n - 2) hα ((hβ.mul hγ).congr (by ring))).ofEq rfl

/-- The map `(β, 1) : {α β, γ} → {α, β γ}`: multiplication by `β` on the basis element of
parity `0`, the identity on the other.  With the grading shifts of the complex of a positive
crossing it has degree `0`. -/
noncomputable def koszulRowChiZero :
    (koszulRowZero n hα hβ hγ).gradingShift (1 - n)
      ⟶ (koszulRowOne n hα hβ hγ).gradingShift (-1 + -n) :=
  koszulHom n _ _ _ _ _ _ (1 - n) (-1 + -n) β 1 (hβ.congr (by ring))
    (HasDegree.one.congr (by ring)) (by ring) (by ring)

/-- The map `(1, β) : {α, β γ} → {α β, γ}`: the identity on the basis element of parity `0`,
multiplication by `β` on the other.  With the grading shifts of the complex of a negative
crossing it has degree `0`. -/
noncomputable def koszulRowChiOne :
    (koszulRowOne n hα hβ hγ).gradingShift (-1 + n)
      ⟶ (koszulRowZero n hα hβ hγ).gradingShift (n - 1) :=
  koszulHom n _ _ _ _ _ _ (-1 + n) (n - 1) 1 β (HasDegree.one.congr (by ring))
    (hβ.congr (by ring)) (by ring) (by ring)

/-- The complex of the two Koszul factorizations `{α β, γ}` and `{α, β γ}`: for `positive` it is
`{α β, γ} → {α, β γ}` with the map `(β, 1)`, in cohomological degrees `0` and `1`, and
otherwise `{α, β γ} → {α β, γ}` with the map `(1, β)`, in cohomological degrees `-1` and `0`,
with the grading shifts of the complex of a positive and of a negative crossing. -/
noncomputable def koszulRowComplex (positive : Bool) :
    CochainComplex (GradedFactorization ι n (α * (β * γ))) ℤ :=
  if positive then
    HomologicalComplex.double (koszulRowChiZero n hα hβ hγ)
      (show (ComplexShape.up ℤ).Rel 0 1 by simp)
  else
    HomologicalComplex.double (koszulRowChiOne n hα hβ hγ)
      (show (ComplexShape.up ℤ).Rel (-1) 0 by simp)

section BaseChange

variable (ψ : MvPolynomial ι ℚ →ₐ[ℚ] MvPolynomial κ ℚ)
  (hψ : ∀ i, HasDegree (ψ (MvPolynomial.X i)) 2)

/-- A Koszul factorization of rank one, with its potential rewritten and its grading shifted, is
isomorphic to the base change of one over other variables as soon as its two entries are the
images of the entries of the other. -/
noncomputable def koszulIsoBaseChange {a b w : MvPolynomial ι ℚ} {a' b' w' : MvPolynomial κ ℚ}
    {k : ℤ} (ha : HasDegree a k) (hb : HasDegree b (2 * (n + 1) - k)) (ha' : HasDegree a' k)
    (hb' : HasDegree b' (2 * (n + 1) - k)) (h : a * b = w) (h' : a' * b' = w') (j : ℤ)
    (hw : w' = ψ w) (e₁ : a' = ψ a) (e₂ : b' = ψ b) :
    (ofEqFunctor hw).obj (((koszul n a' b' k ha' hb').ofEq h').gradingShift j) ≅
      (((koszul n a b k ha hb).ofEq h).gradingShift j).baseChange ψ hψ :=
  GradedFactorization.isoBaseChange ψ hψ hw (((koszul n a b k ha hb).ofEq h).gradingShift j)
    (((koszul n a' b' k ha' hb').ofEq h').gradingShift j) (Equiv.refl (Fin 2)) (fun _ => rfl)
    (fun _ => rfl) (by
      subst e₁ e₂
      intro (g : Fin 2) (g' : Fin 2)
      refine (basisFun_repr_toLin'_basisFun !![0, ψ b; ψ a, 0] g g').trans ?_
      refine Eq.trans ?_ (congrArg ψ (basisFun_repr_toLin'_basisFun !![0, b; a, 0] g g')).symm
      fin_cases g <;> fin_cases g' <;> simp)

/-- The isomorphisms of Koszul factorizations of rank one with base changes carry a diagonal
homomorphism to the base change of a diagonal homomorphism, as soon as its two entries are the
images of the entries of the other. -/
theorem koszulIsoBaseChange_hom_naturality {a b a₂ b₂ w : MvPolynomial ι ℚ}
    {a' b' a₂' b₂' w' : MvPolynomial κ ℚ} {k k₂ : ℤ} (ha : HasDegree a k)
    (hb : HasDegree b (2 * (n + 1) - k)) (ha₂ : HasDegree a₂ k₂)
    (hb₂ : HasDegree b₂ (2 * (n + 1) - k₂)) (ha' : HasDegree a' k)
    (hb' : HasDegree b' (2 * (n + 1) - k)) (ha₂' : HasDegree a₂' k₂)
    (hb₂' : HasDegree b₂' (2 * (n + 1) - k₂)) (h : a * b = w) (h₂ : a₂ * b₂ = w)
    (h' : a' * b' = w') (h₂' : a₂' * b₂' = w') (j j₂ : ℤ) (u v : MvPolynomial ι ℚ)
    (hu : HasDegree u (j - j₂)) (hv : HasDegree v (j - j₂ + (k₂ - k))) (c₁ : a * v = u * a₂)
    (c₂ : b * u = v * b₂) (u' v' : MvPolynomial κ ℚ) (hu' : HasDegree u' (j - j₂))
    (hv' : HasDegree v' (j - j₂ + (k₂ - k))) (c₁' : a' * v' = u' * a₂') (c₂' : b' * u' = v' * b₂')
    (hw : w' = ψ w) (e₁ : a' = ψ a) (e₂ : b' = ψ b) (e₃ : a₂' = ψ a₂) (e₄ : b₂' = ψ b₂)
    (eu : u' = ψ u) (ev : v' = ψ v) :
    (ofEqFunctor hw).map (koszulHom n ha' hb' ha₂' hb₂' h' h₂' j j₂ u' v' hu' hv' c₁' c₂') ≫
        (koszulIsoBaseChange n ψ hψ ha₂ hb₂ ha₂' hb₂' h₂ h₂' j₂ hw e₃ e₄).hom =
      (koszulIsoBaseChange n ψ hψ ha hb ha' hb' h h' j hw e₁ e₂).hom ≫
        GradedFactorization.baseChangeMap ψ hψ
          (koszulHom n ha hb ha₂ hb₂ h h₂ j j₂ u v hu hv c₁ c₂) :=
  Subtype.ext (GradedFactorization.reindex_repr_comp ψ
    (M₁ := ((koszul n a b k ha hb).ofEq h).gradingShift j)
    (M₂ := ((koszul n a₂ b₂ k₂ ha₂ hb₂).ofEq h₂).gradingShift j₂)
    (N₁ := ((koszul n a' b' k ha' hb').ofEq h').gradingShift j)
    (N₂ := ((koszul n a₂' b₂' k₂ ha₂' hb₂').ofEq h₂').gradingShift j₂)
    (Equiv.refl (Fin 2)) (Equiv.refl (Fin 2)) (Matrix.toLin' !![u, 0; 0, v])
    (Matrix.toLin' !![u', 0; 0, v']) (by
      subst eu ev
      intro (g : Fin 2) (g' : Fin 2)
      refine (basisFun_repr_toLin'_basisFun !![ψ u, 0; 0, ψ v] g g').trans ?_
      refine Eq.trans ?_ (congrArg ψ (basisFun_repr_toLin'_basisFun !![u, 0; 0, v] g g')).symm
      fin_cases g <;> fin_cases g' <;> simp))

/-- **Base change of the complex of two Koszul factorizations of rank one.**  The base change of
the complex of `{α β, γ}` and `{α, β γ}` along a homomorphism `ψ` of polynomial algebras is the
complex of `{α' β', γ'}` and `{α', β' γ'}` for the images `α'`, `β'`, `γ'` of `α`, `β`, `γ`. -/
theorem nonempty_iso_baseChange_koszulRowComplex (positive : Bool) {α' β' γ' : MvPolynomial κ ℚ}
    (hα' : HasDegree α' (2 * n - 2)) (hβ' : HasDegree β' 2) (hγ' : HasDegree γ' 2)
    (eα : α' = ψ α) (eβ : β' = ψ β) (eγ : γ' = ψ γ) (hw : α' * (β' * γ') = ψ (α * (β * γ))) :
    Nonempty (((ofEqFunctor hw).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (koszulRowComplex n hα' hβ' hγ' positive) ≅
      ((baseChangeFunctor ψ hψ n (α * (β * γ))).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (koszulRowComplex n hα hβ hγ positive)) := by
  cases positive
  · exact ⟨(HomologicalComplex.doubleIsoMap (ofEqFunctor hw) (koszulRowChiOne n hα' hβ' hγ')
        (show (ComplexShape.up ℤ).Rel (-1) 0 by simp) (by decide)
        ((ofEqFunctor hw).map (koszulRowChiOne n hα' hβ' hγ')) (Iso.refl _) (Iso.refl _)
        (by simp)).symm ≪≫
      HomologicalComplex.doubleIsoMap (baseChangeFunctor ψ hψ n (α * (β * γ)))
        (koszulRowChiOne n hα hβ hγ) (show (ComplexShape.up ℤ).Rel (-1) 0 by simp) (by decide)
        ((ofEqFunctor hw).map (koszulRowChiOne n hα' hβ' hγ'))
        (koszulIsoBaseChange n ψ hψ _ _ _ _ _ _ _ hw eα (by rw [eβ, eγ, map_mul]))
        (koszulIsoBaseChange n ψ hψ _ _ _ _ _ _ _ hw (by rw [eα, eβ, map_mul]) eγ)
        (koszulIsoBaseChange_hom_naturality n ψ hψ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
          _ _ _ _ hw _ _ _ _ (map_one ψ).symm eβ).symm⟩
  · exact ⟨(HomologicalComplex.doubleIsoMap (ofEqFunctor hw) (koszulRowChiZero n hα' hβ' hγ')
        (show (ComplexShape.up ℤ).Rel 0 1 by simp) (by decide)
        ((ofEqFunctor hw).map (koszulRowChiZero n hα' hβ' hγ')) (Iso.refl _) (Iso.refl _)
        (by simp)).symm ≪≫
      HomologicalComplex.doubleIsoMap (baseChangeFunctor ψ hψ n (α * (β * γ)))
        (koszulRowChiZero n hα hβ hγ) (show (ComplexShape.up ℤ).Rel 0 1 by simp) (by decide)
        ((ofEqFunctor hw).map (koszulRowChiZero n hα' hβ' hγ'))
        (koszulIsoBaseChange n ψ hψ _ _ _ _ _ _ _ hw (by rw [eα, eβ, map_mul]) eγ)
        (koszulIsoBaseChange n ψ hψ _ _ _ _ _ _ _ hw eα (by rw [eβ, eγ, map_mul]))
        (koszulIsoBaseChange_hom_naturality n ψ hψ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
          _ _ _ _ hw _ _ _ _ eβ (map_one ψ).symm).symm⟩

end BaseChange

end MatrixFactorization
