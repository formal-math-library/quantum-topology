import Canon.Lemmas.MatrixFactorization.GlueModel
import Canon.Lemmas.MatrixFactorization.MatrixRepComp

/-!
# Dictionaries for gluing, through matrix representations

Fix a graded factorization `X`.  Its base changes along graded matrix representations form a
functor from the category of representations to the homotopy category of graded
factorizations (`repHmfFunctor`).  Suppose that gluing to each summand of a split complex `X₀`
is, up to homotopy, the base change along a representation `σ t₀`, naturally in the graded
factorization that is glued, and that the entries of the differential of `X₀` correspond to
homomorphisms `Ψ t₀ t₀'` of these representations.  Then composition with the `σ t₀` and the
`Ψ t₀ t₀'` form a dictionary for the gluing to `X₀`, between the functors `repHmfFunctor X`
(`GlueDictionary.ofRep`).

## Main definitions

* `MatrixFactorization.repHmfFunctor`: the base changes of a fixed graded factorization, as a
  functor of the representation, with values in the homotopy category.
* `MatrixFactorization.GlueDictionary.ofRep`: the dictionary given by representations.
-/

open CategoryTheory

namespace MatrixFactorization

variable {ι₀ κ μ lam : Type} {n : ℕ} {w₀ : MvPolynomial ι₀ ℚ} {w₁ : MvPolynomial μ ℚ}
  {u₀ : MvPolynomial lam ℚ} {w : MvPolynomial κ ℚ}

/-- The base changes of a fixed graded factorization `X` along the graded matrix
representations that take its potential to `w`, as a functor of the representation with values
in the homotopy category. -/
noncomputable def repHmfFunctor (X : GradedFactorization ι₀ n w₀) (w : MvPolynomial κ ℚ) :
    MatRep ι₀ κ w₀ w ⥤ hmfAll κ n w :=
  (matBaseChangeBifunctor ι₀ κ w₀ w n).flip.obj X ⋙ toHmfAll κ n w

/-- The base change of a fixed graded factorization is additive in the representation. -/
instance (X : GradedFactorization ι₀ n w₀) (w : MvPolynomial κ ℚ) :
    (repHmfFunctor X w).Additive := by
  unfold repHmfFunctor
  infer_instance

/-- The homomorphism of base changes given by the zero homomorphism of representations is
zero. -/
theorem matBaseChangeHom_zero (ρ ρ' : MatRep ι₀ κ w₀ w) (N : GradedFactorization ι₀ n w₀) :
    matBaseChangeHom (0 : ρ ⟶ ρ') N = 0 :=
  ((matBaseChangeBifunctor ι₀ κ w₀ w n).flip.obj N).map_zero ρ ρ'

section Dictionary

variable {X₀ : CochainComplex (GradedFactorization lam n u₀) ℤ} {T₀ : Type} [Fintype T₀]
  (S₀ : Splitting X₀ T₀) (k : μ → lam) (f₀ : κ → lam) (hf₀ : Function.Injective f₀)
  (hB : MvPolynomial.rename k w₁ + u₀ = MvPolynomial.rename f₀ w)
  (X : GradedFactorization ι₀ n w₀) (σ : T₀ → MatRep μ κ w₁ w) (Ψ : ∀ t₀ t₀', σ t₀ ⟶ σ t₀')
  (η : ∀ t₀, glueFunctor k f₀ hf₀ hB (S₀.obj t₀) ⋙ toHmfAll κ n w ≅
    matBaseChangeFunctor (σ t₀) n ⋙ toHmfAll κ n w)
  (hη : ∀ t₀ t₀' (N : GradedFactorization μ n w₁),
    (toHmfAll κ n w).map ((glueFunctorMap k f₀ hf₀ hB (S₀.mat t₀ t₀')).app N) ≫
        (η t₀').hom.app N =
      (η t₀).hom.app N ≫ (toHmfAll κ n w).map (matBaseChangeHom (Ψ t₀ t₀') N))

/-- The component at a representation `ρ` of the identification of the gluing to a summand with
the composition with its representation. -/
noncomputable def GlueDictionary.ofRepIso (t₀ : T₀) (ρ : MatRep ι₀ μ w₀ w₁) :
    (repHmfFunctor X w₁ ⋙ glueHmfFunctor k f₀ hf₀ hB (S₀.obj t₀)).obj ρ ≅
      (MatRep.compRight w₀ (σ t₀) ⋙ repHmfFunctor X w).obj ρ :=
  (η t₀).app (X.matBaseChange ρ) ≪≫
    (toHmfAll κ n w).mapIso (matBaseChangeCompIso ρ (σ t₀) X)

/-- **The dictionary given by representations.**  If gluing to the summand `t₀` of a split
complex is, up to homotopy and naturally, the base change along a representation `σ t₀`, and the
entries of the differential correspond to homomorphisms `Ψ t₀ t₀'` of representations, then the
composition with `σ t₀` and the homomorphisms induced by `Ψ t₀ t₀'` form a dictionary for the
gluing, between the functors of base changes of any graded factorization `X`. -/
noncomputable def GlueDictionary.ofRep :
    GlueDictionary S₀ k f₀ hf₀ hB (repHmfFunctor X w₁) (repHmfFunctor X w) where
  F t₀ := MatRep.compRight w₀ (σ t₀)
  τ t₀ t₀' :=
    { app := fun ρ => MatRep.whiskerLeft ρ (Ψ t₀ t₀')
      naturality := fun _ _ Φ => MatRep.whisker_exchange Φ (Ψ t₀ t₀') }
  iso t₀ := NatIso.ofComponents (GlueDictionary.ofRepIso S₀ k f₀ hf₀ hB X σ η t₀)
    fun {ρ ρ'} Φ => by
      have h1 := (η t₀).hom.naturality (matBaseChangeHom Φ X)
      have h2 := congrArg (toHmfAll κ n w).map
        (matBaseChangeCompIso_hom_naturality_left Φ (σ t₀) X)
      rw [Functor.map_comp, Functor.map_comp] at h2
      show (toHmfAll κ n w).map ((glueFunctor k f₀ hf₀ hB (S₀.obj t₀)).map
            (matBaseChangeHom Φ X)) ≫
          (η t₀).hom.app (X.matBaseChange ρ') ≫
            (toHmfAll κ n w).map (matBaseChangeCompIso ρ' (σ t₀) X).hom =
        ((η t₀).hom.app (X.matBaseChange ρ) ≫
            (toHmfAll κ n w).map (matBaseChangeCompIso ρ (σ t₀) X).hom) ≫
          (toHmfAll κ n w).map (matBaseChangeHom (MatRep.whiskerRight Φ (σ t₀)) X)
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h1).trans
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h2).trans (Category.assoc _ _ _).symm)))
  iso_mat t₀ t₀' ρ := by
    have h1 := hη t₀ t₀' (X.matBaseChange ρ)
    have h2 := congrArg (toHmfAll κ n w).map
      (matBaseChangeCompIso_hom_naturality_right ρ (Ψ t₀ t₀') X)
    rw [Functor.map_comp, Functor.map_comp] at h2
    show (toHmfAll κ n w).map
          ((glueFunctorMap k f₀ hf₀ hB (S₀.mat t₀ t₀')).app (X.matBaseChange ρ)) ≫
        (η t₀').hom.app (X.matBaseChange ρ) ≫
          (toHmfAll κ n w).map (matBaseChangeCompIso ρ (σ t₀') X).hom =
      ((η t₀).hom.app (X.matBaseChange ρ) ≫
          (toHmfAll κ n w).map (matBaseChangeCompIso ρ (σ t₀) X).hom) ≫
        (toHmfAll κ n w).map (matBaseChangeHom (MatRep.whiskerLeft ρ (Ψ t₀ t₀')) X)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h1).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h2).trans (Category.assoc _ _ _).symm)))

end Dictionary

end MatrixFactorization
