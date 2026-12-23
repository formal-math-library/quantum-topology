import Canon.Lemmas.MatrixFactorization.GlueSplitting
import Canon.Lemmas.MatrixFactorization.SplitTransfer

/-!
# Models of glued split complexes

Let a split complex `Y` of graded factorizations be modelled through a functor `Φ₁` to the
homotopy category, and let it be glued to a split complex `X₀`.  A *dictionary* for the gluing
translates, for each summand `B` of `X₀`, the functor of gluing to `B` into a functor `F` between
the categories of models, and the entries of the differential of `X₀` into natural
transformations.  Then the glued complex is modelled by the images under the functors `F` of the
models of `Y`, with the differential given by the Leibniz rule (`Splitting.Model.glue`).

## Main definitions

* `MatrixFactorization.glueHmfFunctor`, `glueHmfMap`: gluing to a fixed graded factorization, on
  the homotopy categories.
* `MatrixFactorization.GlueDictionary`: a dictionary for the gluing to a split complex.
* `MatrixFactorization.Splitting.Model.glue`: the model of a glued complex.
-/

open CategoryTheory

namespace MatrixFactorization

variable {κ μ lam : Type} {n : ℕ} {w₁ : MvPolynomial μ ℚ} {u₀ : MvPolynomial lam ℚ}
  {w : MvPolynomial κ ℚ}

section Hmf

variable (k : μ → lam) (f₀ : κ → lam) (hf₀ : Function.Injective f₀)
  (hB : MvPolynomial.rename k w₁ + u₀ = MvPolynomial.rename f₀ w)

/-- Gluing to a fixed graded factorization, as a functor between the homotopy categories. -/
noncomputable def glueHmfFunctor (B : GradedFactorization lam n u₀) :
    hmfAll μ n w₁ ⥤ hmfAll κ n w :=
  hmfFunctor (glueFunctor k f₀ hf₀ hB B)
    fun _ _ h => Homotopic.glueFunctor_map k f₀ hf₀ hB B h

/-- Gluing to a fixed graded factorization is additive on the homotopy categories. -/
instance (B : GradedFactorization lam n u₀) : (glueHmfFunctor k f₀ hf₀ hB B).Additive := by
  unfold glueHmfFunctor
  infer_instance

/-- The natural transformation between the gluings to two graded factorizations induced by a
homomorphism between them, on the homotopy categories. -/
noncomputable def glueHmfMap {B B' : GradedFactorization lam n u₀} (ψ : B ⟶ B') :
    glueHmfFunctor k f₀ hf₀ hB B ⟶ glueHmfFunctor k f₀ hf₀ hB B' :=
  CategoryTheory.Quotient.natTransLift _
    (Functor.whiskerRight (glueFunctorMap k f₀ hf₀ hB ψ) (toHmfAll κ n w))

/-- The natural transformation of the homotopy categories at the class of a graded
factorization. -/
theorem glueHmfMap_app {B B' : GradedFactorization lam n u₀} (ψ : B ⟶ B')
    (N : GradedFactorization μ n w₁) :
    (glueHmfMap k f₀ hf₀ hB ψ).app ((toHmfAll μ n w₁).obj N) =
      (toHmfAll κ n w).map ((glueFunctorMap k f₀ hf₀ hB ψ).app N) :=
  rfl

/-- The natural transformation induced by the identity is the identity. -/
theorem glueHmfMap_id_app (B : GradedFactorization lam n u₀) (Z : hmfAll μ n w₁) :
    (glueHmfMap k f₀ hf₀ hB (𝟙 B)).app Z = 𝟙 _ := by
  have key : ∀ N : GradedFactorization μ n w₁,
      (glueHmfMap k f₀ hf₀ hB (𝟙 B)).app ((toHmfAll μ n w₁).obj N) = 𝟙 _ := fun N => by
    rw [glueHmfMap_app, glueFunctorMap_id, NatTrans.id_app, CategoryTheory.Functor.map_id]
    rfl
  exact key Z.as

/-- The natural transformation induced by the zero homomorphism is zero. -/
theorem glueHmfMap_zero_app (B B' : GradedFactorization lam n u₀) (Z : hmfAll μ n w₁) :
    (glueHmfMap k f₀ hf₀ hB (0 : B ⟶ B')).app Z = 0 := by
  have key : ∀ N : GradedFactorization μ n w₁,
      (glueHmfMap k f₀ hf₀ hB (0 : B ⟶ B')).app ((toHmfAll μ n w₁).obj N) = 0 := fun N => by
    rw [glueHmfMap_app, glueFunctorMap_zero_app, Functor.map_zero]
    rfl
  exact key Z.as

end Hmf

namespace Splitting

variable {Y : CochainComplex (GradedFactorization μ n w₁) ℤ}
  {X₀ : CochainComplex (GradedFactorization lam n u₀) ℤ} {T T₀ : Type} [Fintype T] [Fintype T₀]
  (S : Splitting Y T) (S₀ : Splitting X₀ T₀) (k : μ → lam) (f₀ : κ → lam)
  (hf₀ : Function.Injective f₀)
  (hB : MvPolynomial.rename k w₁ + u₀ = MvPolynomial.rename f₀ w)

/-- The matrix of the differential of the gluing of two split complexes, in the homotopy
category: the Leibniz rule in terms of the gluing functors of the homotopy categories. -/
theorem glueComplex_map_mat (t t' : T × T₀) :
    ((S.glueComplex S₀ k f₀ hf₀ hB).map (toHmfAll κ n w)).mat t t' =
      (glueHmfFunctor k f₀ hf₀ hB (S₀.obj t.2)).map ((S.map (toHmfAll μ n w₁)).mat t.1 t'.1) ≫
          (glueHmfMap k f₀ hf₀ hB (S₀.delta t.2 t'.2)).app ((S.map (toHmfAll μ n w₁)).obj t'.1) +
        ((S.deg t.1).negOnePow : ℤ) • ((glueHmfFunctor k f₀ hf₀ hB (S₀.obj t.2)).map
            ((S.map (toHmfAll μ n w₁)).delta t.1 t'.1) ≫
          (glueHmfMap k f₀ hf₀ hB (S₀.mat t.2 t'.2)).app
            ((S.map (toHmfAll μ n w₁)).obj t'.1)) := by
  have h1 : (S.map (toHmfAll μ n w₁)).mat t.1 t'.1 = (toHmfAll μ n w₁).map (S.mat t.1 t'.1) :=
    S.map_mat _ _ _
  have h2 : (S.map (toHmfAll μ n w₁)).delta t.1 t'.1 =
      (toHmfAll μ n w₁).map (S.delta t.1 t'.1) :=
    ((toHmfAll μ n w₁).map_comp _ _).symm
  rw [h1, h2]
  refine ((S.glueComplex S₀ k f₀ hf₀ hB).map_mat (toHmfAll κ n w) t t').trans
    ((congrArg _ (S.glueComplex_mat S₀ k f₀ hf₀ hB t t')).trans ?_)
  exact (Functor.map_add _).trans (congrArg₂ (· + ·) (Functor.map_comp _ _ _)
    ((Functor.map_zsmul _).trans (congrArg _ (Functor.map_comp _ _ _))))

end Splitting

section Dictionary

variable {X₀ : CochainComplex (GradedFactorization lam n u₀) ℤ} {T₀ : Type} [Fintype T₀]
  {𝒜₁ 𝒜₂ : Type*} [Category 𝒜₁] [Category 𝒜₂]

/-- A dictionary for gluing to a split complex `X₀`, between two functors `Φ₁`, `Φ₂` into the
homotopy categories of graded factorizations over the interface and over the boundary: for
every summand of `X₀` a functor between the source categories that models the gluing to this
summand, and natural transformations between these functors that model the gluing of the matrix
entries of the differential of `X₀`. -/
structure GlueDictionary (S₀ : Splitting X₀ T₀) (k : μ → lam) (f₀ : κ → lam)
    (hf₀ : Function.Injective f₀)
    (hB : MvPolynomial.rename k w₁ + u₀ = MvPolynomial.rename f₀ w)
    (Φ₁ : 𝒜₁ ⥤ hmfAll μ n w₁) (Φ₂ : 𝒜₂ ⥤ hmfAll κ n w) where
  /-- the functors modelling the gluing to the summands -/
  F : T₀ → 𝒜₁ ⥤ 𝒜₂
  /-- the natural transformations modelling the matrix of the differential -/
  τ : ∀ t₀ t₀', F t₀ ⟶ F t₀'
  /-- the identification of the gluing to a summand with its model -/
  iso : ∀ t₀, Φ₁ ⋙ glueHmfFunctor k f₀ hf₀ hB (S₀.obj t₀) ≅ F t₀ ⋙ Φ₂
  /-- the gluing of the matrix of the differential is the image of `τ` -/
  iso_mat : ∀ t₀ t₀' a, (glueHmfMap k f₀ hf₀ hB (S₀.mat t₀ t₀')).app (Φ₁.obj a) ≫
    (iso t₀').hom.app a = (iso t₀).hom.app a ≫ Φ₂.map ((τ t₀ t₀').app a)

variable {T : Type} [Fintype T] {S₀ : Splitting X₀ T₀} {k : μ → lam} {f₀ : κ → lam}
  {hf₀ : Function.Injective f₀} {hB : MvPolynomial.rename k w₁ + u₀ = MvPolynomial.rename f₀ w}
  {Φ₁ : 𝒜₁ ⥤ hmfAll μ n w₁} {Φ₂ : 𝒜₂ ⥤ hmfAll κ n w}

/-- The Leibniz rule for the gluing of a modelled split complex, under the identifications of
the model and of the dictionary. -/
theorem GlueDictionary.leibniz [Preadditive 𝒜₂] [Φ₂.Additive]
    (dict : GlueDictionary S₀ k f₀ hf₀ hB Φ₁ Φ₂) {Y' : CochainComplex (hmfAll μ n w₁) ℤ}
    {S' : Splitting Y' T} (m : S'.Model Φ₁) (t t' : T) (t₀ t₀' : T₀) (z : ℤ) :
    ((glueHmfFunctor k f₀ hf₀ hB (S₀.obj t₀)).map (S'.mat t t') ≫
          (glueHmfMap k f₀ hf₀ hB (S₀.delta t₀ t₀')).app (S'.obj t') +
        z • ((glueHmfFunctor k f₀ hf₀ hB (S₀.obj t₀)).map (S'.delta t t') ≫
          (glueHmfMap k f₀ hf₀ hB (S₀.mat t₀ t₀')).app (S'.obj t'))) ≫
      ((glueHmfFunctor k f₀ hf₀ hB (S₀.obj t₀')).map (m.iso t').hom ≫
        (dict.iso t₀').hom.app (m.obj t')) =
    ((glueHmfFunctor k f₀ hf₀ hB (S₀.obj t₀)).map (m.iso t).hom ≫
        (dict.iso t₀).hom.app (m.obj t)) ≫
      Φ₂.map ((dict.F t₀).map (m.D t t') ≫
          familyDelta (fun s => (dict.F s).obj (m.obj t')) t₀ t₀' +
        z • (familyDelta (fun r => (dict.F t₀).obj (m.obj r)) t t' ≫
          (dict.τ t₀ t₀').app (m.obj t'))) := by
  rw [Preadditive.add_comp, Preadditive.zsmul_comp, Functor.map_add, Functor.map_zsmul,
    Preadditive.comp_add, Preadditive.comp_zsmul]
  congr 1
  · by_cases h₀ : t₀ = t₀'
    · subst h₀
      rw [S₀.delta_self, glueHmfMap_id_app, familyDelta_self, Category.comp_id,
        Category.comp_id, ← Functor.map_comp_assoc, m.iso_mat, Functor.map_comp_assoc,
        Category.assoc]
      congr 1
      exact (dict.iso t₀).hom.naturality (m.D t t')
    · rw [S₀.delta_of_ne h₀, glueHmfMap_zero_app, familyDelta_of_ne _ h₀, Limits.comp_zero,
        Limits.zero_comp, Limits.comp_zero, Functor.map_zero, Limits.comp_zero]
  · congr 1
    by_cases h : t = t'
    · subst h
      rw [S'.delta_self, familyDelta_self, CategoryTheory.Functor.map_id,
        Category.id_comp, Category.id_comp, ← Category.assoc,
        ← (glueHmfMap k f₀ hf₀ hB (S₀.mat t₀ t₀')).naturality (m.iso t).hom, Category.assoc,
        dict.iso_mat, Category.assoc]
    · rw [S'.delta_of_ne h, familyDelta_of_ne _ h, Functor.map_zero,
        Limits.zero_comp, Limits.zero_comp, Limits.zero_comp, Functor.map_zero,
        Limits.comp_zero]

variable {Y : CochainComplex (GradedFactorization μ n w₁) ℤ} {S : Splitting Y T}

/-- **The model of a glued complex.**  A model of a split complex over the interface variables
and a dictionary for the gluing to a split complex give a model of the glued complex: its
objects are the images of the objects of the model under the functors of the dictionary, and
its differential is given by the Leibniz rule. -/
noncomputable def Splitting.Model.glue [Preadditive 𝒜₂] [Φ₂.Additive]
    (m : (S.map (toHmfAll μ n w₁)).Model Φ₁) (dict : GlueDictionary S₀ k f₀ hf₀ hB Φ₁ Φ₂) :
    ((S.glueComplex S₀ k f₀ hf₀ hB).map (toHmfAll κ n w)).Model Φ₂ where
  obj t := (dict.F t.2).obj (m.obj t.1)
  D t t' := (dict.F t.2).map (m.D t.1 t'.1) ≫
      familyDelta (fun s => (dict.F s).obj (m.obj t'.1)) t.2 t'.2 +
    ((S.deg t.1).negOnePow : ℤ) • (familyDelta (fun r => (dict.F t.2).obj (m.obj r)) t.1 t'.1 ≫
      (dict.τ t.2 t'.2).app (m.obj t'.1))
  iso t := (glueHmfFunctor k f₀ hf₀ hB (S₀.obj t.2)).mapIso (m.iso t.1) ≪≫
    (dict.iso t.2).app (m.obj t.1)
  iso_mat t t' :=
    (congrArg (fun f => f ≫ _) (S.glueComplex_map_mat S₀ k f₀ hf₀ hB t t')).trans
      (dict.leibniz m t.1 t'.1 t.2 t'.2 _)

end Dictionary

end MatrixFactorization
