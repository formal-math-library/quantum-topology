import Canon.Lemmas.MatrixFactorization.Glue
import Canon.Lemmas.MatrixFactorization.Splitting
import Canon.Lemmas.MatrixFactorization.ExclusionComplex

/-!
# Gluing split complexes

Gluing a graded factorization `N` over interface variables to a fixed graded factorization `B`
over outside variables is a functor of `N`, and a homomorphism `B ⟶ B'` induces a natural
transformation between the gluings.  Hence the gluing of two split complexes of graded
factorizations is split, by the products of the summands: the matrix of its differential is given
by the Leibniz rule.

## Main definitions

* `MatrixFactorization.glueFunctor`: gluing to a fixed graded factorization, as a functor.
* `MatrixFactorization.glueFunctorMap`: the natural transformation induced by a homomorphism of
  the fixed graded factorization.
* `MatrixFactorization.Splitting.glueComplex`: the splitting of the gluing of two split
  complexes.

## Main results

* `MatrixFactorization.Splitting.glueComplex_mat`: the Leibniz rule for the matrix of the
  differential of a glued complex.
-/

open CategoryTheory

namespace MatrixFactorization

variable {κ μ lam : Type} {n : ℕ} {w₁ : MvPolynomial μ ℚ} {u₀ : MvPolynomial lam ℚ}
  {w : MvPolynomial κ ℚ}

section Functor

variable (k : μ → lam) (f₀ : κ → lam) (hf₀ : Function.Injective f₀)
  (hB : MvPolynomial.rename k w₁ + u₀ = MvPolynomial.rename f₀ w)

/-- Gluing to a fixed graded factorization `B` over the outside variables, as a functor of the
graded factorization over the interface variables: rename the variables along `k`, tensor with
`B`, and regard the result over the boundary variables. -/
noncomputable def glueFunctor (B : GradedFactorization lam n u₀) :
    GradedFactorization μ n w₁ ⥤ GradedFactorization κ n w :=
  renameFunctor k n w₁ ⋙ tensorRightFunctor (MvPolynomial.rename k w₁) B ⋙
    ofEqFunctor hB ⋙ restrictFunctor f₀ hf₀ n w

/-- Gluing to a fixed graded factorization is additive. -/
instance (B : GradedFactorization lam n u₀) : (glueFunctor k f₀ hf₀ hB B).Additive := by
  unfold glueFunctor
  infer_instance

/-- The natural transformation between the gluings to two graded factorizations that is induced
by a homomorphism between them. -/
noncomputable def glueFunctorMap {B B' : GradedFactorization lam n u₀} (ψ : B ⟶ B') :
    glueFunctor k f₀ hf₀ hB B ⟶ glueFunctor k f₀ hf₀ hB B' where
  app N := (ofEqFunctor hB ⋙ restrictFunctor f₀ hf₀ n w).map
    (GradedFactorization.tensorMap (𝟙 ((renameFunctor k n w₁).obj N)) ψ)
  naturality N N' φ := by
    show (ofEqFunctor hB ⋙ restrictFunctor f₀ hf₀ n w).map
        (GradedFactorization.tensorMap ((renameFunctor k n w₁).map φ) (𝟙 B)) ≫
      (ofEqFunctor hB ⋙ restrictFunctor f₀ hf₀ n w).map
        (GradedFactorization.tensorMap (𝟙 ((renameFunctor k n w₁).obj N')) ψ) =
      (ofEqFunctor hB ⋙ restrictFunctor f₀ hf₀ n w).map
        (GradedFactorization.tensorMap (𝟙 ((renameFunctor k n w₁).obj N)) ψ) ≫
      (ofEqFunctor hB ⋙ restrictFunctor f₀ hf₀ n w).map
        (GradedFactorization.tensorMap ((renameFunctor k n w₁).map φ) (𝟙 B'))
    rw [← Functor.map_comp, ← Functor.map_comp, ← GradedFactorization.tensorMap_comp,
      ← GradedFactorization.tensorMap_comp, Category.comp_id, Category.id_comp, Category.comp_id,
      Category.id_comp]

/-- The gluing of a tensor product of two homomorphisms is the composite of the gluing of the
first and the natural transformation of the second. -/
theorem map_tensorMap_eq {B B' : GradedFactorization lam n u₀} {N N' : GradedFactorization μ n w₁}
    (φ : N ⟶ N') (ψ : B ⟶ B') :
    (ofEqFunctor hB ⋙ restrictFunctor f₀ hf₀ n w).map
        (GradedFactorization.tensorMap ((renameFunctor k n w₁).map φ) ψ) =
      (glueFunctor k f₀ hf₀ hB B).map φ ≫ (glueFunctorMap k f₀ hf₀ hB ψ).app N' := by
  show _ = (ofEqFunctor hB ⋙ restrictFunctor f₀ hf₀ n w).map
      (GradedFactorization.tensorMap ((renameFunctor k n w₁).map φ) (𝟙 B)) ≫
    (ofEqFunctor hB ⋙ restrictFunctor f₀ hf₀ n w).map
      (GradedFactorization.tensorMap (𝟙 ((renameFunctor k n w₁).obj N')) ψ)
  rw [← Functor.map_comp, ← GradedFactorization.tensorMap_comp, Category.comp_id,
    Category.id_comp]

/-- The natural transformation induced by the identity is the identity. -/
@[simp]
theorem glueFunctorMap_id (B : GradedFactorization lam n u₀) :
    glueFunctorMap k f₀ hf₀ hB (𝟙 B) = 𝟙 (glueFunctor k f₀ hf₀ hB B) := by
  ext N
  show (ofEqFunctor hB ⋙ restrictFunctor f₀ hf₀ n w).map
    (GradedFactorization.tensorMap (𝟙 ((renameFunctor k n w₁).obj N)) (𝟙 B)) = 𝟙 _
  rw [GradedFactorization.tensorMap_id, CategoryTheory.Functor.map_id]

/-- The natural transformation induced by the zero homomorphism is zero. -/
theorem glueFunctorMap_zero_app (B B' : GradedFactorization lam n u₀)
    (N : GradedFactorization μ n w₁) :
    (glueFunctorMap k f₀ hf₀ hB (0 : B ⟶ B')).app N = 0 := by
  show (ofEqFunctor hB ⋙ restrictFunctor f₀ hf₀ n w).map
    (GradedFactorization.tensorMap (𝟙 ((renameFunctor k n w₁).obj N)) (0 : B ⟶ B')) = 0
  rw [GradedFactorization.tensorMap_zero_right, Functor.map_zero]

/-- Gluing to a fixed graded factorization keeps homotopies of homomorphisms. -/
theorem Homotopic.glueFunctor_map (B : GradedFactorization lam n u₀)
    {N N' : GradedFactorization μ n w₁} {φ χ : N ⟶ N'}
    (h : GradedFactorization.Homotopic φ χ) :
    GradedFactorization.Homotopic ((glueFunctor k f₀ hf₀ hB B).map φ)
      ((glueFunctor k f₀ hf₀ hB B).map χ) := by
  have h1 := (GradedFactorization.Homotopic.baseChange (MvPolynomial.rename k)
    (hasDegree_rename_X k) h).tensorMap_left B
  obtain ⟨h2, hh2, e2⟩ := h1
  exact GradedFactorization.Homotopic.restrict f₀ hf₀ ⟨h2, hh2, e2⟩

end Functor

namespace Splitting

variable {Y : CochainComplex (GradedFactorization μ n w₁) ℤ}
  {X₀ : CochainComplex (GradedFactorization lam n u₀) ℤ} {T T₀ : Type} [Fintype T] [Fintype T₀]
  (S : Splitting Y T) (S₀ : Splitting X₀ T₀) (k : μ → lam) (f₀ : κ → lam)
  (hf₀ : Function.Injective f₀)
  (hB : MvPolynomial.rename k w₁ + u₀ = MvPolynomial.rename f₀ w)

/-- The splitting of the gluing of two split complexes: the summands are the gluings of the
summands. -/
noncomputable def glueComplex :
    Splitting (MatrixFactorization.glueComplex k f₀ hf₀ X₀ hB Y) (T × T₀) := by
  refine Splitting.map ?_ (ofEqFunctor hB ⋙ restrictFunctor f₀ hf₀ n w)
  exact (S.map (renameFunctor k n w₁)).tensor S₀

/-- The matrix of the differential of the gluing of two split complexes: the Leibniz rule, with
the sign of the degree of the first summand. -/
theorem glueComplex_mat (t t' : T × T₀) :
    (S.glueComplex S₀ k f₀ hf₀ hB).mat t t' =
      (glueFunctor k f₀ hf₀ hB (S₀.obj t.2)).map (S.mat t.1 t'.1) ≫
          (glueFunctorMap k f₀ hf₀ hB (S₀.delta t.2 t'.2)).app (S.obj t'.1) +
        ((S.deg t.1).negOnePow : ℤ) • ((glueFunctor k f₀ hf₀ hB (S₀.obj t.2)).map
            (S.delta t.1 t'.1) ≫
          (glueFunctorMap k f₀ hf₀ hB (S₀.mat t.2 t'.2)).app (S.obj t'.1)) := by
  rw [← map_tensorMap_eq, ← map_tensorMap_eq]
  have h1 : (S.map (renameFunctor k n w₁)).mat t.1 t'.1 =
      (renameFunctor k n w₁).map (S.mat t.1 t'.1) := S.map_mat _ _ _
  have h2 : (S.map (renameFunctor k n w₁)).delta t.1 t'.1 =
      (renameFunctor k n w₁).map (S.delta t.1 t'.1) :=
    ((renameFunctor k n w₁).map_comp _ _).symm
  have e2 : ((S.map (renameFunctor k n w₁)).tensor S₀).mat t t' =
      GradedFactorization.tensorMap ((renameFunctor k n w₁).map (S.mat t.1 t'.1))
          (S₀.delta t.2 t'.2) +
        ((S.deg t.1).negOnePow : ℤ) • GradedFactorization.tensorMap
          ((renameFunctor k n w₁).map (S.delta t.1 t'.1)) (S₀.mat t.2 t'.2) :=
    (tensor_mat _ _ t t').trans (congrArg₂ (fun a b =>
      GradedFactorization.tensorMap a (S₀.delta t.2 t'.2) +
        ((S.deg t.1).negOnePow : ℤ) • GradedFactorization.tensorMap b (S₀.mat t.2 t'.2)) h1 h2)
  unfold Splitting.glueComplex
  refine (map_mat _ (ofEqFunctor hB ⋙ restrictFunctor f₀ hf₀ n w) t t').trans
    ((congrArg _ e2).trans ?_)
  exact (Functor.map_add _).trans (congrArg₂ (· + ·) rfl (Functor.map_zsmul _))

end Splitting

end MatrixFactorization
