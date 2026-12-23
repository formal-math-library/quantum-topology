import Canon.TensorCat.TC.Presentation.MoritaTC

/-!
# Labels on the 3-category of finite tensor categories

The objects of the symmetric monoidal 3-category `TC` are the finite tensor categories and its
1-morphisms the finite bimodule categories.  A functor `A` from Segal's category `Γ` to 3-uple
simplicial spaces that is equivalent to `TC` does not consist of these.  So here is said which
objects of `A` are a given finite tensor category, and which 1-morphisms a given finite bimodule
category.

## Main definitions

* `ComparisonTheorems.TCPresentation.HasAlgebra`: the cells of `A` that are a given algebra.
* `ComparisonTheorems.TCPresentation.IsLabelledTC`: the functor `A` is `TC`, with given labels of the
  objects and of the 1-morphisms.
-/

universe w

open CategoryTheory SSet Simplicial Opposite HigherCat TensorCat

namespace ComparisonTheorems.TCPresentation

variable {k : Type w} [Field k]

/-- The cell `x` of `A⟨1⟩` *has the algebra* `α`.  Here `a` describes `A` as the completion `j` of
the part of the composite algebras in finitely cocomplete linear categories on the finite tensor
categories, and `x` lies in the component of a cell of this part whose first algebra is equivalent
to `α`.  So the objects with the algebra of a finite tensor category are those equivalent to this
category, and the 1-morphisms with the algebra of a finite bimodule category are this bimodule
category up to equivalences of their sources and targets. -/
def HasAlgebra {Y T : SegalGamma ⥤ NUpleSimplicialSpace.{w + 2} (1 + 1 + 1)}
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3} (ι : Y ⟶ rowsAmbient (rows (RexOp.{w} k)) 1)
    (j : tensorPart ι ⋙ underlyingSegal (1 + 1 + 1) ⟶ T)
    (a : A ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{w + 2, w} ⟶ T)
    {K : (Fin 3 → SimplexCategory)ᵒᵖ} (x : ((A.obj (1 : ℕ)).obj K) _⦋0⦌)
    {J : Fin 1 → SimplexCategory} (α : RexAlgebra.{w} k J) : Prop :=
  ∃ z : (((underlyingSegal (1 + 1 + 1)).obj ((tensorPart ι).obj (1 : ℕ))).obj K) _⦋0⦌,
    IsEquivalentToAlgebra ι ((((tensorPart.inclusion ι).app (1 : ℕ)).app K).app (op ⦋0⦌)
        ((((underlyingSegalCounit (1 + 1 + 1)).app ((tensorPart ι).obj (1 : ℕ))).app K).app
          (op ⦋0⦌) z)) α ∧
      SSet.π₀.mk (((a.app (1 : ℕ)).app K).app (op ⦋0⦌) (ULift.up x)) =
        SSet.π₀.mk (((j.app (1 : ℕ)).app K).app (op ⦋0⦌) z)

/-- The functor `A` from Segal's category `Γ` to 3-uple simplicial spaces is the symmetric monoidal
3-category `TC` of finite tensor categories, as in `ComparisonTheorems.TCPresentation.IsTC`, by an
equivalence under which the object `obj C` is the finite tensor category `C`, up to equivalence, and
the 1-morphism `one M` is the finite bimodule category `M`, up to equivalences of its source and its
target. -/
def IsLabelledTC (A : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3)
    (obj : FinTensorCat.{w, w, w + 1} k → (A.obj (1 : ℕ)).Obj)
    (one : ∀ {C D : FinTensorCat.{w, w, w + 1} k}, FinBimodCat k C D →
      ((A.obj (1 : ℕ)).curry _⦋1⦌).Obj) : Prop :=
  (∀ m K, KanComplex ((A.obj m).obj K)) ∧
    ∃ (Y B T : SegalGamma ⥤ NUpleSimplicialSpace.{w + 2} (1 + 1 + 1))
      (ι : Y ⟶ rowsAmbient (rows (RexOp.{w} k)) 1) (i : Y ⋙ underlyingSegal (1 + 1 + 1) ⟶ B)
      (j : tensorPart ι ⋙ underlyingSegal (1 + 1 + 1) ⟶ T) (f : T ⟶ B)
      (a : A ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{w + 2, w} ⟶ T),
      (IsAlgStrongRex k ι i ∧ (∀ m, IsCompletion (j.app m)) ∧
        j ≫ f = Functor.whiskerRight (tensorPart.inclusion ι) (underlyingSegal (1 + 1 + 1)) ≫ i ∧
          ∀ m K, IsWeakEquivalence ((a.app m).app K)) ∧
        (∀ C, HasAlgebra ι j a (obj C) (tensorAlgebra C)) ∧
          ∀ {C D : FinTensorCat.{w, w, w + 1} k} (M : FinBimodCat k C D),
            HasAlgebra ι j a (one M) (bimoduleAlgebra M)

end ComparisonTheorems.TCPresentation
