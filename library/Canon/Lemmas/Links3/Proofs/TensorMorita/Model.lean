import Canon.TensorCat.TC.Presentation.Proofs.ZeroUniverse.ModelPresentation

/-!
# Models of the Morita 3-category and its official presentations

The strings of finite tensor categories and their bimodules form a model of the Morita 3-category
with strict cells. If its space is the 3-category of finite tensor categories, then such a model
presents it in the official sense, with the same cells, exactly when its Deligne products are
symmetric, which the notion of a model leaves open.

## Main result

* `Published3.Links.TensorMoritaModel.exists_presentation_iff`
-/

noncomputable section

open CategoryTheory HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace TensorCat
open TensorCat.FinBimodCat (toOtherFunctor toOtherTransformation)

namespace Published3.Links.TensorMoritaModel

variable {k : Type} [Field k]

set_option genInjectivity false in
/-- Labels of the cells of a diagram of 3-fold simplicial spaces by finite tensor categories, finite
bimodule categories, their functors and the transformations of these. -/
structure Labels (k : Type) [Field k] (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3) where
  /-- The object of a finite tensor category. -/
  obj : FinTensorCat.{0, 0, 1} k → (A.obj (1 : ℕ)).Obj
  /-- The 1-morphism of a finite bimodule category. -/
  one {C D} : FinBimodCat k C D → (oneHom (A.obj (1 : ℕ)) (obj C) (obj D)).Obj
  /-- The 2-morphism of a bimodule functor. -/
  two {C D} {M N : FinBimodCat k C D} :
    (M ⟶ N) → (twoHom (A.obj (1 : ℕ)) (one M) (one N)).Obj
  /-- The 3-morphism of a bimodule transformation. -/
  three {C D} {M N : FinBimodCat k C D} {f g : M ⟶ N} :
    (f ⟶ g) → ((twoHom (A.obj (1 : ℕ)) (one M) (one N)).homSpace (two f) (two g)).Obj

/-- The labels of a model: its strict cells, read in the iterated spaces of arrows. -/
def modelLabels (T : Canon.TensorMoritaModel k) :
    Labels k (ofGammaSpace T.category.space) where
  obj C := T.cells.obj C.toOther
  one M := objMap (homTo _ _ _) (T.cells.bimodule M.toOther)
  two f := objMap (homTo₂ _ _ _) (T.cells.functor (toOtherFunctor f))
  three η := objMap (homTo₃ _ _ _) (T.cells.transformation (toOtherTransformation η))

variable [PerfectField k]

/-- The labels of a presentation. -/
def presentationLabels {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (P : TCPresentation k A) :
    Labels k A where
  obj := P.obj
  one := P.one
  two := P.two
  three := P.three

/-- **Models are presentations.** A model of the Morita 3-category whose space is the 3-category of
finite tensor categories presents it in the official sense, through its own cells, exactly when its
Deligne products are symmetric. -/
theorem exists_presentation_iff (T : Canon.TensorMoritaModel k)
    (hT : ComparisonTheorems.TCPresentation.IsTC k (ofGammaSpace T.category.space)) :
    (∃ P : TCPresentation k (ofGammaSpace T.category.space), presentationLabels P = modelLabels T) ↔
      TCPresentation.IsDeligneSymmetric (ofGammaSpace T.category.space) (modelLabels T).obj
        (modelLabels T).one := by
  constructor
  · rintro ⟨P, h⟩
    rw [← h]
    exact P.symmetry
  · exact fun h => ⟨FusionFieldTheory.presentationOfModel T h hT, rfl⟩

end Published3.Links.TensorMoritaModel
