import Canon.Bridge.Proofs.InfinityCat.Rectification.EquivalentOverNerve
import Canon.Lemmas.Checks.PointedMorita.Presentations
import Canon.Lemmas.PointedMorita.PointedMaps
import Canon.Lemmas.PointedMorita.Proofs.ChainSpaces

/-!
# Composite algebras and constructible factorization algebras

Let `B` be a pointed Morita category, given by rows and their pointed objects.  The empty open
subset gives every factorization algebra a pointing, so the constructible factorization algebras in
the rows are the same as those in the rows of pointed objects.  The latter have values on grids, as
the composite algebras have from which `B` is built.  So the comparison of `B` with the Morita
category of factorization algebras is reduced to single stratifications.

## Main definitions

* `HigherCat.PointedPresentation.pointedFactorizationCategories`: constructible factorization
  algebras with values in pointed objects.
* `HigherCat.PointedPresentation.gridCategories`: their restrictions to grids.

## Main results

* `HigherCat.PointedPresentation.areWeaklyEquivalent_factorizationSpaces`: the levels of the
  `Γ`-object of composite algebras are the spaces of chains of maps between constructible
  factorization algebras, if restriction to grids is an equivalence for every stratification.
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat MonoidalCategory
open FactorizationHomology FactorizationHomology.Stratification

noncomputable section

namespace HigherCat.PointedPresentation

variable {m n : ℕ} {S : SegalGamma ⥤ NUpleSimplicialSpace.{u} (1 + m)}
  {B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + m)} (P : PointedPresentation S n B)
  (𝒯 : Set (Set (Fin n)))

/-- The row of pointed objects at a multi-index is the symmetric monoidal infinity-category of
pointed objects of the row at this multi-index. -/
theorem isPointedObjects (l : (Fin m → SimplexCategory)ᵒᵖ) :
    IsPointedObjects (P.proj.app l) (P.pointedProj.app l) (P.forget.app l) :=
  P.isPointedMoritaRows.1 l

/-- Constructible factorization algebras on `r` copies of `ℝⁿ` with values in the pointed objects of
the row at `(0, …, 0)`, read in another row: the maps to the row of pointed objects whose underlying
maps to the row are constructible factorization algebras. -/
def pointedRowAlgebras (x : SegalGamma × Stratification n m) :
    Set ((opens n m).obj (op x) ⟶ (rowIndex n m ⋙ P.pointedRows).obj x) :=
  {a | a ≫ P.forget.app ((rowIndex n m).obj x) ∈
    rowAlgebras P.proj 𝒯 (P.isRowPresentation.1 _) x}

variable {P 𝒯} in
theorem map_comp_mem_pointedRowAlgebras {x y : SegalGamma × Stratification n m} (f : x ⟶ y)
    {a : (opens n m).obj (op x) ⟶ (rowIndex n m ⋙ P.pointedRows).obj x}
    (ha : a ∈ P.pointedRowAlgebras 𝒯 x) :
    (opens n m).map f.op ≫ a ≫ (rowIndex n m ⋙ P.pointedRows).map f ∈
      P.pointedRowAlgebras 𝒯 y := by
  have e : (opens n m).map f.op ≫ (a ≫ P.forget.app _) ≫ P.rows.map ((rowIndex n m).map f) =
      ((opens n m).map f.op ≫ a ≫ P.pointedRows.map ((rowIndex n m).map f)) ≫
        P.forget.app _ := by
    rw [Category.assoc, Category.assoc, Category.assoc, P.forget.naturality]
  exact (congrArg (· ∈ rowAlgebras P.proj 𝒯 _ y) e).mp (map_comp_mem_rowAlgebras P.proj f ha)

/-- The functor that sends `r` and a stratification `X` of `ℝⁿ` to the infinity-category of
factorization algebras on `r` copies of `ℝⁿ` that are constructible for `X` and have values in
pointed objects. -/
def pointedFactorizationCategories : SegalGamma × Stratification n m ⥤ SSet.{u} :=
  mapsOverFunctor (S := opens n m) (T := rowIndex n m ⋙ P.pointedRows)
    { app := fun _ => OpenFam.proj _ } (Functor.whiskerLeft (rowIndex n m) P.pointedProj)
    (P.pointedRowAlgebras 𝒯) fun _ _ f _ => map_comp_mem_pointedRowAlgebras f

theorem forget_comp_proj : P.forget ≫ P.proj = P.pointedProj :=
  NatTrans.ext (funext fun l => (P.isPointedObjects l).2.1.1)

/-- The natural map that forgets the pointings. -/
def forgetPointings :
    P.pointedFactorizationCategories 𝒯 ⟶
      factorizationCategories P.proj 𝒯 (P.isRowPresentation.1 _) :=
  mapsOverNatTrans (𝟙 _) (Functor.whiskerLeft (rowIndex n m) P.forget) (Category.id_comp _)
    (congrArg (Functor.whiskerLeft (rowIndex n m)) P.forget_comp_proj) fun _ _ ha => ha

theorem isEquivalence_forgetPointings (x : SegalGamma × Stratification n m) :
    InfinityCat.IsEquivalence ((P.forgetPointings 𝒯).app x) :=
  (P.isPointedObjects _).isEquivalence_mapsOverMap_openFam (P.isRowPresentation.1 _) _ _

theorem quasicategory_pointedRows (l : (Fin m → SimplexCategory)ᵒᵖ) :
    Quasicategory (P.pointedRows.obj l) := by
  have := (P.isPointedObjects l).1.1.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve _))
  exact quasicategory_of_innerFibration (Y := NFin.{u}) (P.pointedProj.app l)

/-- The restrictions to grids of constructible factorization algebras with values in pointed
objects, up to equivalence. -/
def gridAlgebras (x : SegalGamma × Stratification n m) :
    Set ((grids n m).obj (op x) ⟶ (rowIndex n m ⋙ P.pointedRows).obj x) :=
  {a | ∃ A ∈ P.pointedRowAlgebras 𝒯 x, AreNaturallyEquivalentOver
    (P.pointedProj.app ((rowIndex n m).obj x)) ((gridsToOpens n m).app (op x) ≫ A) a}

variable {P 𝒯} in
theorem map_comp_mem_gridAlgebras {x y : SegalGamma × Stratification n m} (f : x ⟶ y)
    {a : (grids n m).obj (op x) ⟶ (rowIndex n m ⋙ P.pointedRows).obj x}
    (ha : a ∈ P.gridAlgebras 𝒯 x) :
    (grids n m).map f.op ≫ a ≫ (rowIndex n m ⋙ P.pointedRows).map f ∈ P.gridAlgebras 𝒯 y := by
  obtain ⟨A, hA, e⟩ := ha
  refine ⟨_, map_comp_mem_pointedRowAlgebras f hA, ?_⟩
  have := P.quasicategory_pointedRows ((rowIndex n m).obj x)
  have := P.quasicategory_pointedRows ((rowIndex n m).obj y)
  have := (P.isPointedObjects ((rowIndex n m).obj y)).1.1.1
  have e' := (e.precomp_of_quasicategory ((grids n m).map f.op)).postcomp_of_quasicategory
    (q' := P.pointedProj.app ((rowIndex n m).obj y)) (P.pointedRows.map ((rowIndex n m).map f))
    ((P.pointedProj.naturality ((rowIndex n m).map f)).trans (Category.comp_id _))
  rw [Category.assoc, Category.assoc, (gridsToOpens n m).naturality_assoc] at e'
  exact e'

/-- The functor that sends `r` and a stratification `X` of `ℝⁿ` to the infinity-category of the
restrictions to grids of constructible factorization algebras with values in pointed objects. -/
def gridCategories : SegalGamma × Stratification n m ⥤ SSet.{u} :=
  mapsOverFunctor (S := grids n m) (T := rowIndex n m ⋙ P.pointedRows)
    (gridsToOpens n m ≫ { app := fun _ => OpenFam.proj _ })
    (Functor.whiskerLeft (rowIndex n m) P.pointedProj) (P.gridAlgebras 𝒯)
    fun _ _ f _ => map_comp_mem_gridAlgebras f

/-- Restriction to grids, as a natural map. -/
def restrictToGrids : P.pointedFactorizationCategories 𝒯 ⟶ P.gridCategories 𝒯 :=
  mapsOverNatTrans (gridsToOpens n m) (𝟙 _) rfl (Category.id_comp _) fun x _ ha => by
    have := P.quasicategory_pointedRows ((rowIndex n m).obj x)
    have := (P.isPointedObjects ((rowIndex n m).obj x)).1.1.1
    exact ⟨_, ha, .refl_of_quasicategory _ _⟩

/-- **The levels of the `Γ`-object of composite algebras are the spaces of chains of maps between
constructible factorization algebras**, if restriction to grids is an equivalence for every
stratification, on the composite algebras and on the factorization algebras. -/
theorem areWeaklyEquivalent_factorizationSpaces
    (κ : ∀ x : SegalGamma × Stratification n m,
      (rowAlg P.pointedProj n x.1 x.2.shape ((rowIndex n m).obj x).unop : SSet.{u}) ⟶
        (P.gridCategories 𝒯).obj x)
    (hκ : ∀ x, κ x ≫ (mapsOverFunctorι _ _ _ _).app x = rowAlgToGrids P.pointedProj x)
    (h₁ : ∀ x, InfinityCat.IsEquivalence (κ x))
    (h₂ : ∀ x, InfinityCat.IsEquivalence ((P.restrictToGrids 𝒯).app x)) :
    CobordismProgram.AreWeaklyEquivalent
      ((𝟭 SegalGamma).prod (toIndex n m) ⋙ Functor.uncurry.obj P.algebras)
      (factorizationSpaces P.proj 𝒯 (P.isRowPresentation.1 _)) := by
  exact (areWeaklyEquivalent_chains_of_isAlgRowsEmbedding P.isAlgRowsEmbedding
    (fun x => mono_mapsOverFunctorι x) κ hκ h₁).trans _ _ _
      (((areWeaklyEquivalent_chains _ h₂).symm _ _).trans _ _ _
        (areWeaklyEquivalent_chains _ (P.isEquivalence_forgetPointings 𝒯)))

end HigherCat.PointedPresentation
