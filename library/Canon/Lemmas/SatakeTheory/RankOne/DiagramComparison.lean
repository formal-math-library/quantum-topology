import Canon.Lemmas.Algebra.Homology.AlternatingCech.MapIso
import Canon.Lemmas.SatakeTheory.RankOne.IntegerShape
import Mathlib.Algebra.Homology.Additive

/-!
# Comparison of the images of alternating Čech complexes

A map between the images of two diagrams of complexes under additive functors gives one between the
images of their total complexes, for arbitrary categories.

## Main definitions and results

* `SatakeTheory.RankOne.diagramComparison`: the map of diagrams with given components.
* `SatakeTheory.RankOne.mapTotalComparison`: the map of total complexes.
* `SatakeTheory.RankOne.totalComparison`: the natural map, for functors to diagrams.
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

noncomputable section

open CategoryTheory Limits

namespace SatakeTheory.RankOne

section Diagram

variable {J N₁ N₂ D : Type*} [Category J] [Category N₁] [Category N₂] [Category D]
  [HasZeroMorphisms N₁] [HasZeroMorphisms N₂] [HasZeroMorphisms D] {ι : Type*}
  {c : ComplexShape ι} {H₁ : N₁ ⥤ D} {H₂ : N₂ ⥤ D} {h₁ : H₁.PreservesZeroMorphisms}
  {h₂ : H₂.PreservesZeroMorphisms} {T₁ : J ⥤ HomologicalComplex N₁ c}
  {T₂ : J ⥤ HomologicalComplex N₂ c}

/-- A map between the images of two diagrams of complexes, given on each term. -/
def diagramComparison (f : ∀ s n, H₁.obj ((T₁.obj s).X n) ⟶ H₂.obj ((T₂.obj s).X n))
    (hd : ∀ s i j, H₁.map ((T₁.obj s).d i j) ≫ f s j = f s i ≫ H₂.map ((T₂.obj s).d i j))
    (hf : ∀ {s t} (a : s ⟶ t) n, H₁.map ((T₁.map a).f n) ≫ f t n =
      f s n ≫ H₂.map ((T₂.map a).f n)) :
    T₁ ⋙ H₁.mapHomologicalComplex c ⟶ T₂ ⋙ H₂.mapHomologicalComplex c where
  app s :=
    { f := f s
      comm' := fun i j _ => (hd s i j).symm }
  naturality _ _ a := HomologicalComplex.hom_ext _ _ fun n => hf a n

end Diagram

section Total

variable {κ : Type*} [LinearOrder κ] {N₁ N₂ D : Type*} [Category N₁] [Category N₂] [Category D]
  [Preadditive N₁] [Preadditive N₂] [Preadditive D] [HasFiniteProducts N₁] [HasFiniteProducts N₂]
  [HasFiniteProducts D] {U : Finset (Finset κ)} (hU : AlternatingCech.IsUpperFamily U)
  {H₁ : N₁ ⥤ D} {H₂ : N₂ ⥤ D} [H₁.Additive] [H₂.Additive]

/-- A map between the images of two diagrams gives one between the images of their total
complexes. -/
def mapTotalComparison {T₁ : Finset κ ⥤ CochainComplex N₁ ℤ} {T₂ : Finset κ ⥤ CochainComplex N₂ ℤ}
    (σ : T₁ ⋙ H₁.mapHomologicalComplex (ComplexShape.up ℤ) ⟶
      T₂ ⋙ H₂.mapHomologicalComplex (ComplexShape.up ℤ)) :
    (H₁.mapHomologicalComplex (ComplexShape.up ℤ)).obj ((AlternatingCech.totalFunctor hU).obj T₁) ⟶
      (H₂.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((AlternatingCech.totalFunctor hU).obj T₂) :=
  (AlternatingCech.mapTotalIso H₁ hU T₁).hom ≫ (AlternatingCech.totalFunctor hU).map σ ≫
    (AlternatingCech.mapTotalIso H₂ hU T₂).inv

/-- The map of total complexes is natural in the diagrams. -/
theorem mapTotalComparison_naturality {T₁ T₁' : Finset κ ⥤ CochainComplex N₁ ℤ}
    {T₂ T₂' : Finset κ ⥤ CochainComplex N₂ ℤ}
    (σ : T₁ ⋙ H₁.mapHomologicalComplex (ComplexShape.up ℤ) ⟶
      T₂ ⋙ H₂.mapHomologicalComplex (ComplexShape.up ℤ))
    (σ' : T₁' ⋙ H₁.mapHomologicalComplex (ComplexShape.up ℤ) ⟶
      T₂' ⋙ H₂.mapHomologicalComplex (ComplexShape.up ℤ)) (α : T₁ ⟶ T₁') (β : T₂ ⟶ T₂')
    (h : Functor.whiskerRight α _ ≫ σ' = σ ≫ Functor.whiskerRight β _) :
    (H₁.mapHomologicalComplex (ComplexShape.up ℤ)).map ((AlternatingCech.totalFunctor hU).map α) ≫
        mapTotalComparison hU σ' =
      mapTotalComparison hU σ ≫ (H₂.mapHomologicalComplex (ComplexShape.up ℤ)).map
        ((AlternatingCech.totalFunctor hU).map β) := by
  dsimp only [mapTotalComparison]
  rw [← Category.assoc, AlternatingCech.mapTotalIso_naturality, Category.assoc]
  simp only [Category.assoc]
  congr 1
  rw [← Category.assoc, ← Functor.map_comp]
  erw [h]
  rw [Functor.map_comp, Category.assoc]
  congr 1
  rw [Iso.eq_inv_comp, ← Category.assoc, ← AlternatingCech.mapTotalIso_naturality,
    Category.assoc, Iso.hom_inv_id, Category.comp_id]

variable {C K₁ K₂ : Type*} [Category C] [Category K₁] [Category K₂] {G₁ : C ⥤ K₁} {G₂ : C ⥤ K₂}
  {S₁ : K₁ ⥤ Finset κ ⥤ CochainComplex N₁ ℤ} {S₂ : K₂ ⥤ Finset κ ⥤ CochainComplex N₂ ℤ}

/-- A natural map between the images of two functors to diagrams gives one between the images of
the total complexes. -/
def totalComparison (σ : ∀ X, S₁.obj (G₁.obj X) ⋙ H₁.mapHomologicalComplex (ComplexShape.up ℤ) ⟶
      S₂.obj (G₂.obj X) ⋙ H₂.mapHomologicalComplex (ComplexShape.up ℤ))
    (hσ : ∀ {X Y} (a : X ⟶ Y), Functor.whiskerRight (S₁.map (G₁.map a)) _ ≫ σ Y =
      σ X ≫ Functor.whiskerRight (S₂.map (G₂.map a)) _) :
    G₁ ⋙ (S₁ ⋙ AlternatingCech.totalFunctor hU) ⋙
        H₁.mapHomologicalComplex (ComplexShape.up ℤ) ⟶
      G₂ ⋙ (S₂ ⋙ AlternatingCech.totalFunctor hU) ⋙
        H₂.mapHomologicalComplex (ComplexShape.up ℤ) where
  app X := mapTotalComparison hU (σ X)
  naturality X Y a := mapTotalComparison_naturality hU (σ X) (σ Y) (S₁.map (G₁.map a))
    (S₂.map (G₂.map a)) (hσ a)

end Total

end SatakeTheory.RankOne
