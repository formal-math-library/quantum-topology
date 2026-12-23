import Canon.Lemmas.Algebra.Homology.AlternatingCech.QuasiIso
import Canon.Lemmas.SatakeTheory.RankOne.DiagramComparison

/-!
# When a comparison of alternating Čech complexes is a quasi-isomorphism

The map of total complexes given by a map between the images of two diagrams of complexes is a
quasi-isomorphism after an additive functor as soon as the maps at the subsets are.

## Main results

* `SatakeTheory.RankOne.quasiIso_map_mapTotalComparison`: the map of total complexes;
* `SatakeTheory.RankOne.quasiIso_map_app_of_eq_mapTotalComparison`: natural maps with such values.
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

open CategoryTheory Limits

namespace SatakeTheory.RankOne

variable {κ : Type*} [LinearOrder κ] {N₁ N₂ D E : Type*} [Category N₁] [Category N₂] [Category D]
  [Category E] {_ : Preadditive N₁} {_ : Preadditive N₂} {_ : Preadditive D}
  {_ : HasFiniteProducts N₁} {_ : HasFiniteProducts N₂} {_ : HasFiniteProducts D} [Abelian E]
  {U : Finset (Finset κ)} (hU : AlternatingCech.IsUpperFamily U) {H₁ : N₁ ⥤ D} {H₂ : N₂ ⥤ D}
  {_ : H₁.Additive} {_ : H₂.Additive} (F : D ⥤ E) (_ : F.Additive)

/-- The map of total complexes is a quasi-isomorphism after an additive functor if the maps at the
subsets are. -/
theorem quasiIso_map_mapTotalComparison {T₁ : Finset κ ⥤ CochainComplex N₁ ℤ}
    {T₂ : Finset κ ⥤ CochainComplex N₂ ℤ}
    (σ : T₁ ⋙ H₁.mapHomologicalComplex (ComplexShape.up ℤ) ⟶
      T₂ ⋙ H₂.mapHomologicalComplex (ComplexShape.up ℤ))
    (h : ∀ s ∈ U, QuasiIso ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map (σ.app s))) :
    QuasiIso ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map (mapTotalComparison hU σ)) := by
  have h₁ : QuasiIso ((AlternatingCech.totalFunctor hU).map
      (Functor.whiskerRight σ (F.mapHomologicalComplex (ComplexShape.up ℤ)))) :=
    AlternatingCech.quasiIso_mapTotal hU _ h
  have h₂ : QuasiIso ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map
      ((AlternatingCech.totalFunctor hU).map σ)) := by
    rw [← quasiIso_iff_comp_right _ (AlternatingCech.mapTotalIso F hU _).hom,
      AlternatingCech.mapTotalIso_naturality]
    infer_instance
  rw [mapTotalComparison, Functor.map_comp, Functor.map_comp]
  infer_instance

variable {C K₁ K₂ : Type*} [Category C] [Category K₁] [Category K₂] {G₁ : C ⥤ K₁} {G₂ : C ⥤ K₂}
  {S₁ : K₁ ⥤ Finset κ ⥤ CochainComplex N₁ ℤ} {S₂ : K₂ ⥤ Finset κ ⥤ CochainComplex N₂ ℤ}

/-- A natural map that is a map of total complexes at an object is a quasi-isomorphism there after
an additive functor if the maps at the subsets are. -/
theorem quasiIso_map_app_of_eq_mapTotalComparison (X : C)
    (σ : S₁.obj (G₁.obj X) ⋙ H₁.mapHomologicalComplex (ComplexShape.up ℤ) ⟶
      S₂.obj (G₂.obj X) ⋙ H₂.mapHomologicalComplex (ComplexShape.up ℤ))
    (h : ∀ s ∈ U, QuasiIso ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map (σ.app s)))
    (β : G₁ ⋙ (S₁ ⋙ AlternatingCech.totalFunctor hU) ⋙
        H₁.mapHomologicalComplex (ComplexShape.up ℤ) ⟶
      G₂ ⋙ (S₂ ⋙ AlternatingCech.totalFunctor hU) ⋙ H₂.mapHomologicalComplex (ComplexShape.up ℤ))
    (hσ : β.app X = mapTotalComparison hU σ) {P Q : C ⥤ CochainComplex D ℤ} {α : P ⟶ Q}
    (hP : P = G₁ ⋙ (S₁ ⋙ AlternatingCech.totalFunctor hU) ⋙
      H₁.mapHomologicalComplex (ComplexShape.up ℤ))
    (hQ : Q = G₂ ⋙ (S₂ ⋙ AlternatingCech.totalFunctor hU) ⋙
      H₂.mapHomologicalComplex (ComplexShape.up ℤ)) (hα : α ≍ β) :
    QuasiIso ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map (α.app X)) := by
  subst hP hQ hα
  rw [hσ]
  exact quasiIso_map_mapTotalComparison hU F ‹_› σ h

end SatakeTheory.RankOne
