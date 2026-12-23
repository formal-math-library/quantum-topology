import Canon.Lemmas.PrTensor.Proofs.GridCells.PlaneDiagrams
import Canon.Lemmas.PrTensor.Proofs.GridCells.PlaneIndices
import Canon.Lemmas.PrTensor.Proofs.GridCells.UnitTransformations
import Canon.Lemmas.PrTensor.Proofs.PlaneReadings.GridTransformations

/-!
# Planes as diagrams of their families of categories

The diagrams of the families of categories of planes represent planes: the transformations between
two of them that keep the indices and are equivalences at the grids with a constant chain are the
morphisms of planes, their modifications are the icons, and every Segal diagram is equivalent to one
of these diagrams.

## Main definitions and results

* `PrTensor.planeDiagrams`: planes as diagrams.
* `PrTensor.nonempty_planeValueTrans_iso`: the transformation of a morphism of planes is written by
  this morphism.
-/

universe u

noncomputable section

open CategoryTheory Simplicial SSet InfinityCat Published2.DuskinNerve
open BraidedDualizability.BrTensModel
open BraidedDualizability.TensModel (ColourMap fullColour)
open ComparisonTheorems.TCPresentation.Diagrams
open PrTensor.AlgebraPoints (shapeMap)

namespace PrTensor

variable {k : Type u} [Field k]

section

variable {I : Fin 2 → SimplexCategory} (A B : PlaneData k (I 0) (I 1))

/-- The morphism of planes at the one colour of the morphism of grids of a morphism of planes. -/
theorem nonempty_ofPlane_atColour_iso :
    Nonempty (GridHom.ofPlaneFunctor A B ⋙ atColour (𝟙 (FinPtd.ofGamma.{u + 2}.obj (1 : ℕ)))
      (GridData.ofPlane A) (GridData.ofPlane B) ≅ 𝟭 (PlaneHom A B)) := by
  refine ⟨NatIso.ofComponents (fun F => Iso.refl F) fun {F G} η => ?_⟩
  refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
  have key {S : Fin 1 → Bool} (hS : fullColour 1 = S) :
      (GridHom.ofPoint (F := GridHom.ofPlaneHom F) (G := GridHom.ofPlaneHom G) η).app S ≍ η := by
    subst hS
    exact heq_of_eq (GridHom.ofPoint_app (F := GridHom.ofPlaneHom F) (G := GridHom.ofPlaneHom G) η)
  exact eq_of_heq (key (funext fun t => by obtain rfl := Subsingleton.elim t 0; rfl))

/-- The transformations of the diagrams of planes are written by the morphisms of planes. -/
theorem nonempty_planeValueTrans_iso : Nonempty (planeValueTrans (planePlaces.{u} I) A B ⋙
    readFunctor (planeValuesReading A).trans ≅
      𝟭 (PlaneHom A B) ⋙ PlaneReading.writeFunctor (planeValuesReading B)) := by
  obtain ⟨i⟩ := nonempty_ofPlane_atColour_iso A B
  obtain ⟨j⟩ := nonempty_gridTransIso (𝟙 (FinPtd.ofGamma.{u + 2}.obj (1 : ℕ))) (GridData.ofPlane A)
    (GridData.ofPlane B)
  exact ⟨Functor.isoWhiskerLeft (GridHom.ofPlaneFunctor A B) j ≪≫
    Functor.isoWhiskerRight i (PlaneReading.writeFunctor (planeValuesReading B))⟩

/-- Every modification between the transformations of morphisms of planes is that of an icon. -/
theorem full_planeValueTrans : (planeValueTrans (planePlaces.{u} I) A B).Full := by
  obtain ⟨i⟩ := nonempty_planeValueTrans_iso A B
  exact full_of_written _ (planeValuesReading A).isEquivalence_spine i

/-- The icons between morphisms of planes are determined by their modifications. -/
theorem faithful_planeValueTrans : (planeValueTrans (planePlaces.{u} I) A B).Faithful := by
  obtain ⟨i⟩ := nonempty_planeValueTrans_iso A B
  exact faithful_of_written _ i

variable {A B}

/-- The transformations of morphisms of planes keep the indices. -/
theorem keepsIndices_planeValueTrans (F : PlaneHom A B) :
    KeepsIndices ((planeValueTrans (planePlaces.{u} I) A B).obj F) :=
  keepsIndices_familyTrans (planePlaces I) (GridHom.ofPlaneHom F)

/-- The transformations that keep the indices and are equivalences at the grids with a constant
chain are those of the morphisms of planes. -/
theorem exists_planeValueTrans_iso
    {σ : planeValues (planePlaces.{u} I) A ⟶ planeValues (planePlaces.{u} I) B}
    (hσ : KeepsIndices σ) (h : ∀ s : (NDelta.over.{u + 2} I) _⦋0⦌,
      (∃ i, ∀ a b, gridChain s i a = gridChain s i b) → (σ.app s).functor.IsEquivalence) :
    ∃ F, Nonempty ((planeValueTrans (planePlaces.{u} I) A B).obj F ≅ σ) := by
  obtain ⟨i⟩ := nonempty_planeValueTrans_iso A B
  obtain ⟨G, ⟨g⟩⟩ := (planeValuesReading A).exists_writeFunctor_obj_iso (planeValuesReading B) hσ h
  exact exists_iso_of_written _ (planeValuesReading A).isEquivalence_spine i
    keepsIndices_planeValueTrans hσ g

end

/-- The places of the images of pairs of chains. -/
theorem shapeMap_planePlaces {I I' : Fin 2 → SimplexCategory} (f : I' ⟶ I) :
    shapeMap.{u + 2} f ≫ planePlaces.{u} I = planePlaces I' ≫
      nerveMap (GridPlace.base (ColourMap.id 1) (f 0).toOrderHom (f 1).toOrderHom) :=
  rfl

variable (k) in
/-- Planes as diagrams of the families of categories of their grids. -/
def planeDiagrams : PlaneDiagrams k where
  obj {I} A := planeValues (planePlaces I) A
  hom {I} A B := planeValueTrans (planePlaces I) A B
  full A B := full_planeValueTrans A B
  faithful A B := faithful_planeValueTrans A B
  keepsIndices F := keepsIndices_planeValueTrans F
  exists_iso hσ h := exists_planeValueTrans_iso hσ fun s hs => isEquivalence_of_hasInverse (h s hs)
  nonempty_id_iso A := ⟨eqToIso (planeValueTrans_id _ A)⟩
  nonempty_comp_iso F G := ⟨planeValueTransComp _ F G⟩
  exists_trans hX := hX.exists_planeValues
  restrictObj_obj f A := restrictObj_planeValues A (shapeMap_planePlaces f)
  hom_restrict f A B := planeValueTrans_comp_restrictFunctor_heq A B
    (shapeMap_planePlaces f)

end PrTensor
