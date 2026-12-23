import Canon.Lemmas.StatementNotions.WebsterWilliamson.Edge.CubeModules
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Edge.IteratedCone
import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence

/-!
# Additive functors and cubes

Additive functors commute with the complex of a cube. So the cohomology of the values of an additive
functor on the iterated cones of a list of letters is that of the cube of its values.

## Main results

* `StatementNotions.WebsterWilliamson.Edge.mapCubeComplexIso`: additive functors and the complex of a
  cube.
* `StatementNotions.WebsterWilliamson.Edge.nonempty_homology_iteratedCone_equiv`: the cohomology.
-/

universe v u

open CategoryTheory Limits

noncomputable section

namespace StatementNotions.WebsterWilliamson.Edge

variable {A : Type*} [Category* A] [Preadditive A] [HasFiniteBiproducts A] {B : Type*} [Category* B]
  [Preadditive B] [HasFiniteBiproducts B] {m : ℕ} (F : A ⥤ B) [F.Additive]
  (G : Finset (Fin m) ⥤ A)

/-- An additive functor keeps the terms of the complex of a cube. -/
def mapLayerIso (c : ℤ) : (⨁ fun T : Layer m c ↦ (G ⋙ F).obj T.1) ≅
    F.obj (⨁ fun T : Layer m c ↦ G.obj T.1) :=
  (F.mapBiproduct fun T : Layer m c ↦ G.obj T.1).symm

theorem toLayer_mapLayerIso {T S : Finset (Fin m)} (h : T ≤ S) {c : ℤ} (hS : (S.card : ℤ) = c) :
    toLayer (G ⋙ F) h hS ≫ (mapLayerIso F G c).hom = F.map (toLayer G h hS) := by
  rw [toLayer, toLayer, F.map_comp, Category.assoc]
  exact congrArg _ (biproduct.ι_desc _ _)

theorem mapLayerIso_cubeD {c c' : ℤ} (h : c + 1 = c') :
    (mapLayerIso F G c).hom ≫ F.map (cubeD G c c') =
      cubeD (G ⋙ F) c c' ≫ (mapLayerIso F G c').hom := by
  refine biproduct.hom_ext' _ _ fun T ↦ ?_
  rw [← toLayer_le_refl, ← Category.assoc, toLayer_mapLayerIso, ← F.map_comp, toLayer_cubeD _ _ _ h,
    ← Category.assoc, toLayer_cubeD _ _ _ h, F.map_sum, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases ha : a ∉ T.1
  · rw [dif_pos ha, dif_pos ha, F.map_zsmul, Preadditive.zsmul_comp, toLayer_mapLayerIso]
  · rw [dif_neg ha, dif_neg ha, F.map_zero, zero_comp]

/-- Additive functors commute with the complex of a cube. -/
def mapCubeComplexIso : cubeComplex.obj (G ⋙ F) ≅
    (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj (cubeComplex.obj G) :=
  HomologicalComplex.Hom.isoOfComponents (mapLayerIso F G) fun _ _ h ↦ mapLayerIso_cubeD F G h

section Modules

variable {D : Type*} [Category* D] [Preadditive D] [HasFiniteBiproducts D] [HasBinaryBiproducts D]
  [HasZeroObject D] {K : Type u} [CommRing K] (H : D ⥤ ModuleCat.{v} K) [H.Additive]

/-- The cohomology of the values of an additive functor on the iterated cones of a list of letters
is that of the cube of its values on the vertices. -/
theorem nonempty_homology_iteratedCone_equiv (L : List (Letter D)) (E : D) (c c' : ℤ)
    (h : L.length + (L.map Letter.shift).sum + c = c') :
    Nonempty (((H.mapHomologicalComplex (ComplexShape.up ℤ)).obj ((iteratedCone L).obj E)).homology
      c ≃ₗ[K] CubeHomology (G := fun T ↦ ((vertex L).flip.obj E ⋙ H).obj T)
        (edgeMap ((vertex L).flip.obj E ⋙ H)) c') := by
  obtain ⟨e⟩ := nonempty_iteratedCone_iso L
  obtain ⟨i⟩ := nonempty_homology_equiv_cubeHomology ((vertex L).flip.obj E ⋙ H) c'
  let N : ℤ := L.length + (L.map Letter.shift).sum
  let j : (H.mapHomologicalComplex (ComplexShape.up ℤ)).obj ((iteratedCone L).obj E) ≅
      (cubeComplex.obj ((vertex L).flip.obj E ⋙ H))⟦N⟧ :=
    (H.mapHomologicalComplex (ComplexShape.up ℤ)).mapIso (e.app E) ≪≫
      ((H.mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso N).app _ ≪≫
        (shiftFunctor _ N).mapIso (mapCubeComplexIso H _).symm
  exact ⟨((HomologicalComplex.homologyFunctor _ _ c).mapIso j ≪≫
    (CochainComplex.ShiftSequence.shiftIso _ N c c' h).app _).toLinearEquiv.trans i⟩

end Modules

end StatementNotions.WebsterWilliamson.Edge
