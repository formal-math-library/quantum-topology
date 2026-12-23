import Canon.Lemmas.DerivedGeometry.Postnikov.DiscreteFibres
import Canon.Lemmas.DerivedGeometry.Postnikov.SplitComparison
import Canon.Lemmas.InfinityCat.LocalRigidification
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystemsP1.Rigidification

/-!
# Rigidified glued families over discrete algebras

Local systems on a scheme covered by two opens are glued pairs of local systems on the opens, and
evaluation at a point of the first open is evaluation of the first component.  So rigidified glued
families have contractible fibres over discrete algebras once rigidified local systems have them
over ordinary algebras.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits AlgebraicGeometry Simplicial
open DerivedGeometry InfinityCat SatakeTheory.RankOne.InfinityCat Opposite

noncomputable section

namespace SatakeTheory.RankOne.LanglandsStatement

open _root_.LanglandsStatement

variable {k : Type u} [CommRing k] {X U₁ : Over (Spec (CommRingCat.of k))}

/-- Evaluation at the image of a point of an open is evaluation after restriction to the open. -/
theorem precomp_evalSection_pointSection (c : U₁ ⟶ X)
    (p : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ U₁)
    (W : Over (animatedAlgebras k : SSet.{u + 1})) :
    mappingFibration.precomp (chartDeRhamMap c) W ≫
        mappingFibration.evalSection (pointSection p) W =
      mappingFibration.evalSection (pointSection (p ≫ c)) W := by
  refine Over.OverMorphism.ext ?_
  rw [← pointSection_comp]
  have h := mappingFibration.comp_evalSection_precomp (chartDeRhamMap c) (pointSection p)
    (𝟙 (mappingFibration (schemeDeRham X).obj W))
  rw [Category.id_comp, Category.id_comp] at h
  exact h.symm

end SatakeTheory.RankOne.LanglandsStatement

end
