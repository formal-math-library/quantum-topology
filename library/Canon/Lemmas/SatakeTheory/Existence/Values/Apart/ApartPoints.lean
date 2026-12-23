import Canon.Lemmas.SatakeTheory.Existence.Strata.LabelLoci
import Canon.Lemmas.SatakeTheory.Existence.Values.Apart.JointPoints
import Canon.Lemmas.SatakeTheory.Existence.Values.Joins.GrassmannianLabels

/-!
# Families of points of the Grassmannian with disjoint labels

A prestack in groupoids that maps to copies of the Grassmannian with one label consists of families
of points of the Grassmannian with disjoint labels when its morphisms are the families of morphisms
of the images, these have disjoint labels, and all such families come from its points.

## Main definitions

* `SatakeTheory.imageLabels`: the labelled points of the images.
* `SatakeTheory.IsApart`: families of points with disjoint labels.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands DerivedGeometry LanglandsStatement

namespace SatakeTheory

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {ι : Type} {Q : ClassicalPrestack k}
  (T : ι → (Q.toBasedCategory ⥤ᵇ (grassmannianGerbe k H X 0).toBasedCategory))

/-- The labelled points of the images. -/
def imageLabels : PointLabels X Q ι where
  point i b := testHom (eqToHom ((T i).w_obj b)) ≫
    (grassmannianLabels k H X 0).point (0 : Fin 1) ((T i).obj b)
  map_point i a b φ := by
    refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (congrArg _
      ((grassmannianLabels k H X 0).map_point (0 : Fin 1) ((T i).map φ))))
    refine Eq.trans ?_ (Category.assoc _ _ _)
    rw [← PuncturedDiscData.testHom_comp, ← PuncturedDiscData.testHom_comp, map_p_map, imageMap]
    simp

/-- **The points are the families of points with disjoint labels.** -/
structure IsApart : Prop where
  /-- Morphisms are families. -/
  isJoint : IsJoint T
  /-- Labels are disjoint. -/
  isDisjoint {i j : ι} (hij : i ≠ j) (b : Q.obj) : (imageLabels T).IsDisjoint i j b
  /-- Families with disjoint labels come from a point. -/
  exists_glue {R : CommAlgCat.{u} k} (c : ι → (grassmannianGerbe k H X 0).obj)
    (φ : ∀ i, (grassmannianGerbe k H X 0).p.obj (c i) ⟶ R)
    (hc : ∀ i j, i ≠ j → LiesOffGraphs
      (fun _ : PUnit.{1} => (testHom (φ i) ≫
        (grassmannianLabels k H X 0).point (0 : Fin 1) (c i)).left) (𝟙 _)
      (testHom (φ j) ≫ (grassmannianLabels k H X 0).point (0 : Fin 1) (c j)).left) :
    ∃ (b : Q.obj) (e : R = Q.p.obj b) (g : ∀ i, c i ⟶ (T i).obj b), ∀ i,
      (grassmannianGerbe k H X 0).p.map (g i) = φ i ≫ eqToHom (e.trans ((T i).w_obj b).symm)

end SatakeTheory

end
