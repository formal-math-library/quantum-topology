import Canon.Lemmas.LanglandsStatement.GrassmannianGerbe.Fibre
import Canon.Lemmas.SatakeTheory.Existence.Values.Joins.Proofs.GrassmannianClasses
import Canon.Lemmas.SatakeTheory.Unique.Lines.Proofs.LineClasses

/-!
# The curve at a rational point

Over the affine Grassmannian at a rational point of a curve the labelled point is constant.

## Main definitions and results

* `SatakeTheory.LocalHecke.constantPoint`: a rational point of a scheme, over each algebra.
* `SatakeTheory.LocalHecke.inclusion_comp_curvePoint`: the labelled point over the affine
  Grassmannian at a rational point.
-/

universe u

open CategoryTheory AlgebraicGeometry Opposite DerivedGeometry DerivedGeometry.Prestack InfinityCat
  ClassicalLanglands LanglandsStatement SSet LanglandsSpectral LanglandsTheory

noncomputable section

namespace SatakeTheory.LocalHecke

section

variable {k : Type u} [Field k] {X Y : Over (Spec (CommRingCat.of k))}
  (x : testScheme (CommAlgCat.of k k) ⟶ X)

/-- The value of a rational point of a scheme over an algebra. -/
@[reducible] def constantValue (R : CommAlgCat.{u} k) : testScheme R ⟶ X :=
  testHom (CommAlgCat.ofHom (Algebra.ofId k R)) ≫ x

theorem testHom_constantValue {R R' : CommAlgCat.{u} k} (φ : R ⟶ R') :
    testHom φ ≫ constantValue x R = constantValue x R' :=
  (Category.assoc _ _ _).symm.trans (congrArg (· ≫ x)
    ((PuncturedDiscData.testHom_comp _ _).symm.trans
      (congrArg testHom (CommAlgCat.hom_ext (Subsingleton.elim _ _)))))

/-- A rational point of a scheme, over each algebra. -/
def constantPoint : (ClassicalPrestack.base k).toBasedCategory ⥤ᵇ (ClassicalPrestack.ofFunctor
    ((Scheme.schemePoints (CommRingCat.of k)).obj X)).toBasedCategory :=
  ClassicalPrestack.toFunctor (W := ClassicalPrestack.base k)
    (F := (Scheme.schemePoints (CommRingCat.of k)).obj X) (constantValue x)
    (testHom_constantValue x)

/-- Maps of schemes take rational points to rational points. -/
theorem constantPoint_comp (f : X ⟶ Y) :
    (constantPoint x).comp (ClassicalPrestack.ofFunctorMap
      ((Scheme.schemePoints (CommRingCat.of k)).map f)) = constantPoint (x ≫ f) := by
  have h (R : CommAlgCat.{u} k) : ClassicalPrestack.valueAt (W := ClassicalPrestack.base k)
      (constantPoint (x ≫ f)) R = constantValue (x ≫ f) R :=
    ClassicalPrestack.valueAt_toFunctor (W := ClassicalPrestack.base k)
      (F := (Scheme.schemePoints (CommRingCat.of k)).obj Y) (constantValue (x ≫ f))
      (testHom_constantValue (x ≫ f)) R
  refine ClassicalPrestack.ext_of_valueAt fun R => Eq.trans ?_ (h R).symm
  let p : ((Scheme.schemePoints (CommRingCat.of k)).obj Y).obj R := constantValue x R ≫ f
  exact (Functor.map_id_apply ((Scheme.schemePoints (CommRingCat.of k)).obj Y) R p).trans
    (Category.assoc _ _ _)

end

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))}

/-- Over the affine Grassmannian at a rational point, the labelled point is that point. -/
theorem inclusion_comp_curvePoint [IsProper X.hom]
    (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
    (x : testScheme (CommAlgCat.of k k) ⟶ X) :
    (grassmannianGerbeAt.inclusion (H := H) x).comp ((grassmannianChains hL 0).comp
      (curvePoint hL (0 : Fin 1))) =
        (grassmannianGerbeAt (H := H) x).toFinal.comp (constantPoint x) := by
  refine ClassicalPrestack.ext_of_valueAt fun A => ?_
  exact congrArg (((Scheme.schemePoints (CommRingCat.of k)).obj X).map (𝟙 _)) (A.property _)

end SatakeTheory.LocalHecke
