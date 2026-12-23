import Canon.Lemmas.DerivedGeometry.Postnikov.Comparison
import Canon.Lemmas.InfinityCat.DiscreteSpacesEquivalence
import Canon.Lemmas.InfinityCat.StrictArrows
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.EtaleLift.PointsInvertible
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.EtaleLift.PointsNerve
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.EtaleLift.SplitDerivation

/-!
# All commutative dg algebras, with maps with forms

The construction of the infinity-category of semifree algebras makes sense for every commutative
dg algebra: a simplex of maps from `A` to `B` is a family of maps `A ⊗ Ω(Δⁿ) ⟶ B ⊗ Ω(Δⁿ)` that
fixes the forms.  The functor of points still gives a map to animated algebras, which extends
`toAnimated`.  Over a `ℚ`-algebra it inverts the maps of connective algebras bijective on homology,
so strict diagrams of connective algebras and their resolutions give equivalent diagrams of
animated algebras.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  SimplicialCategory InfinityCat.FunctorNerve

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry

variable (k : Type u) [CommRing k]

section Invertible

attribute [local instance] uliftCategory

variable {k} [Algebra ℚ k]

attribute [local instance] SSet.quasicategory_infinityCategoryOfSpaces in
/-- A map of connective algebras bijective on homology has an invertible map of functors of
points. -/
theorem IsHomologyBijective.isInvertibleEdge_cyclePointsMap {A B : CommDGAlgCat.{u} k}
    (hA : ∀ i < 0, A.obj.deg i = ⊥) (hB : ∀ i < 0, B.obj.deg i = ⊥) {f : A ⟶ B}
    (hf : IsHomologyBijective f) :
    ((ihom (opIndex (PolynomialAlgebraCat k))).obj
        SSet.infinityCategoryOfSpaces.{u}).IsInvertibleEdge
      ((kanPresheaves (PolynomialAlgebraCat k)).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (cyclePointsMap f))) := by
  let cls := InfinityCat.nerveClasses (kanPresheaves (PolynomialAlgebraCat k))
  have iso_iff : ∀ {F G : (PolynomialAlgebraCat k)ᵒᵖ ⥤ InfinityCat.Kan.{u}} (η : F ⟶ G),
      ((ihom (opIndex (PolynomialAlgebraCat k))).obj
        SSet.infinityCategoryOfSpaces.{u}).IsInvertibleEdge
          ((kanPresheaves (PolynomialAlgebraCat k)).app (op ⦋1⦌) (ComposableArrows.mk₁ η)) ↔
        IsIso (cls.map η) := fun η =>
    SSet.isInvertibleEdge_iff_isIso_homMk ((nerve.edgeMk η).map (kanPresheaves _))
  have hconn : ∀ {C : CommDGAlgCat.{u} k}, (∀ i < 0, C.obj.deg i = ⊥) →
      IsHomologyBijective (resolutionProj C) ∧
        IsIso (cls.map (cyclePointsMap (resolutionProj C))) := fun {C} hC =>
    have hs := surjective_resolutionProj C fun i hi a ha => (Submodule.mem_bot k).1 (hC i hi ▸ ha)
    ⟨isHomologyBijective_of_surjective _ hs (resolutionProj_exists_primitive C),
      (iso_iff _).1 (DerivedGeometry.isInvertibleEdge_cyclePointsMap _ hs
        (resolutionProj_exists_primitive C))⟩
  let R : SemifreeObj k := resolvedAlgebra A
  let S : SemifreeObj k := resolvedAlgebra B
  have hres : IsHomologyBijective (resolutionMap f) :=
    (hconn hB).1.of_trans (by
      rw [resolutionMap_proj]
      exact (hconn hA).1.trans hf)
  have hiso : IsIso (cls.map (cyclePointsMap (resolutionMap f))) := by
    refine (iso_iff _).1 ?_
    have h := (SSet.isInvertibleEdge_iff_isIso_homMk _).2
      ((InfinityCat.isInvertibleEdge_iff_isIso_class _).1 (InfinityCat.IsInvertibleEdge.map
        (hres.isInvertibleEdge (X := R) (Y := S)) (toPresheaves k)))
    have e : ((kanPresheaves (PolynomialAlgebraCat k)).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (cyclePointsMap (resolutionMap f)))) =
        ((edgeOfHom R S (homOfMap (resolutionMap f))).map (toPresheaves k)).edge := by
      refine Eq.trans ?_ (congrArg (fun F => F.app (op ⦋1⦌)
        (ComposableArrows.mk₁ (homOfMap (resolutionMap f) : R ⟶ S)))
          (ofNerve_toPresheaves k)).symm
      exact congrArg ((kanPresheaves (PolynomialAlgebraCat k)).app (op ⦋1⦌))
        (nerveMap_app_mk₁ (semifreePoints k) (homOfMap (resolutionMap f) : R ⟶ S)).symm
    exact e ▸ h
  have := (hconn hA).2
  have := (hconn hB).2
  refine (iso_iff _).2 ?_
  have h : cls.map (cyclePointsMap (resolutionProj A)) ≫ cls.map (cyclePointsMap f) =
      cls.map (cyclePointsMap (resolutionMap f)) ≫ cls.map (cyclePointsMap (resolutionProj B)) := by
    rw [← cls.map_comp, ← cls.map_comp, ← cyclePointsMap_comp, ← cyclePointsMap_comp,
      resolutionMap_proj]
  have : IsIso (cls.map (cyclePointsMap (resolutionProj A)) ≫ cls.map (cyclePointsMap f)) := by
    rw [h]; infer_instance
  exact IsIso.of_isIso_comp_left (cls.map (cyclePointsMap (resolutionProj A))) _

end Invertible

end SatakeTheory.RankOne.DerivedGeometry

end
