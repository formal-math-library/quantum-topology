import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Sections.GroundValue
import Canon.Lemmas.DerivedGeometry.CorepresentedPoints
import Canon.Lemmas.DerivedGeometry.PointStack
import Canon.Lemmas.DerivedGeometry.PullbackOfEquivalence
import Canon.Lemmas.DerivedGeometry.SchemeStacks.OrdinaryPoints
import Canon.Lemmas.InfinityCat.UniversalMapUnique
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.BaseChange.Proofs.LocallyProduct

/-!
# The stack of the point scheme

The scheme `Spec k` has one point over every algebra, and the ground ring is initial among animated
algebras, so the map of its animated points to the point prestack is universal among maps to
derived stacks.  Hence pullback of sheaves from the point to the stack of `Spec k` is an
equivalence.

## Main results

* `LanglandsSpectral.RankOne.isEquivalence_underlyingPullback_toPoint_schemeStack`
-/

universe u

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
  InfinityCat AlgebraicGeometry DerivedGeometry SatakeTheory.RankOne.DerivedGeometry
  DerivedGeometry.Prestack SatakeTheory.RankOne.DerivedGeometry.Prestack

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral.RankOne

variable {k : Type u} [Field k] [CharZero k]

/-- The map of the animated points of `Spec k` to the point is universal among maps to derived
stacks. -/
theorem isUniversalMapTo_point_schemeOrdinaryPoints :
    IsUniversalMapTo IsDerivedStack
      (Over.homMk ((schemeOrdinaryPoints k).obj
        (Over.mk (𝟙 (AlgebraicGeometry.Spec (CommRingCat.of k))))).hom
        (Category.comp_id _) :
        (schemeOrdinaryPoints k).obj (Over.mk (𝟙 (AlgebraicGeometry.Spec (CommRingCat.of k)))) ⟶
        (Prestack.point k).obj) := by
  let X : Over (AlgebraicGeometry.Spec (CommRingCat.of k)) := Over.mk (𝟙 _)
  let P := ClassicalPrestack.ofFunctor ((Scheme.schemePoints (CommRingCat.of k)).obj X)
  let F := (Scheme.schemePoints (CommRingCat.of k)).obj X
  have hu : ∀ R, Unique (F.obj R) := fun R =>
    ⟨⟨(Over.mkIdTerminal (X := AlgebraicGeometry.Spec (CommRingCat.of k))).from _⟩,
      fun f => (Over.mkIdTerminal (X := AlgebraicGeometry.Spec (CommRingCat.of k))).hom_ext _ _⟩
  let a : F.Elements := ⟨CommAlgCat.of k k, (hu _).default⟩
  have ha : Limits.IsInitial a := Limits.IsInitial.ofUniqueHom
    (fun b => CategoryOfElements.homMk a b (CommAlgCat.isInitialSelf.to _)
      (((hu _).uniq _).trans ((hu _).uniq _).symm))
    fun b f => CategoryOfElements.ext F _ _ (CommAlgCat.isInitialSelf.hom_ext _ _)
  let A := (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
    (ComposableArrows.mk₀ (CommAlgCat.of k k))
  have := animatedAlgebras.quasicategory k
  have hA : IsStronglyInitial A :=
    isStronglyInitial_ofAlgebraFunctor_self (isEquivalence_toAnimated k)
  let v : Δ[0] ⟶ P.animatedPoints.left := SSet.const (ComposableArrows.mk₀ a)
  have hv : SSet.leftAnodyne v := leftAnodyne_const_of_isInitial ha
  have hvA : v ≫ P.animatedPoints.hom = SSet.const A := by
    change SSet.const (ComposableArrows.mk₀ a) ≫ P.animatedPoints.hom = _
    refine (SSet.const_comp _ _).trans ?_
    exact congrArg _ (congrArg ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌))
      (ComposableArrows.ext₀ rfl))
  let i : Over.mk (SSet.const A : Δ[0] ⟶ animatedAlgebras k) ⟶ P.animatedPoints :=
    Over.homMk v hvA
  refine ⟨(Prestack.point k).property, point.isDerivedStack k,
    fun W hW _ => SSet.isLocalAlong_of_comp_leftAnodyne i _ hv ?_ hW⟩
  change SSet.leftAnodyne (v ≫ P.animatedPoints.hom)
  rw [hvA, ← SSet.yonedaEquiv_symm_zero]
  exact hA.leftAnodyne

/-- **Sheaves on the stack of `Spec k` are those on the point.** -/
theorem isEquivalence_underlyingPullback_toPoint_schemeStack
    [InnerFibration (moduleFamilyProj k)] [Quasicategory (moduleFamily k)] {W : Prestack k}
    {η : (schemeOrdinaryPoints k).obj (Over.mk (𝟙 (AlgebraicGeometry.Spec (CommRingCat.of k)))) ⟶
       W.obj}
    (hη : IsUniversalMapTo IsDerivedStack η) :
    InfinityCat.IsEquivalence (underlyingPullback (toPoint W)) := by
  have := animatedAlgebras.quasicategory k
  have := W.property.innerFibration
  have : Quasicategory W.obj.left := quasicategory_of_innerFibration W.obj.hom
  have : Quasicategory (Prestack.point k).obj.left := animatedAlgebras.quasicategory k
  obtain ⟨e, he, -⟩ :=
    hη.exists_isEquivalenceOver isUniversalMapTo_point_schemeOrdinaryPoints
  rw [toPoint_ext (toPoint W) (ObjectProperty.homMk e)]
  exact isEquivalence_underlyingPullback_of_isEquivalence _ he.isEquivalence

end SatakeTheory.RankOne.LanglandsSpectral.RankOne

end
