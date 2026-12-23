import Canon.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence
import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.DiscreteConerves
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.AnimatedLocality
import Canon.Lemmas.LanglandsStatement.CentralTwistFixtures
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.DiscreteRigidified.Proofs.FinitePointsLocality

/-!
# Maps out of a de Rham prestack from étale local points

Points of a scheme over reduced algebras that exist étale locally suffice to give maps from its de
Rham prestack to derived stacks, and to compare them.

## Main definitions and results

* `SatakeTheory.deRhamPoints`: the points over reduced algebras.
* `SatakeTheory.exists_map_of_points`: maps from maps on étale local points.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat MonoidalCategory CartesianMonoidalCategory
  DerivedGeometry AlgebraicGeometry LanglandsStatement
open CentralTwistFixtures (discreteReduction ofAlgebraFunctor_reducedPiZero)

namespace SatakeTheory

section Local

variable {B : SSet.{u}} [Quasicategory B] {K₀ K D J V : Over B} (i : K₀ ⟶ K) (u : K ⟶ D) (j : J ⟶ K)

/-- A map on a local part extends along a second map, in a way compatible with maps to objects for
which both parts are local. -/
theorem exists_extension_of_isLocalAlong (hV : leftFibrations V.hom)
    (hu : ∀ {W : Over B}, leftFibrations W.hom → IsLocalAlong (i ≫ u) W) (hj : IsLocalAlong j V)
    (w : J ⟶ V) : ∃ t : D ⟶ V, ∀ {S : Over B} (_ : leftFibrations S.hom) (_ : IsLocalAlong j S)
      (ι : V ⟶ S) (f : D ⟶ S),
      AreNaturallyEquivalentOver S.hom (w ≫ ι).left (j ≫ u ≫ f).left →
        AreNaturallyEquivalentOver S.hom (t ≫ ι).left f.left := by
  obtain ⟨w', hw'⟩ := hj.exists_comp_areNaturallyEquivalentOver hV w
  obtain ⟨t, ht⟩ := (hu hV).exists_comp_areNaturallyEquivalentOver hV (i ≫ w')
  refine ⟨t, fun {S} hS hjS ι f h => ?_⟩
  have := hS.innerFibration
  have hq := hS.isCoCartesianFibration
  have h₁ : AreNaturallyEquivalentOver S.hom (w' ≫ ι).left (u ≫ f).left := by
    refine hjS.areNaturallyEquivalentOver hS (CatTransfer.areNaturallyEquivalentOver_trans hq ?_ h)
    have := CatTransfer.areNaturallyEquivalentOver_comp_right (r := S.hom) ι.left (Over.w ι) hw'
    simp only [Over.comp_left, Category.assoc] at this ⊢
    exact this
  refine (hu hS).areNaturallyEquivalentOver hS (CatTransfer.areNaturallyEquivalentOver_trans hq
    (?_ : AreNaturallyEquivalentOver S.hom _ (i ≫ w' ≫ ι).left) ?_)
  · have := CatTransfer.areNaturallyEquivalentOver_comp_right (r := S.hom) ι.left (Over.w ι) ht
    simp only [Over.comp_left, Category.assoc] at this ⊢
    exact this
  · have := CatTransfer.areNaturallyEquivalentOver_comp_left i.left h₁
    simp only [Over.comp_left, Category.assoc] at this ⊢
    exact this

end Local

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))

/-- The points of a scheme over reduced algebras. -/
abbrev deRhamPoints : CommAlgCat.{u} k ⥤ Type u :=
  discreteReduction k ⋙ (Scheme.schemePoints (CommRingCat.of k)).obj X

/-- They are points of the de Rham prestack. -/
def toDeRham :
    (ClassicalPrestack.ofFunctor (deRhamPoints X)).animatedPoints ⟶ (schemeDeRham X).obj :=
  Over.homMk (PointedPoints.toDeRham (ofAlgebraFunctor_reducedPiZero k)) rfl

variable {X}

/-- The inclusion of a part of the points, on prestacks in groupoids. -/
abbrev partIncl {F : CommAlgCat.{u} k ⥤ Type u} (P : Subfunctor F) :
    (ClassicalPrestack.ofFunctor P.toFunctor).toBasedCategory ⥤ᵇ
      (ClassicalPrestack.ofFunctor F).toBasedCategory :=
  ClassicalPrestack.ofFunctorMap P.ι

/-- **Derived stacks are local along étale local parts.** -/
theorem isLocalAlong_partIncl [CharZero k] {F : CommAlgCat.{u} k ⥤ Type u} (P : Subfunctor F)
    (hP : ∀ (R : CommAlgCat.{u} k) (y : F.obj R), ∃ (R' : CommAlgCat.{u} k) (f : R ⟶ R'),
      f.hom.toRingHom.Etale ∧ f.hom.toRingHom.FaithfullyFlat ∧ F.map f y ∈ P.obj R')
    {V : Over (animatedAlgebras k)} (hV : IsDerivedStack V) :
    IsLocalAlong (ClassicalPrestack.animatedPointsMap (partIncl P)) V := by
  have : (partIncl P).toFunctor.Full := ⟨fun {_ _} g => ⟨⟨g.1, Subtype.ext g.2⟩, Subtype.ext rfl⟩⟩
  have : (partIncl P).toFunctor.Faithful :=
    ⟨fun {_ _} _ _ h => Subtype.ext (congrArg (fun e => e.val) h :)⟩
  refine ClassicalPrestack.isLocalAlong_animatedPointsMap
    (fun C hC => ⟨_, _, _, hC.isAugmentedCechConerve_ofAlgebra (isEquivalence_toAnimated k)⟩)
    (partIncl P) (fun ⟨R, y⟩ => ?_) hV
  obtain ⟨R', f, hE, hF, hy⟩ := hP R y
  exact ⟨⟨R', ⟨F.map f y, hy⟩⟩, ⟨f, rfl⟩, hE, hF⟩

/-- **Maps out of the de Rham prestack from étale local points.** -/
theorem exists_map_of_points [CharZero k] [LocallyOfFiniteType X.hom] [IsSeparated X.hom]
    (P : Subfunctor (deRhamPoints X))
    (hP : ∀ (R : CommAlgCat.{u} k) (y : (deRhamPoints X).obj R), ∃ (R' : CommAlgCat.{u} k)
      (f : R ⟶ R'), f.hom.toRingHom.Etale ∧ f.hom.toRingHom.FaithfullyFlat ∧
        (deRhamPoints X).map f y ∈ P.obj R')
    {V : Prestack k} (hV : IsDerivedStack V.obj)
    (w : (ClassicalPrestack.ofFunctor P.toFunctor).animatedPoints ⟶ V.obj) :
    ∃ t : schemeDeRham X ⟶ V, ∀ {S : Prestack k} (_ : IsDerivedStack S.obj) (ι : V ⟶ S)
      (f : schemeDeRham X ⟶ S), AreNaturallyEquivalentOver S.proj (w ≫ ι.hom).left
        (ClassicalPrestack.animatedPointsMap (partIncl P) ≫ toDeRham X ≫ f.hom).left →
          AreNaturallyEquivalentOver S.proj (Prestack.Hom.points (t ≫ ι))
            (Prestack.Hom.points f) := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨t, ht⟩ := exists_extension_of_isLocalAlong
    (i := (Over.homMk (nerveMap PointedPoints.incl) rfl :
      Over.mk (nerveMap (PointedPoints.incl (Ψ := discreteReduction k) (X := X)) ≫
        nerveMap PointedPoints.alg ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶
          (ClassicalPrestack.ofFunctor (deRhamPoints X)).animatedPoints)) (toDeRham X)
    (ClassicalPrestack.animatedPointsMap (partIncl P)) V.property
    (fun hW => PointedPoints.isLocalAlong_incl (ofAlgebraFunctor_reducedPiZero k)
      (isEquivalence_toAnimated k) hW) (isLocalAlong_partIncl P hP hV) w
  exact ⟨ObjectProperty.homMk t, fun {S} hS ι f h =>
    ht S.property (isLocalAlong_partIncl P hP hS) ι.hom f.hom h⟩

end SatakeTheory

end
