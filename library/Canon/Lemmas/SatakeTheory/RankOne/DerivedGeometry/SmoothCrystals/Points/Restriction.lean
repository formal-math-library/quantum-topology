import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.LeftFibration
import Canon.Lemmas.InfinityCat.LeftFibrationTransport
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.DeRhamLine.FinitePointSections
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals.Points.ReductionPoints

/-!
# D-modules as sections over the classical points

Let `η` exhibit the points of a scheme `X` on ordinary algebras as those of a prestack `Y`.  If
`Y_dR` receives universally its points over algebras of finite type, restriction of coCartesian
sections of the family of modules from the dg points of `Y_dR` to the classical points of `X` is an
equivalence: over the resolved algebras of finite type the dg points of `Y_dR` are the classical
points of `X`, and the resolved algebras are the discrete ones up to a natural equivalence.

## Main results

* `DerivedGeometry.ReductionPoint.exists_equivalence_restrictedPoints`: the comparison.
* `DerivedGeometry.ReductionPoint.isEquivalence_restrict`: restriction is an equivalence.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
  AlgebraicGeometry

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry.ReductionPoint

open _root_.DerivedGeometry
open SatakeTheory.RankOne.DerivedGeometry.DeRhamLine (finiteTypeAlgebras finiteTypeEmbedding)

/-- Isomorphic functors have isomorphic nerves of elements. -/
theorem nerveMap_map_hom_inv {A : Type (u + 1)} [Category.{u} A] {F G : A ⥤ Type u} (τ : F ≅ G) :
    nerveMap (CategoryOfElements.map τ.hom) ≫ nerveMap (CategoryOfElements.map τ.inv) = 𝟙 _ := by
  change nerveMap (CategoryOfElements.map τ.hom ⋙ CategoryOfElements.map τ.inv) =
    nerveMap (𝟭 F.Elements)
  refine congrArg nerveMap (elementsFunctor_ext rfl fun z => congrArg (Sigma.mk _) ?_)
  exact τ.hom_inv_id_app_apply z.1 z.2

/-- Along an isomorphic functor the elements of a composite still form a pullback. -/
theorem isPullback_nerveMap_map_comp_elementsBaseMap {A B : Type (u + 1)} [Category.{u} A]
    [Category.{u} B] {T T' : A ⥤ B} (σ : T' ≅ T) (F : B ⥤ Type u) :
    IsPullback
      (nerveMap (CategoryOfElements.map (Functor.whiskerRight σ.hom F) ⋙ elementsBaseMap T F))
      (nerveMap (CategoryOfElements.π (T' ⋙ F))) (nerveMap (CategoryOfElements.π F))
      (nerveMap T) := by
  let τ : T' ⋙ F ≅ T ⋙ F := Functor.isoWhiskerRight σ F
  have : IsIso (nerveMap (CategoryOfElements.map τ.hom)) :=
    ⟨⟨nerveMap (CategoryOfElements.map τ.inv), nerveMap_map_hom_inv τ,
      nerveMap_map_hom_inv τ.symm⟩⟩
  have sq : IsPullback (nerveMap (CategoryOfElements.map τ.hom))
      (nerveMap (CategoryOfElements.π _)) (nerveMap (CategoryOfElements.π (T ⋙ F)))
      (𝟙 (nerve A : SSet.{u + 1})) :=
    IsPullback.of_horiz_isIso ⟨(Category.comp_id _).symm⟩
  have h := sq.paste_horiz (isPullback_nerve_elementsBaseMap T F).flip
  rw [Category.id_comp] at h
  exact h

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {Y : Prestack k} (η : (schemeOrdinaryPoints k).obj X ⟶ Y.obj)

variable (k) in
/-- The animated algebras of the resolutions of the algebras of finite type. -/
abbrev resolvedEmbedding :
    (nerve (finiteTypeAlgebras k).FullSubcategory : SSet.{u + 1}) ⟶ animatedAlgebras k :=
  nerveMap (finiteTypeAlgebras k).ι ≫ resolvedPoints k ≫ toAnimated k

/-- A classical point as a point of the de Rham prestack over a resolved algebra. -/
theorem range_toRestricted_le :
    Subcomplex.range (lift
        (toDgPoints η ≫ (Prestack.dgPoints (Prestack.deRham Y)).ι ≫ fst _ _)
        (nerveMap (CategoryOfElements.π _) :
          nerve (ReductionPoint X) ⟶ nerve (finiteTypeAlgebras k).FullSubcategory)) ≤
      Prestack.restrictedPoints (Prestack.deRham Y) (resolvedEmbedding k) := by
  rintro d _ ⟨x, rfl⟩
  refine ((toDgPoints η).app d x).2.trans ?_
  exact congrArg ((toAnimated k).app d)
    (ConcreteCategory.congr_hom (NatTrans.congr_app (toDgPoints_algebra η) d) x)

/-- The classical points as points of the de Rham prestack over the resolved algebras. -/
def toRestricted : nerve (ReductionPoint X) ⟶
    (Prestack.restrictedPoints (Prestack.deRham Y) (resolvedEmbedding k) : SSet.{u + 1}) :=
  Subcomplex.lift _ (range_toRestricted_le η)

/-- The points below are those of the dg points. -/
theorem toRestricted_point :
    toRestricted η ≫ Prestack.restrictedPoints.point (Prestack.deRham Y) (resolvedEmbedding k) =
      toDgPoints η ≫ (Prestack.dgPoints (Prestack.deRham Y)).ι ≫ fst _ _ :=
  (Subcomplex.lift_ι_assoc _ _ _).trans (lift_fst _ _)

variable (k) in
/-- The reduced components of the resolved algebras of finite type. -/
theorem resolvedEmbedding_reducedPiZero :
    resolvedEmbedding k ≫ animatedAlgebras.reducedPiZero k =
      nerveMap ((finiteTypeAlgebras k).ι ⋙ resolvedReduction k) :=
  calc resolvedEmbedding k ≫ animatedAlgebras.reducedPiZero k
      = nerveMap (finiteTypeAlgebras k).ι ≫
          (resolvedPoints k ≫ ClosedSupport.dgReducedPiZero k) := by
        simp only [resolvedEmbedding, ClosedSupport.dgReducedPiZero, Category.assoc]
    _ = nerveMap (finiteTypeAlgebras k).ι ≫ nerveMap (resolvedReduction k) := by
        rw [resolvedPoints_reducedPiZero]
    _ = _ := nerveMap_trans _ _

variable (Y) in
/-- The points of the de Rham prestack over the resolved algebras of finite type. -/
theorem isPullback_restrictedPoints :
    IsPullback
      (Prestack.restrictedPoints.point (Prestack.deRham Y) (resolvedEmbedding k) ≫
        ClosedSupport.deRhamClassicalPoint Y)
      (Prestack.restrictedPoints.base (Prestack.deRham Y) (resolvedEmbedding k))
      (classicalPointsAlgebra Y.obj)
      (nerveMap ((finiteTypeAlgebras k).ι ⋙ resolvedReduction k)) := by
  have h := (isPullback_fibreProduct (Prestack.deRham Y).proj (resolvedEmbedding k)).paste_horiz
    (ClosedSupport.isPullback_deRhamClassicalPoint Y)
  rwa [resolvedEmbedding_reducedPiZero] at h

variable (X) in
/-- The classical points are the points of the scheme in the reduced resolved algebras. -/
theorem isPullback_toSchemePoint :
    IsPullback (nerveMap (toSchemePoint X))
      (nerveMap (CategoryOfElements.π _) :
        nerve (ReductionPoint X) ⟶ nerve (finiteTypeAlgebras k).FullSubcategory)
      (nerveMap (CategoryOfElements.π ((Scheme.schemePoints (CommRingCat.of k)).obj X)))
      (nerveMap ((finiteTypeAlgebras k).ι ⋙ resolvedReduction k)) :=
  isPullback_nerveMap_map_comp_elementsBaseMap
    (Functor.isoWhiskerLeft (finiteTypeAlgebras k).ι (resolvedReductionIso k).symm)
    ((Scheme.schemePoints (CommRingCat.of k)).obj X)

/-- Over the resolved algebras the classical points are all the points of the de Rham prestack. -/
theorem isEquivalence_toRestricted
    (hη : InfinityCat.IsEquivalence (schemeOnClassicalPoints η)) :
    InfinityCat.IsEquivalence (toRestricted η) := by
  have hp : leftFibrations
      (nerveMap (CategoryOfElements.π ((Scheme.schemePoints (CommRingCat.of k)).obj X))) :=
    (ClassicalPrestack.ofFunctor
      ((Scheme.schemePoints (CommRingCat.of k)).obj X)).leftFibrations_pointsProjection
  have hq := ClosedSupport.leftFibrations_classicalPointsAlgebra Y
  have := hp.innerFibration
  have := hq.innerFibration
  have he := hη.isEquivalenceOver hp.isCoCartesianFibration hq.isCoCartesianFibration rfl
  refine he.isEquivalence_baseChange (isPullback_toSchemePoint X)
    (isPullback_restrictedPoints Y) ?_ ((Subcomplex.lift_ι_assoc _ _ _).trans (lift_snd _ _))
  rw [← Category.assoc, toRestricted_point, Category.assoc]
  exact toDgPoints_classical η

/-- The classical points are, up to equivalence, the points of the de Rham prestack over the
algebras of finite type. -/
theorem exists_equivalence_restrictedPoints
    (hη : InfinityCat.IsEquivalence (schemeOnClassicalPoints η)) :
    ∃ θ : nerve (ReductionPoint X) ⟶
        (Prestack.restrictedPoints (Prestack.deRham Y) (finiteTypeEmbedding k) : SSet.{u + 1}),
      InfinityCat.IsEquivalence θ ∧
        AreNaturallyEquivalent (θ ≫ Prestack.restrictedPoints.point _ _)
          (toDgPoints η ≫ (Prestack.dgPoints (Prestack.deRham Y)).ι ≫ fst _ _) := by
  have := animatedAlgebras.quasicategory k
  have hi : AreNaturallyEquivalent (resolvedEmbedding k) (finiteTypeEmbedding k) :=
    (areNaturallyEquivalent_resolvedPoints_toAnimated k).comp_left
      (nerveMap (finiteTypeAlgebras k).ι)
  obtain ⟨G, h₀, h₁, hG⟩ := hi
  have hl : ∀ i : (nerve (finiteTypeAlgebras k).FullSubcategory : SSet.{u + 1}) ⟶
      animatedAlgebras k, leftFibrations (Prestack.restrictedPoints.base (Prestack.deRham Y) i) :=
    fun i => MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
      (isPullback_fibreProduct (Prestack.deRham Y).proj i) (Prestack.deRham Y).property
  obtain ⟨e, he, hea⟩ := leftFibrations.exists_isEquivalenceOver_of_invertibleTransformation
    (Prestack.deRham Y).property G h₀ h₁ hG
    (show IsPullback (Prestack.restrictedPoints.point (Prestack.deRham Y) (resolvedEmbedding k))
        (Prestack.restrictedPoints.base _ _) (Prestack.deRham Y).proj (resolvedEmbedding k) from
      isPullback_fibreProduct _ _)
    (show IsPullback (Prestack.restrictedPoints.point (Prestack.deRham Y) (finiteTypeEmbedding k))
        (Prestack.restrictedPoints.base _ _) (Prestack.deRham Y).proj (finiteTypeEmbedding k) from
      isPullback_fibreProduct _ _)
  have := (hl (resolvedEmbedding k)).innerFibration
  have := (hl (finiteTypeEmbedding k)).innerFibration
  have := quasicategory_of_innerFibration
    (Prestack.restrictedPoints.base (Prestack.deRham Y) (resolvedEmbedding k))
  have := quasicategory_of_innerFibration
    (Prestack.restrictedPoints.base (Prestack.deRham Y) (finiteTypeEmbedding k))
  have : InnerFibration (Prestack.deRham Y).proj := (Prestack.deRham Y).property.innerFibration
  have : Quasicategory (Prestack.deRham Y).points :=
    quasicategory_of_innerFibration (Prestack.deRham Y).proj
  refine ⟨toRestricted η ≫ e, (isEquivalence_toRestricted η hη).comp he.isEquivalence, ?_⟩
  rw [← toRestricted_point, Category.assoc]
  exact (hea.comp_left (toRestricted η)).symm

/-- **D-modules are the sections over the classical points.** -/
theorem isEquivalence_restrict (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hU : IsUniversalMapTo (B := animatedAlgebras k) ⊤
      (Over.homMk (Prestack.restrictedPoints.point (Prestack.deRham Y) (finiteTypeEmbedding k))
          (Prestack.restrictedPoints.point_proj _ _) :
        Over.mk (Prestack.restrictedPoints.base (Prestack.deRham Y) (finiteTypeEmbedding k) ≫
            finiteTypeEmbedding k) ⟶ Over.mk (Prestack.deRham Y).proj))
    (hη : InfinityCat.IsEquivalence (schemeOnClassicalPoints η)) :
    InfinityCat.IsEquivalence (coCartesianSectionsRestrict (moduleFamilyProj k)
      (Prestack.dgPoints.algebra (Prestack.deRham Y) ▷ NFin.{u + 1}) (toDgPoints η)) := by
  obtain ⟨θ, hθ, h⟩ := exists_equivalence_restrictedPoints η hη
  exact DeRhamLine.isEquivalence_restrict_of_model hT hU hθ h

end SatakeTheory.RankOne.DerivedGeometry.ReductionPoint

end
