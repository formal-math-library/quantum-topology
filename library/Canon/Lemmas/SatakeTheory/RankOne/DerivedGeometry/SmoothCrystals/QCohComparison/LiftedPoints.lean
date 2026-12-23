import Canon.Lemmas.InfinityCat.PointwiseLifts
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals.QCohComparison.ClassicalFamily

/-!
# Points of schemes as dg points of their stacks, naturally

The resolved algebra of an algebra is discrete, naturally up to a homotopy of animated algebras.
An affine point of a scheme with a lift of that homotopy to the stack gives a dg point of the stack
over the resolved algebra; these lifted points are natural in the scheme and project to the affine
points by trivial fibrations.

## Main definitions and results

* `DerivedGeometry.DiscreteHomotopy k`, with `nonempty`: the homotopy;
* `DerivedGeometry.liftedPoints`, with `source`, `toDgPoints` and `trivialFibrations_source`.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  InfinityCat SSet

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry

variable (k : Type u) [CommRing k] [Algebra ℚ k]

/-- An invertible homotopy from the discrete algebras to the animated algebras of the
resolutions. -/
structure DiscreteHomotopy where
  /-- The homotopy. -/
  hom : nerve (CommAlgCat.{u} k) ⊗ Δ[1] ⟶ animatedAlgebras k
  ι₀_hom : ι₀ ≫ hom = animatedAlgebras.ofAlgebraFunctor k
  ι₁_hom : ι₁ ≫ hom = resolvedPoints k ≫ toAnimated k
  invertible : IsInvertibleTransformation hom

/-- There is such a homotopy. -/
theorem DiscreteHomotopy.nonempty : Nonempty (DiscreteHomotopy k) := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨G, h₀, h₁, hG⟩ := (areNaturallyEquivalent_resolvedPoints_toAnimated k).symm
  exact ⟨⟨G, h₀, h₁, hG⟩⟩

variable {k} {P : ObjectProperty (Over (Spec (CommRingCat.of k)))}
  (D : DiscreteHomotopy k) (F : P.FullSubcategory ⥤ Prestack k)
  (η : P.ι ⋙ schemeOrdinaryPoints k ⟶ F ⋙ ObjectProperty.ι _)

/-- The algebras of the affine points of a scheme. -/
abbrev affinePointAlgebras (X : P.FullSubcategory) :
    (affinePointsDiagram P).obj X ⟶ nerve (CommAlgCat.{u} k) :=
  nerveMap (CategoryOfElements.π ((Scheme.schemePoints (CommRingCat.of k)).obj X.obj))

/-- The affine points with a lift of the homotopy to the stack. -/
abbrev liftsAt (X : P.FullSubcategory) :=
  pointwiseLifts (F.obj X).proj D.hom (affinePointAlgebras X) (η.app X).left

/-- The maps of lifts along maps of schemes. -/
def liftsMap {X Y : P.FullSubcategory} (f : X ⟶ Y) :
    (liftsAt D F η X : SSet.{u + 1}) ⟶ (liftsAt D F η Y : SSet.{u + 1}) :=
  pointwiseLifts.map ((affinePointsDiagram P).map f) (Prestack.Hom.points (F.map f))
    (Prestack.Hom.points_proj _) rfl (congrArg CommaMorphism.left (η.naturality f).symm)

theorem liftsMap_source {X Y : P.FullSubcategory} (f : X ⟶ Y) :
    liftsMap D F η f ≫ pointwiseLifts.source =
      pointwiseLifts.source ≫ (affinePointsDiagram P).map f :=
  pointwiseLifts.map_source _ _ _ _ _

theorem liftsMap_homotopy {X Y : P.FullSubcategory} (f : X ⟶ Y) :
    liftsMap D F η f ▷ Δ[1] ≫ pointwiseLifts.homotopy =
      pointwiseLifts.homotopy ≫ Prestack.Hom.points (F.map f) :=
  pointwiseLifts.map_homotopy _ _ _ _ _

theorem liftsMap_target {X Y : P.FullSubcategory} (f : X ⟶ Y) :
    liftsMap D F η f ≫ pointwiseLifts.target =
      pointwiseLifts.target ≫ Prestack.Hom.points (F.map f) :=
  pointwiseLifts.map_target _ _ _ _ _

/-- **The lifted points**, as a diagram. -/
def liftedPoints : P.FullSubcategory ⥤ SSet.{u + 1} where
  obj X := (liftsAt D F η X : SSet.{u + 1})
  map f := liftsMap D F η f
  map_id X := by
    refine pointwiseLifts.hom_ext ((liftsMap_source D F η _).trans ?_)
      ((liftsMap_homotopy D F η _).trans ?_)
    · exact ((congrArg (pointwiseLifts.source ≫ ·) ((affinePointsDiagram P).map_id X)).trans
        (Category.comp_id _)).trans (Category.id_comp _).symm
    · rw [F.map_id, id_whiskerRight]
      exact (Category.comp_id _).trans (Category.id_comp _).symm
  map_comp f g := by
    refine pointwiseLifts.hom_ext ((liftsMap_source D F η _).trans ?_)
      ((liftsMap_homotopy D F η _).trans ?_)
    · exact ((congrArg (pointwiseLifts.source ≫ ·) ((affinePointsDiagram P).map_comp f g)).trans
        (Category.assoc _ _ _).symm).trans (((congrArg (· ≫ (affinePointsDiagram P).map g)
          (liftsMap_source D F η f).symm).trans (Category.assoc _ _ _)).trans
        ((congrArg (liftsMap D F η f ≫ ·) (liftsMap_source D F η g).symm).trans
          (Category.assoc _ _ _).symm))
    · rw [comp_whiskerRight, Category.assoc, liftsMap_homotopy D F η g,
        reassoc_of% (liftsMap_homotopy D F η f), F.map_comp]
      rfl

namespace liftedPoints

/-- The affine point of a lifted point. -/
def source : liftedPoints D F η ⟶ affinePointsDiagram P where
  app _ := pointwiseLifts.source
  naturality _ _ f := liftsMap_source D F η f

/-- Lifted points project to affine points by trivial fibrations. -/
theorem trivialFibrations_source (X : P.FullSubcategory) :
    trivialFibrations ((source D F η).app X) := by
  refine pointwiseLifts.trivialFibrations_source (F.obj X).property ?_
  rw [D.ι₀_hom]
  exact Over.w (η.app X)

/-- The resolved algebra of a lifted point. -/
def algebra (X : P.FullSubcategory) : (liftsAt D F η X : SSet.{u + 1}) ⟶ DGAlgebra k :=
  pointwiseLifts.source ≫ affinePointAlgebras X ≫ resolvedPoints k

/-- A lifted point with its algebra. -/
def pair (X : P.FullSubcategory) :
    (liftsAt D F η X : SSet.{u + 1}) ⟶ (F.obj X).points ⊗ DGAlgebra k :=
  lift pointwiseLifts.target (algebra D F η X)

theorem pair_condition (X : P.FullSubcategory) :
    pair D F η X ≫ fst _ _ ≫ (F.obj X).proj = pair D F η X ≫ snd _ _ ≫ toAnimated k := by
  rw [pair, lift_fst_assoc, lift_snd_assoc]
  refine (pointwiseLifts.target_comp (p := (F.obj X).proj) (H := D.hom)).trans ?_
  rw [D.ι₁_hom, algebra]
  simp only [Category.assoc]

theorem range_le (X : P.FullSubcategory) :
    Subcomplex.range (pair D F η X) ≤ Prestack.dgPoints (F.obj X) := by
  rintro d _ ⟨x, rfl⟩
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (pair_condition D F η X) d) x
  rw [NatTrans.comp_app_apply, NatTrans.comp_app_apply (pair D F η X)] at h
  exact h

theorem liftsMap_pair {X Y : P.FullSubcategory} (f : X ⟶ Y) :
    liftsMap D F η f ≫ pair D F η Y =
      pair D F η X ≫ Prestack.Hom.points (F.map f) ▷ DGAlgebra k := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [pair, pair, Category.assoc, Category.assoc, lift_fst, whiskerRight_fst, lift_fst_assoc,
      liftsMap_target]
  · rw [pair, pair, Category.assoc, Category.assoc, lift_snd, whiskerRight_snd, lift_snd, algebra,
      algebra, reassoc_of% (liftsMap_source D F η f)]
    rfl

/-- A lifted point as a dg point of the stack. -/
def toDgPointsAt (X : P.FullSubcategory) :
    (liftsAt D F η X : SSet.{u + 1}) ⟶ (Prestack.dgPoints (F.obj X) : SSet.{u + 1}) :=
  Subcomplex.lift (pair D F η X) (range_le D F η X)

theorem toDgPointsAt_ι (X : P.FullSubcategory) :
    toDgPointsAt D F η X ≫ (Prestack.dgPoints (F.obj X)).ι = pair D F η X :=
  Subcomplex.lift_ι _ _

theorem liftsMap_toDgPointsAt {X Y : P.FullSubcategory} (f : X ⟶ Y) :
    liftsMap D F η f ≫ toDgPointsAt D F η Y =
      toDgPointsAt D F η X ≫ Prestack.dgPointsMap (F.map f) := by
  rw [← cancel_mono (Prestack.dgPoints (F.obj Y)).ι, Category.assoc, Category.assoc,
    toDgPointsAt_ι, Prestack.dgPointsMap, Subcomplex.lift_ι, reassoc_of% (toDgPointsAt_ι D F η X),
    liftsMap_pair]

/-- **Lifted points are dg points of the stacks.** -/
def toDgPoints : liftedPoints D F η ⟶ F ⋙ Prestack.dgPointsFunctor k where
  app X := toDgPointsAt D F η X
  naturality _ _ f := liftsMap_toDgPointsAt D F η f

/-- The dg points of lifted points have the resolved algebras. -/
theorem toDgPointsAt_algebra (X : P.FullSubcategory) :
    toDgPointsAt D F η X ≫ Prestack.dgPoints.algebra (F.obj X) = algebra D F η X := by
  rw [Prestack.dgPoints.algebra, reassoc_of% (toDgPointsAt_ι D F η X), pair, lift_snd]

end liftedPoints

end SatakeTheory.RankOne.DerivedGeometry

end
