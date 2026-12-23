import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals.CrystalFamily.PointLifts
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals.Descent.PointsInOpen
import Canon.Lemmas.SatakeTheory.RankOne.SmoothCrystalsLight.AffinePoints

/-!
# Tuples of complexes at the lifts of classical points

A classical point of a smooth separated scheme lifts to the spectrum of its algebra, and lifts
along maps of points are infinitesimally close.  With a K-flat complex of D-modules it is an
affine point of tuples, functorially by the cheap functor to such points.

## Main definitions and results

* `SatakeTheory.SmoothCrystalsLight.ReductionPoint.affineCrystalPoint`, `crystalPoint`;
* `SatakeTheory.SmoothCrystalsLight.ReductionPoint.crystalTuple`, with `crystalTuple_proj`;
* `SatakeTheory.SmoothCrystalsLight.ReductionPoint.crystalFamily`: the family of modules.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite InfinityCat SSet
open SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals (CrystalPoint)

namespace SatakeTheory.RankOne.SmoothCrystalsLight.ReductionPoint

open _root_.DerivedGeometry SatakeTheory.RankOne.DerivedGeometry
  SatakeTheory.RankOne.DerivedGeometry.ReductionPoint

variable {k : Type u} [Field k]

section Lift

variable {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom] [IsSeparated X.hom]

/-- The chosen lift of a classical point to a map from the spectrum of its algebra. -/
def lift (z : ReductionPoint X) : (algSpec (CommRingCat.of k)).obj (op z.1.obj) ⟶ X :=
  pointLift z.1 z.2

/-- A lift restricts to the point. -/
theorem reductionInclusion_lift (z : ReductionPoint X) :
    reductionInclusion z.1.obj ≫ lift z = z.2 :=
  reduction_pointLift z.1 z.2

omit [Smooth X.hom] [IsSeparated X.hom] in
/-- Maps from a spectrum with the same restriction to the reduction are infinitesimally close. -/
theorem infinitesimallyClose_of_reductionInclusion {A : CommAlgCat.{u} k}
    {g h : (algSpec (CommRingCat.of k)).obj (op A) ⟶ X}
    (e : reductionInclusion A ≫ g = reductionInclusion A ≫ h) :
    InfinitesimallyClose g.left h.left :=
  infinitesimallyClose_of_reductionSpec e

/-- The lift of the source of a map of points, restricted, is close to the lift of the target. -/
theorem infinitesimallyClose_lift {z w : ReductionPoint X} (f : z ⟶ w) :
    InfinitesimallyClose ((algSpec (CommRingCat.of k)).map f.val.hom.op ≫ lift z).left
      (lift w).left := by
  refine infinitesimallyClose_of_reductionInclusion ?_
  rw [← Category.assoc, ← reductionInclusion_naturality, Category.assoc,
    reductionInclusion_lift, reductionInclusion_lift]
  exact f.property

end Lift

variable {P : ObjectProperty (Over (Spec (CommRingCat.of k)))}

/-- A map of single complexes keeps the scheme. -/
theorem base_single_map (X : P.FullSubcategory)
    {K L : (isKFlatDModuleComplex X.obj).FullSubcategory} (φ : K ⟶ L) :
    ((DModuleTuple.single X).map φ).1.base = 𝟙 X.obj :=
  rfl

variable [∀ X : P.FullSubcategory, Smooth X.obj.hom]
  [∀ X : P.FullSubcategory, IsSeparated X.obj.hom] (X : P.FullSubcategory)

set_option backward.isDefEq.respectTransparency false in
/-- The lifts at maps of points and complexes are infinitesimally close. -/
theorem crystalPoint_close
    {x y : ReductionPoint X.obj × (isKFlatDModuleComplex X.obj).FullSubcategory}
    (f : x ⟶ y) :
    InfinitesimallyClose (((affineSchemes k).map
        ((CategoryTheory.Prod.fst _ _ ⋙ ReductionPoint.forget X.obj).map f)).unop.hom ≫
        lift x.1).left
      (lift y.1 ≫ ((CategoryTheory.Prod.snd (ReductionPoint X.obj) _ ⋙
        DModuleTuple.single X).map f).1.base).left := by
  have e : ((CategoryTheory.Prod.snd (ReductionPoint X.obj) _ ⋙ DModuleTuple.single X).map f).1.base
      = 𝟙 X.obj := base_single_map X f.2
  rw [e]
  erw [Category.comp_id]
  exact infinitesimallyClose_lift f.1

set_option backward.isDefEq.respectTransparency false in
/-- A classical point and a K-flat complex of D-modules, as an affine point of tuples at the
lift. -/
def affineCrystalPoint : ReductionPoint X.obj × (isKFlatDModuleComplex X.obj).FullSubcategory ⥤
    AffineCrystalPoint P :=
  IndexedCrystalPoint.functorMk (CategoryTheory.Prod.snd _ _ ⋙ DModuleTuple.single X)
    (CategoryTheory.Prod.fst _ _ ⋙ ReductionPoint.forget X.obj) (fun x => lift x.1)
    (crystalPoint_close X)

/-- A classical point and a K-flat complex, as a point of tuples at the lift. -/
abbrev crystalPoint : ReductionPoint X.obj × (isKFlatDModuleComplex X.obj).FullSubcategory ⥤
    CrystalPoint P (qcsSchemes k) :=
  affineCrystalPoint X ⋙ IndexedCrystalPoint.toCrystalPoint P (affineSchemes k)

/-- The algebra and the one position of a point with a complex. -/
abbrev crystalBase : ReductionPoint X.obj × (isKFlatDModuleComplex X.obj).FullSubcategory ⥤
    CommAlgCat.{u} k × FinPtd.{u + 1} :=
  affineCrystalPoint X ⋙ IndexedCrystalPoint.base P (affineSchemes k)

variable [Algebra ℚ k]

/-- The inverse images of complexes at classical points, glued by transport. -/
abbrev crystalTuple : ReductionPoint X.obj × (isKFlatDModuleComplex X.obj).FullSubcategory ⥤
    Scheme.KFlatTuple (qcsSchemes k) :=
  crystalPoint X ⋙ CrystalPoint.crystalTuples P (qcsSchemes k)

/-- They lie over the spectra of the algebras and one position. -/
theorem crystalTuple_proj : crystalTuple X ⋙ Scheme.KFlatTuple.proj =
    crystalBase X ⋙ (affineSchemes k).prod (𝟭 FinPtd.{u + 1}) :=
  (Functor.assoc (crystalPoint X) (CrystalPoint.crystalTuples P (qcsSchemes k))
    Scheme.KFlatTuple.proj).trans <| by
  rw [Functor.assoc (affineCrystalPoint X), Functor.assoc (affineCrystalPoint X),
    ← Functor.assoc (IndexedCrystalPoint.toCrystalPoint P (affineSchemes k))]
  exact congrArg (fun G => affineCrystalPoint X ⋙ G)
    (IndexedCrystalPoint.crystal_proj P (affineSchemes k))

/-- The family of modules of complexes at classical points. -/
def crystalFamily [CharZero k] :
    nerve (ReductionPoint X.obj × (isKFlatDModuleComplex X.obj).FullSubcategory) ⟶
      moduleFamily k :=
  affineFamily (crystalTuple X) (crystalBase X) (crystalTuple_proj X)

end SatakeTheory.RankOne.SmoothCrystalsLight.ReductionPoint
