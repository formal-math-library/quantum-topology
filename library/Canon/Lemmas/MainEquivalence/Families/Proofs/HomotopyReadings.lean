import Canon.Lemmas.MainEquivalence.Families.ImagedReading
import Canon.Lemmas.MainEquivalence.Families.Proofs.ActedReadings

/-!
# Readings of homotopy categories at objects with their images

A family that maps to the sections on correspondences has readings at the objects over one operation
with their images.  On homotopy categories they are functors, which commute with maps of operations
on the nose.

## Main definitions and results

* `SatakeTheory.MainEquivalence.homotopyReading`: the functor of readings.
* `SatakeTheory.MainEquivalence.moveBase_homotopyReading`: it is natural in the operation.
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat DerivedGeometry LanglandsSpectral LanglandsTheory.Sections SatakeTheory.CoarseFunctor
open CategoryTheory.Functor (BaseChange)
open InfinityCat.SegalFibration (mapHo)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [CommRing k] {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}}
  {C Q : Type (u + 1)} [Category.{u} C] [Category.{u} Q]
  {p : C ⥤ Operation π × CommAlgCat.{u} k} {q : Q ⥤ Operation π × CommAlgCat.{u} k}
  {W : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)} {a : W ⟶ animatedAlgebras k} {c : W ⟶ nerve C}
  (hc : IsPullback c (lift ω a)
    (lift (smallNerveMap (p ⋙ CategoryTheory.Prod.fst _ _))
      (nerveMap (p ⋙ CategoryTheory.Prod.snd _ _)))
    (nerve (Operation π) ◁ animatedAlgebras.reducedPiZero k))
  {hlift : ∀ (a : Q) {d : Operation π × CommAlgCat.{u} k} (f : q.obj a ⟶ d),
    ∃ (b : Q) (φ : a ⟶ b), q.IsHomLift f φ}
  {hfac : ∀ {a b c : Q} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g}
  {F : Q ⥤ C} (hF : F ⋙ p = q) {A : SSet.{u + 1}} {α : A ⟶ nerve O} (hα : IsCoCartesianFibration α)
  (m : A ⟶ correspondenceFamily (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd _ _)
    (moduleFamilyProj k)) (hm : m ≫ correspondenceFamily.proj _ _ _ = α) {ρ σ : Operation π}

include hm in
theorem familyMap_condition {D : Type (u + 1)} [Category.{0} D] (κ : D ⥤ O) :
    pullback.fst (nerveMap κ) α ≫ nerveMap κ =
      (pullback.snd (nerveMap κ) α ≫ m) ≫ correspondenceFamily.proj _ _ _ := by
  rw [Category.assoc, hm, pullback.condition]

variable (ρ) in
/-- **The readings of a family** at the objects over one operation with their images. -/
def homotopyReading : BaseChange (RootTuple.operator ρ) (indexFunctor α) ⥤
    ((truncation 2).obj (constantFamily (Prestack.dgPoints.algebra
      (imagedPrestack q hlift hfac ρ).deRham) (moduleFamilyProj k))).HomotopyCategory :=
  baseChangeHo _ hα ⋙ mapHo (pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ m)
    (familyMap_condition m hm _) ≫ imagedReading hc hF ρ)

/-- **Readings are natural** in the operation. -/
theorem moveBase_homotopyReading (u : ρ ⟶ σ) :
    moveBase (indexFunctor α) (RootTuple.along u) rfl ⋙
        homotopyReading (hlift := hlift) (hfac := hfac) hc hF hα m hm ρ =
      homotopyReading (hlift := hlift) (hfac := hfac) hc hF hα m hm σ ⋙
        mapHo (constantFamily.pullback _ _
          (Prestack.dgPointsMap (ClassicalPrestack.deRhamMap (imagedAlong u)))
            (Prestack.dgPointsMap_algebra _)) := by
  refine moveBase_reading hα rfl ((Category.assoc _ _ _).symm.trans (((congrArg (· ≫ _) ?_).trans
    (Category.assoc _ _ _)).trans ((congrArg (_ ≫ ·) (imagedReading_along (hlift := hlift)
      (hfac := hfac) hc hF u)).trans (Category.assoc _ _ _).symm)))
  refine pullback.hom_ext ?_ ?_
  · exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
      (pullback.lift_fst _ _ _))).trans ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans (pullback.lift_fst_assoc _ _ _ _))).symm
  · exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
      (pullback.lift_snd_assoc _ _ _ _))).trans ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans (pullback.lift_snd _ _ _))).symm

end SatakeTheory.MainEquivalence

end
