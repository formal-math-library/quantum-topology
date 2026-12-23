import Canon.Bridge.Proofs.DerivedGeometry.IndProper.PullbackUniversal
import Canon.Lemmas.LanglandsSpectral.HK.Proofs.HeckeTwistRestricts
import Canon.Lemmas.LanglandsStatement.Proofs.TuplesAdjointable
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Exterior.Proofs.StableProduct
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.RestrictedAdjoint
import Canon.Lemmas.SatakeTheory.LocalHecke.Proofs.NegatedColimits
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.BundleObjects
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.TupleParts

/-!
# Integrals of half-twisted crystals over powers of a curve

Pullback of half-twisted crystals to the product with a power of a proper curve has a left adjoint,
the integral along the power of the curve.

See more: Gaitsgory and Rozenblyum, *A study in derived algebraic geometry* II, Chapter 4.

## Main results

* `SatakeTheory.CoarseFunctor.isUniversallyLeftAdjointable_bundlePart`: integrals of crystals.
* `SatakeTheory.CoarseFunctor.exists_halfTwistedIntegral`: integrals of half-twisted crystals.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits Simplicial Opposite SSet InfinityCat DerivedGeometry
  DerivedGeometry.Prestack ClassicalLanglands LanglandsStatement LanglandsTheory
  LanglandsSpectral SatakeTheory.Tori SatakeTheory.ModuleFibre

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) [IsProper X.hom]
  (ι : Type u) [Finite ι]

/-- Pullback of crystals to the product with a power of a proper curve has a left adjoint, which
base change keeps. -/
theorem isUniversallyLeftAdjointable_bundlePart (B : ClassicalPrestack k) :
    IsUniversallyLeftAdjointable (bundlePart X B ι) := by
  have := quasicategory_dgAlgebra k
  have : InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  have := isIso_lift_bundlePart X B ι
  let l := prod.lift (bundlePart X B ι) (Tori.tuplePart (X := X) B ι)
  have hl : IsIso (Hom.points l) :=
    inferInstanceAs (IsIso ((ObjectProperty.ι _ ⋙ Over.forget _).map l))
  have h₁ : Hom.points l ≫ pullback.fst B.deRham.proj (tuplesDeRham X ι).proj =
    Hom.points (bundlePart X B ι) := congrArg Hom.points (Prestack.prod.lift_fst _ _)
  have h₂ : Hom.points l ≫ pullback.snd B.deRham.proj (tuplesDeRham X ι).proj =
    Hom.points (Tori.tuplePart (X := X) B ι) := congrArg Hom.points (Prestack.prod.lift_snd _ _)
  exact (isUniversallyLeftAdjointable_toPoint_tuplesDeRham X
    isUniversallyLeftAdjointable_projectiveLine ι).of_isPullback (a := Tori.tuplePart B ι)
      (g := toPoint B.deRham) (tuplesDeRham X ι).property
      (IsPullback.of_iso_pullback ⟨(Hom.points_proj _).trans (Hom.points_proj _).symm⟩
        (@asIso _ _ _ _ (Hom.points l) hl) h₁ h₂).flip

variable {W : ClassicalPrestack k} (L : StackLine W)

/-- The triangulated category of half-twisted crystals. -/
abbrev HoHalfTwisted : Type (u + 1) :=
  StableHomotopy (isStableCategory_halfTwisted L)

/-- The triangulated category of half-twisted crystals with a parameter. -/
abbrev HoHalfTwistedProd (T : ClassicalPrestack k) : Type (u + 1) :=
  StableHomotopy (isStableCategory_halfTwistedProd L T)

/-- Pullback of half-twisted crystals to a product. -/
abbrev hoHalfTwistedFst (T : ClassicalPrestack k) : HoHalfTwisted L ⥤ HoHalfTwistedProd L T :=
  StableHomotopy.map _ _ (halfTwistedFst L T)

/-- Integrals of half-twisted crystals, among all crystals, are half-twisted. -/
theorem leftAdjointRestricts_bundlePart : LeftAdjointRestricts
    (underlyingPullback (bundlePart X (squareRootGerbe L) ι)) (halfTwistedProd L (pointsStack X ι))
      (halfTwisted L) :=
  leftAdjointRestricts_of_negated
    (F := ClassicalPrestack.fiberProductFst (squareRootGerbe L).toFinal (pointsStack X ι).toFinal)
    (prodNegCentre L (pointsStack X ι)) (gerbeCentre L)
    (prodNegCentre_mul_self L (pointsStack X ι)) (gerbeCentre_mul_self L) (fun _ => rfl)
    (isUniversallyLeftAdjointable_bundlePart X ι (squareRootGerbe L)) _ subset_rfl

/-- **Half-twisted crystals have integrals**: pullback to the product with a power of a proper curve
has a left adjoint that comes from a functor which preserves small colimits. -/
theorem exists_halfTwistedIntegral :
    ∃ P : (halfTwistedProd L (pointsStack X ι) : SSet.{u + 1}) ⟶ halfTwisted L,
      SSet.PreservesSmallColimits.{u} P ∧
        Nonempty (StableHomotopy.map (isStableCategory_halfTwistedProd L _)
          (isStableCategory_halfTwisted L) P ⊣ hoHalfTwistedFst L (pointsStack X ι)) :=
  exists_restrictedLeftAdjoint (leftAdjointRestricts_bundlePart X ι L) (Subcomplex.lift_ι _ _)
    (preservesSmallColimits_negatedSheaves_ι (prodNegCentre (k := .of k) L (pointsStack X ι))
      (prodNegCentre_mul_self L (pointsStack X ι))) _ _

end SatakeTheory.CoarseFunctor

end
