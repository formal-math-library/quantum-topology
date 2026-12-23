import Canon.Lemmas.LanglandsTheory.Hecke.CrossRoots.Fibrations
import Canon.Lemmas.SatakeTheory.Tori.Scalars.Automorphic.Proofs.TwistColimits

/-!
# Colimits in the fibres of the automorphic family

The fibres of the automorphic family of a reductive group have small colimits.  The inclusion into
all sheaves on the automorphic spaces and the restrictions to colours and to scalars preserve them.

## Main results

* `SatakeTheory.isCocomplete_fibre_globalAutomorphicFamily`
* `SatakeTheory.preservesSmallColimits_globalAutomorphicFamily_ι`
* `SatakeTheory.preservesSmallColimits_keepColours`, `SatakeTheory.preservesSmallColimits_keepScalars`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement SSet
  LanglandsSpectral LanglandsTheory

noncomputable section

namespace SatakeTheory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (hH : HopfAlgebra.IsReductive k H)

include hH

section Local

/-- All sheaves on the local Hecke spaces form an inner fibration. -/
theorem innerFibration_localProjection : InnerFibration (localProjection k H X) :=
  have := quasicategory_dgAlgebra k
  have := quasicategory_moduleBase k
  innerFibration_proj_of_leftFibration _ _
    (leftFibrations_localOperations (leftFibrations_chains hH).1)
    (isCoCartesianFibration_moduleFamilyProj k) (hasPartitionExtensions_moduleFamilyProj k)

variable (s : (nerve FactorisationOperad.{u + 1}) _⦋0⦌)

/-- **Half-twisted sheaves on the local Hecke spaces have the colimits of all sheaves** over every
tuple. -/
theorem preservesSmallColimits_automorphicFamily_ι :
    SSet.PreservesSmallColimits.{u} (fibreMap (p := automorphicFamily.proj k H X)
      (q := localProjection k H X) (automorphicFamily k H X).ι rfl s) := by
  have := innerFibration_localProjection (X := X) hH
  exact preservesSmallColimits_fibreMap_fullSubfamily (isCocomplete_tupleFibre _ _ s)
    (isClosedUnderSmallColimits_isHalfTwisted (leftFibrations_chains hH).1 s)

end Local

section Global

variable {L : StackLine (bunStack X (hopfGroup k H))} (χ : RatioFamily.{u, u + 1} L)
  (hχ : IsDetRatio χ)

/-- All sheaves on the automorphic spaces form an inner fibration. -/
theorem innerFibration_globalProjection : InnerFibration (globalProjection χ hχ) :=
  have := quasicategory_dgAlgebra k
  have := quasicategory_moduleBase k
  innerFibration_proj_of_leftFibration _ _
    (leftFibrations_globalOperations χ hχ ((leftFibrations_chains hH).2 L χ hχ))
    (isCoCartesianFibration_moduleFamilyProj k) (hasPartitionExtensions_moduleFamilyProj k)

variable (s : (nerve HeckeActionOperad.{u + 1}) _⦋0⦌)

/-- **The automorphic family has small colimits** over every operator. -/
theorem isCocomplete_fibre_globalAutomorphicFamily :
    SSet.IsCocomplete.{u} (fibre (globalAutomorphicFamily.proj χ hχ) s : SSet.{u + 1}) := by
  have := innerFibration_globalProjection hH χ hχ
  exact isCocomplete_fibre_fullSubfamily (q := globalProjection χ hχ)
    (isCocomplete_tupleFibre _ _ s)
    (isClosedUnderSmallColimits_automorphicObjects ((leftFibrations_chains hH).2 L χ hχ)
      (leftFibrations_chains hH).1 s)

/-- **It has the colimits of all sheaves.** -/
theorem preservesSmallColimits_globalAutomorphicFamily_ι :
    SSet.PreservesSmallColimits.{u} (fibreMap (p := globalAutomorphicFamily.proj χ hχ)
      (q := globalProjection χ hχ) (globalAutomorphicFamily χ hχ).ι rfl s) := by
  have := innerFibration_globalProjection hH χ hχ
  exact preservesSmallColimits_fibreMap_fullSubfamily (isCocomplete_tupleFibre _ _ s)
    (isClosedUnderSmallColimits_automorphicObjects ((leftFibrations_chains hH).2 L χ hχ)
      (leftFibrations_chains hH).1 s)

/-- A restriction of all sheaves to some colours preserves small colimits of those of the
automorphic family. -/
theorem preservesSmallColimits_of_keep {O : Type (u + 1)} [Category.{0} O]
    {Φ : HeckeActionOperad.{u + 1} ⥤ O} {B : SSet.{u + 1}} {q : B ⟶ nerve O} [InnerFibration q]
    {F : globalHeckeSheaves χ hχ ⟶ B} {h : F ≫ q = globalProjection χ hχ ≫ nerveMap Φ}
    (hF : SSet.PreservesSmallColimits.{u} (fibreMapOver (nerveMap Φ) F h s)) :
    SSet.PreservesSmallColimits.{u} (fibreMapOver (π := globalAutomorphicFamily.proj χ hχ)
      (nerveMap Φ) ((globalAutomorphicFamily χ hχ).ι ≫ F)
        ((Category.assoc _ _ _).trans ((_ ≫= h).trans (Category.assoc _ _ _).symm)) s) := by
  have := innerFibration_globalProjection hH χ hχ
  have := quasicategory_fibre (globalProjection χ hχ) s
  have : Quasicategory (fibre (globalAutomorphicFamily.proj χ hχ) s : SSet.{u + 1}) :=
    quasicategory_fibre_fullSubfamily (q := globalProjection χ hχ)
  have := quasicategory_fibre q ((nerveMap Φ).app _ s)
  have e : fibreMap (p := globalAutomorphicFamily.proj χ hχ) (q := globalProjection χ hχ)
      (globalAutomorphicFamily χ hχ).ι rfl s ≫ fibreMapOver (nerveMap Φ) F h s =
      fibreMapOver (π := globalAutomorphicFamily.proj χ hχ) (nerveMap Φ)
        ((globalAutomorphicFamily χ hχ).ι ≫ F)
          ((Category.assoc _ _ _).trans ((_ ≫= h).trans (Category.assoc _ _ _).symm)) s := by
    refine (cancel_mono (fibre q _).ι).1 ?_
    rw [Category.assoc, fibreMapOver, fibreMapOver, InfinityCat.fibreMap, Subcomplex.lift_ι,
      Subcomplex.lift_ι_assoc, Subcomplex.lift_ι, Category.assoc]
  rw [← e]
  exact PresentableObj.preservesSmallColimits_comp
    (preservesSmallColimits_globalAutomorphicFamily_ι hH χ hχ s) hF

/-- **Restriction to the scalars preserves small colimits** over every operator. -/
theorem preservesSmallColimits_keepScalars :
    SSet.PreservesSmallColimits.{u} (fibreMapOver (nerveMap HeckeActionOperad.scalarPart)
      (globalAutomorphicFamily.keepScalars χ hχ) (show _ ≫ scalarFamily.proj k =
        globalAutomorphicFamily.proj χ hχ ≫ nerveMap HeckeActionOperad.scalarPart from rfl) s) := by
  have := innerFibration_globalProjection hH χ hχ
  have := innerFibration_scalarFamily_proj k
  exact preservesSmallColimits_of_keep hH χ hχ s
    (preservesSmallColimits_fibreMapOver_keep HeckeActionOperad.scalarEmbedding
      (keptScalarDgPoints χ hχ) (keptScalarDgPoints_operations χ hχ) (pullback.lift_snd _ _ _) s)

/-- **Restriction to the colours preserves small colimits** over every operator. -/
theorem preservesSmallColimits_keepColours :
    SSet.PreservesSmallColimits.{u} (fibreMapOver (nerveMap HeckeActionOperad.algebraPart)
      (globalAutomorphicFamily.keepColours χ hχ)
      (globalAutomorphicFamily.keepColours_proj χ hχ) s) := by
  have := innerFibration_globalProjection hH χ hχ
  have := innerFibration_localProjection (X := X) hH
  have := quasicategory_fibre (globalProjection χ hχ) s
  have : Quasicategory (fibre (globalAutomorphicFamily.proj χ hχ) s : SSet.{u + 1}) :=
    quasicategory_fibre_fullSubfamily (q := globalProjection χ hχ)
  have h := preservesSmallColimits_of_keep hH χ hχ s
    (preservesSmallColimits_fibreMapOver_keep HeckeActionOperad.algebraEmbedding
      (keptColourDgPoints χ hχ) (keptColourDgPoints_operations χ hχ) (pullback.lift_snd _ _ _) s)
  refine preservesSmallColimits_of_comp_fullSubfamily (q := localProjection k H X)
    (Eq.mpr (congrArg _ ((cancel_mono (fibre (localProjection k H X) _).ι).1
      ((Category.assoc _ _ _).trans ((_ ≫= Subcomplex.lift_ι _ _).trans ?_)))) h)
  exact (Category.assoc _ _ _).symm.trans ((Subcomplex.lift_ι _ _ =≫ _).trans
    ((Category.assoc _ _ _).trans (Subcomplex.lift_ι _ _).symm))

end Global

end SatakeTheory
