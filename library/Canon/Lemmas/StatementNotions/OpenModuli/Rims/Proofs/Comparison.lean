/-
Unions of surfaces with rims and of filling systems of them.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.ModuliChains.Comparison
import Canon.Lemmas.StatementNotions.OpenModuli.Rims.Zigzag
import Canon.Lemmas.StatementNotions.OpenModuli.Thick.Proofs.Flags

/-!
# Surfaces with rims and their filling systems

The union of chains on surfaces with rims is h-split exactly when the union of chains of filling
systems of such surfaces is.

## Main results

* `StatementNotions.OpenModuli.isHSplit_surfaceRims_iff`
-/

open CategoryTheory ChainFactorization ChainFactorization.DerivedExtension

universe u

namespace StatementNotions.OpenModuli

open OrientedCategory
open SurfaceFamily (detOrientationTheory orientationTheory isSmooth_orientationTheory)

variable {L : Type u} {β β' : OpenBoundary L} (K : Type u) [Field K] [CharZero K] (d : ℤ)

/-- The orientations in terms of bases of cohomology and those of complexes of functions on points
and paths belong to the same surfaces. -/
theorem ModuliPart.orientedFamilyMap_mem_iff {α β : OpenBoundary L} (P : ModuliPart α.1 β.1) {n : ℕ}
    (σ : ((orientedSystem (orientationTheory L)).category.hom α β).simplices.obj (.op (.mk n))) :
    (P.surfaceClasses (detOrientationTheory L)).mem
        (((orientedFamilyMap L).functor.map α β).toFun n σ) ↔
      (P.surfaceClasses (orientationTheory L)).mem σ :=
  GluingSystem.Part.mem_classes_map_iff _ _ _ (fun _ => .rfl) σ

/-- The orientations in terms of bases of cohomology and those of complexes of functions on points
and paths have the same rims. -/
theorem orientedFamilyMap_mem_iff (J : Set (Fin β.1.numOpen)) {α : OpenBoundary L} {n : ℕ}
    (σ : ((orientedSystem (orientationTheory L)).category.hom α β).simplices.obj (.op (.mk n))) :
    ((surfaceRims (detOrientationTheory L) J).classes.part α).mem
        (((orientedFamilyMap L).functor.map α β).toFun n σ) ↔
      ((surfaceRims (orientationTheory L) J).classes.part α).mem σ :=
  (rimsPart α.1 J).orientedFamilyMap_mem_iff σ

/-- The union of chains on surfaces with rims is h-split exactly when the union of chains of filling
systems of such surfaces is. -/
theorem isHSplit_surfaceRims_iff (J : Set (Fin β.1.numOpen)) (J' : Set (Fin β'.1.numOpen))
    (k k' : ℤ) :
    ((Sieve.pairing (K := K) (d := d)
      (hasUnions_surfaceRims (detOrientationTheory L) J J')).shift k k').IsHSplit ↔
    ((Sieve.pairing (K := K) (d := d)
      (hasUnions_fillingRims (orientationTheory L) J J')).shift k k').IsHSplit := by
  refine Iff.trans (Sieve.isHSplit_pairing_iff (orientedFamilyMap L).functor
    ((orientedFamilyMap L).functor.isQuasiFullyFaithful_of_bijective
      bijective_classMap_orientedFamilyMap) (hasUnions_surfaceRims (orientationTheory L) J J')
    (hasUnions_surfaceRims (detOrientationTheory L) J J') (orientedFamilyMap_mem_iff J)
    (orientedFamilyMap_mem_iff J') (orientedFamilyMap_mem_iff (unionRims J J')) k k').symm ?_
  refine Iff.trans (Sieve.isHSplit_pairing_iff (flaggedSurfacesToSurfaces (orientationTheory L))
    (isQuasiFullyFaithful_flaggedSurfacesToSurfaces (isSmooth_orientationTheory L) d)
    (hasUnions_flaggedRims (orientationTheory L) J J')
    (hasUnions_surfaceRims (orientationTheory L) J J')
    (flaggedSurfacesToSurfaces_mem_iff _ J) (flaggedSurfacesToSurfaces_mem_iff _ J')
    (flaggedSurfacesToSurfaces_mem_iff _ (unionRims J J')) k k').symm ?_
  exact Sieve.isHSplit_pairing_iff (flaggedSurfacesToFlags (orientationTheory L))
    (isQuasiFullyFaithful_flaggedSurfacesToFlags d)
    (hasUnions_flaggedRims (orientationTheory L) J J')
    (hasUnions_fillingRims (orientationTheory L) J J')
    (flaggedSurfacesToFlags_mem_iff _ J) (flaggedSurfacesToFlags_mem_iff _ J')
    (flaggedSurfacesToFlags_mem_iff _ (unionRims J J')) k k'

end StatementNotions.OpenModuli
