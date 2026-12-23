/-
The homology of the spaces of surfaces with given rims and entries.
-/
import Canon.Lemmas.ChainFactorization.ClosedSector.ImageHomology
import Canon.Lemmas.FurtherNotions.CircleCap.Rims.Ends
import Canon.Lemmas.StatementNotions.OpenModuli.Rims.Proofs.CellCaps
import Canon.Lemmas.StatementNotions.OpenModuli.Rims.Proofs.Comparison
import Canon.Lemmas.StatementNotions.OpenModuli.Rims.Proofs.EntryCells

/-!
# The homology of surfaces with given rims and entries

The cellular chains of the surfaces with given rims and entries have the homology of the
corresponding union of components of the moduli space.

## Main results

* `StatementNotions.OpenModuli.hasHomology_ends_iff`
-/

open CategoryTheory Simplicial ChainFactorization ChainFactorization.ClosedSector

universe u

namespace StatementNotions.OpenModuli

open FurtherNotions.CircleCap (endsProjection isInvariant_hasEntries isInvariant_hasRims)
open SurfaceFamily (detOrientationTheory isSmooth_orientationTheory orientationTheory)

variable {K : Type u} [Field K] [CharZero K] {d : ℤ} {L : Type u} {α β : OpenBoundary L}
  {H : ℤ → ModuleCat.{u} K}

omit [CharZero K] in
/-- Functors that are quasi-isomorphisms and respect parts keep the homology of the parts. -/
theorem hasHomology_part_iff {S T : OrientedCategory L} {F : S.Hom T}
    (hF : IsQuasiFullyFaithful (F.chainFunctor K d)) {A : (S.hom α β).Part} {B : (T.hom α β).Part}
    (h : ∀ {n : ℕ} (σ : (S.hom α β).simplices _⦋n⦌), B.mem ((F.map α β).toFun n σ) ↔ A.mem σ) :
    HasHomology (A.projection K d).image.toFamily () H ↔
      HasHomology (B.projection K d).image.toFamily () H :=
  hasHomology_image_iff (f := (F.map α β).mapChains K d)
    (OrientedSimplicialSet.Hom.mapChains_mem _) (A.proj_mapChains B (F.map α β) h) (hF ⟨α⟩ ⟨β⟩)

/-- **The cellular chains of surfaces with given rims and entries** have the homology of their
moduli spaces. -/
theorem hasHomology_ends_iff (I : Set (Fin α.1.numOpen)) (J : Set (Fin β.1.numOpen)) :
    HasHomology (((rimsPart α.1 J ⊓ entriesPart β.1 I).surfaceClasses
        (detOrientationTheory L)).projection K d).image.toFamily () H ↔
      HasHomology (endsProjection K d I J).image.toFamily () H := by
  let P : ModuliPart α.1 β.1 := rimsPart α.1 J ⊓ entriesPart β.1 I
  have h₁ := hasHomology_part_iff (K := K) (d := d) (H := H)
    ((orientedFamilyMap L).functor.isQuasiFullyFaithful_of_bijective
      bijective_classMap_orientedFamilyMap) P.orientedFamilyMap_mem_iff
  have h₂ := hasHomology_part_iff (K := K) (H := H)
    (isQuasiFullyFaithful_flaggedSurfacesToSurfaces (isSmooth_orientationTheory L) d)
    (P.flaggedSurfacesToSurfaces_mem_iff _)
  have h₃ := hasHomology_part_iff (K := K) (H := H)
    (isQuasiFullyFaithful_flaggedSurfacesToFlags d) (P.flaggedSurfacesToFlags_mem_iff _)
  have h₄ := hasHomology_image_iff (H := H) (P := endsProjection K d I J)
    (Q := (P.fillingClasses (orientationTheory L)).projection K d)
    (f := (discValues K d β).app (openObj K d α))
    (fun h => (discValues K d β).app_mem (a := openObj K d α) h)
    (fun x => functor_map_proj (X := openObj K d α) (Y := openObj K d β) P
      (isInvariant_hasRims.and (isInvariant_hasEntries I))
      (fun hl h => and_congr (h.hasRims_iff hl) (h.hasEntries_iff hl)) (ObjectProperty.homMk x))
    (isHomologyIso_discValues (openObj K d α))
  exact h₁.symm.trans (h₂.symm.trans (h₃.trans h₄.symm))

end StatementNotions.OpenModuli
