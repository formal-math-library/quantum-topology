import Canon.Lemmas.MainEquivalence.Isogeny.BundleSheaves
import Canon.Lemmas.MainEquivalence.Isogeny.CoordinatePoints
import Canon.Lemmas.MainEquivalence.Isogeny.SectionHomotopy
import Canon.Lemmas.MainEquivalence.Kernels.Products

/-!
# Sheaves on bundles with a root and a point of affine space

Over the module without labels, the chains of Hecke actions are bundles with a square root of the
line, so chains with a point of affine space `Z` give points of the product of the gerbe of roots
with `Z`.  Sheaves on this product are sheaves on the chains with a point.

## Main definitions

* `MainEquivalence.coordinateIdentityPoint χ hχ α`: the dg points of the product.
* `MainEquivalence.coordinateSheaves χ hχ α`: sheaves on the product, over the module without
  labels.

## Main results

* `MainEquivalence.isPullback_coordinateIdentityPoint`
* `MainEquivalence.sectionsToFibre_fromChains`: pullback of sheaves on bundles.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat LanglandsStatement SatakeTheory CartesianMonoidalCategory ClassicalLanglands SSet
open DerivedGeometry.ClassicalPrestack (classicalPoints isPullback_classicalPoints deRhamMap)
open SatakeTheory.MainEquivalence (prodFst prodSnd)
open LanglandsSpectral (sectionsPullback sectionsPullback_proj)

noncomputable section

namespace MainEquivalence

/-- The values of pullbacks of sections along a composite. -/
theorem fibreMap_sectionsPullback_comp {B E K K' K'' : SSet.{u}} {p : E ⟶ B ⊗ NFin.{u}}
    {a : K ⟶ B} {a' : K' ⟶ B} {a'' : K'' ⟶ B} (f : K ⟶ K') (hf : f ≫ a' = a) (g : K' ⟶ K'')
    (hg : g ≫ a'' = a') (h : (f ≫ g) ≫ a'' = a) :
    fibreMap (sectionsPullback p (f ≫ g) h) (sectionsPullback_proj p (f ≫ g) h) (NFin.pt 1) =
      fibreMap (sectionsPullback p g hg) (sectionsPullback_proj p g hg) (NFin.pt 1) ≫
        fibreMap (sectionsPullback p f hf) (sectionsPullback_proj p f hf) (NFin.pt 1) := by
  rw [← cancel_mono (fibre _ (NFin.pt 1)).ι, Category.assoc, Straightening.fibreMap_ι,
    Straightening.fibreMap_ι, Straightening.fibreMap_ι_assoc,
    LanglandsSpectral.sectionsPullback_comp]

section Products

variable {k : Type u} [CommRing k] (A Z : ClassicalPrestack k)

/-- The dg points of the de Rham prestack of a product are pairs. -/
theorem isPullback_dgPointsMap_prodFst : IsPullback (Prestack.dgPointsMap (deRhamMap (prodFst A Z)))
    (Prestack.dgPointsMap (deRhamMap (prodSnd A Z))) (Prestack.dgPoints.algebra A.deRham)
      (Prestack.dgPoints.algebra Z.deRham) := by
  have h := (ClassicalPrestack.isPullback_dgPointsMap_classicalPoints (prodFst A Z)).paste_horiz
    (LanglandsTheory.isPullback_pointsMap_prod A Z).flip
  refine (IsPullback.of_right ?_ ((Prestack.dgPointsMap_algebra _).trans
    (Prestack.dgPointsMap_algebra _).symm) (isPullback_classicalPoints Z)).flip
  exact (congrArg₂ (fun a b => IsPullback a _ _ b)
    (ClassicalPrestack.dgPointsMap_classicalPoints (prodSnd A Z)).symm
      (isPullback_classicalPoints A).w).mp h

end Products

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ)

section Identity

variable {M : SSet.{u + 1}} (g : M ⟶ (globalAutomorphicPoints χ hχ).left)

/-- The points over the identity of the module without labels. -/
abbrev datumIdentityPoints : SSet.{u + 1} :=
  pullback (SSet.const (nerveEquiv.symm (Operation.identity (π := HeckeActionOperad.toFinPtd)
      (HeckeActionOperad.moduleObject.{u + 1} 0) bunPosition)) :
    Δ[0] ⟶ nerve HeckeOperation.{u}) (globalDatumOperations g)

/-- Forgetting the datum. -/
abbrev datumIdentityMap : datumIdentityPoints χ hχ g ⟶ bunIdentityPoints χ hχ :=
  identityPointsMap (HeckeActionOperad.moduleObject.{u + 1} 0) bunPosition (dgPointsOverMap g rfl)
    (dgPointsOverMap_globalOperations g)

/-- These points are those of the identity with a datum. -/
theorem isPullback_datumIdentityMap : IsPullback (datumIdentityMap χ hχ g) (pullback.snd _ _)
    (pullback.snd _ _) (dgPointsOverMap g rfl) := by
  refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback _ _)
  exact (congrArg₂ (fun a b => IsPullback a _ _ b) ((Category.comp_id _).symm.trans
    (pullback.lift_fst _ _ _).symm) (dgPointsOverMap_globalOperations g).symm).mp
      (IsPullback.of_hasPullback _ _)

theorem datumIdentityMap_algebra : datumIdentityMap χ hχ g ≫ pullback.snd _ _ ≫ pullback.snd _ _ =
    pullback.snd _ _ ≫ globalDatumAlgebras g :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ pullback.snd _ _)
    (pullback.lift_snd _ _ _)).trans ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _))))

end Identity

variable {n : ℕ} {F : CommAlgCat.{u} k ⥤ Type u}
  (α : affineCoordinates k n ≅ F ⋙ uliftFunctor.{u + 1})

/-- The dg point of a bundle with a root and coordinates. -/
def coordinateIdentityPoint : datumIdentityPoints χ hχ (globalCoordinateSpace χ hχ n).hom ⟶
    (Prestack.dgPoints ((squareRootGerbe L).prod (.ofFunctor F)).deRham : SSet.{u + 1}) :=
  (isPullback_dgPointsMap_prodFst (squareRootGerbe L) (.ofFunctor F)).lift
    (datumIdentityMap χ hχ _ ≫ bunIdentityPoint χ hχ)
    (pullback.snd _ _ ≫ coordinateDgPoint χ hχ α)
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (bunIdentityPoint_algebra χ hχ)).trans
      ((datumIdentityMap_algebra χ hχ _).trans ((congrArg (_ ≫ ·)
        (IsPullback.lift_snd _ _ _ _).symm).trans (Category.assoc _ _ _).symm))))

theorem coordinateIdentityPoint_fst : coordinateIdentityPoint χ hχ α ≫
    Prestack.dgPointsMap (deRhamMap (prodFst (squareRootGerbe L) (.ofFunctor F))) =
      datumIdentityMap χ hχ _ ≫ bunIdentityPoint χ hχ :=
  IsPullback.lift_fst _ _ _ _

theorem coordinateIdentityPoint_snd : coordinateIdentityPoint χ hχ α ≫
    Prestack.dgPointsMap (deRhamMap (prodSnd (squareRootGerbe L) (.ofFunctor F))) =
      pullback.snd _ _ ≫ coordinateDgPoint χ hχ α :=
  IsPullback.lift_snd _ _ _ _

/-- **The bundles with roots and coordinates** are those of the identity points. -/
theorem isPullback_coordinateIdentityPoint : IsPullback (datumIdentityMap χ hχ _)
    (coordinateIdentityPoint χ hχ α) (bunIdentityPoint χ hχ)
      (Prestack.dgPointsMap (deRhamMap (prodFst (squareRootGerbe L) (.ofFunctor F)))) := by
  have h := (isPullback_datumIdentityMap χ hχ (globalCoordinateSpace χ hχ n).hom).flip.paste_horiz
    (isPullback_coordinateDgPoint χ hχ α).flip
  refine (IsPullback.of_right ?_ (coordinateIdentityPoint_fst χ hχ α)
    (isPullback_dgPointsMap_prodFst (squareRootGerbe L) (.ofFunctor F)).flip).flip
  exact (congrArg₂ (fun a b => IsPullback a _ _ b) (coordinateIdentityPoint_snd χ hχ α).symm
    (bunIdentityPoint_algebra χ hχ).symm).mp h

/-- It keeps the algebras. -/
theorem coordinateIdentityPoint_algebra : coordinateIdentityPoint χ hχ α ≫
    Prestack.dgPoints.algebra ((squareRootGerbe L).prod (.ofFunctor F)).deRham =
      pullback.snd _ _ ≫ globalDatumAlgebras (globalCoordinateSpace χ hχ n).hom :=
  (congrArg (coordinateIdentityPoint χ hχ α ≫ ·) (Prestack.dgPointsMap_algebra
    (deRhamMap (prodFst (squareRootGerbe L) (.ofFunctor F)))).symm).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Prestack.dgPoints.algebra _)
        (coordinateIdentityPoint_fst χ hχ α)).trans ((Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) (bunIdentityPoint_algebra χ hχ)).trans
            (datumIdentityMap_algebra χ hχ _)))))

variable [CharZero k]

/-- **Sheaves on bundles with roots and coordinates**, over the module without labels. -/
def coordinateSheaves :
    (Prestack.QCoh ((squareRootGerbe L).prod (.ofFunctor F)).deRham : SSet.{u + 1}) ⟶
      fibre (globalDatumSheaves.proj (globalCoordinateSpace χ hχ n).hom)
        (nerveEquiv.symm (HeckeActionOperad.moduleObject.{u + 1} 0)) :=
  correspondenceFamily.sectionsToFibre eq_bunPosition.{u} (globalDatumOperations _)
    (globalDatumAlgebras _) (moduleFamilyProj k) (Prestack.dgPoints.algebra _)
      (coordinateIdentityPoint χ hχ α) (coordinateIdentityPoint_algebra χ hχ α)

omit [CharZero k] in
theorem fromChains_proj {M : SSet.{u + 1}} (g : M ⟶ (globalAutomorphicPoints χ hχ).left) :
    globalDatumSheaves.fromChains g ≫ globalDatumSheaves.proj g = correspondenceFamily.proj _ _ _ :=
  correspondenceFamily.pullback_proj _ _ _ _

/-- **Pullback of sheaves on bundles** to bundles with coordinates. -/
theorem sectionsToFibre_fromChains :
    correspondenceFamily.sectionsToFibre eq_bunPosition.{u} (globalOperations χ hχ)
        (pullback.snd _ _) (moduleFamilyProj k)
        (Prestack.dgPoints.algebra (squareRootGerbe L).deRham) (bunIdentityPoint χ hχ)
        (bunIdentityPoint_algebra χ hχ) ≫
      fibreMap (globalDatumSheaves.fromChains (globalCoordinateSpace χ hχ n).hom)
        (fromChains_proj χ hχ _) _ =
      ClassicalPrestack.dmodPullback (prodFst (squareRootGerbe L) (.ofFunctor F)) ≫
        coordinateSheaves χ hχ α := by
  have hf : (coordinateIdentityPoint χ hχ α ≫ Prestack.dgPointsMap
      (deRhamMap (prodFst (squareRootGerbe L) (.ofFunctor F)))) ≫ Prestack.dgPoints.algebra _ =
        pullback.snd _ _ ≫ globalDatumAlgebras (globalCoordinateSpace χ hχ n).hom :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Prestack.dgPointsMap_algebra _)).trans
      (coordinateIdentityPoint_algebra χ hχ α))
  refine (sectionsToFibre_comp_pullback eq_bunPosition.{u} (dgPointsOverMap _ rfl)
    (dgPointsOverMap_globalOperations _) (pullback.lift_snd _ _ _) (bunIdentityPoint χ hχ)
      (bunIdentityPoint_algebra χ hχ) (coordinateIdentityPoint_fst χ hχ α).symm hf).trans ?_
  refine Eq.trans ?_ (congrArg (_ ≫ ·) (sectionsToFibre_eq eq_bunPosition.{u}
    (coordinateIdentityPoint χ hχ α) (coordinateIdentityPoint_algebra χ hχ α))).symm
  refine Eq.trans (congrArg (· ≫ _) ?_) (Category.assoc _ _ _)
  exact Eq.trans (fibreMap_sectionsPullback_comp (coordinateIdentityPoint χ hχ α)
    (coordinateIdentityPoint_algebra χ hχ α) _ (Prestack.dgPointsMap_algebra _) hf)
      (congrArg (· ≫ _) (dmodPullback_eq _)).symm

end MainEquivalence
