import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals.Descent.Proofs.SectionsParts
import Canon.Lemmas.SatakeTheory.RankOne.SmoothCrystalsLight.Descent.AffinePointSections
import Canon.Lemmas.SatakeTheory.RankOne.SmoothCrystalsLight.Descent.Proofs.AffinePartLocalisation

/-!
# Localisation of complexes to sections over classical points

A map from complexes of D-modules to sections over the classical points with Cartesian values on
supported complexes and the resolved comparison on affine opens with coordinates is a
localisation at quasi-isomorphisms.

## Main results

* `SatakeTheory.SmoothCrystalsLight.isLocalizationAt_sections_of_etaleCharts`.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  AlgebraicGeometry SatakeTheory.RankOne.AlgebraicGeometry MarkedPair

noncomputable section

namespace SatakeTheory.RankOne.SmoothCrystalsLight

open _root_.DerivedGeometry SatakeTheory.RankOne.DerivedGeometry _root_.DerivedGeometry.SmoothCrystals
  SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] SmoothCrystals.functionsModule sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}

/-- **Complexes of D-modules localise to sections over the classical points** when supported ones
have Cartesian values and the families on affine opens with étale coordinates are those of the
resolved comparison. -/
theorem isLocalizationAt_sections_of_etaleCharts [Smooth X.hom]
    (hX : smoothSeparatedFiniteType k X)
    (Ψ : nerve (isKFlatDModuleComplex X).FullSubcategory ⟶
      sectionsOver (moduleOneProj k) (nerveMap (ReductionPoint.forget X) ≫ resolvedPoints k))
    (hΨ : ∀ e, nerveEdges ((qcQuasiIso X).inverseImage (fromKFlat X)) e →
      (sectionsOver (moduleOneProj k)
        (nerveMap (ReductionPoint.forget X) ≫ resolvedPoints k)).IsInvertibleEdge (Ψ.app _ e))
    (hcart : ∀ {W : X.left.Opens}, IsAffineOpen W →
      ∀ K : (isKFlatDModuleComplex X).FullSubcategory,
      (∀ i, IsAffineOpen.IsSupported W (((forgetActionComplex X).obj K.obj).X i)) →
      ∀ (z : ReductionPoint X) (N : (ReductionPoint.landsIn W).FullSubcategory)
        (η : z ⟶ (ReductionPoint.landsIn W).ι.obj N),
        (ReductionPoint.landsIn W).ι.IsUniversalArrowTo η →
        SSet.IsCartesianEdge (moduleOneProj k)
          ((sectionsAt.value (moduleOneProj k)
            (fst (nerve (ReductionPoint X)) Δ[0] ≫
              nerveMap (ReductionPoint.forget X) ≫ resolvedPoints k)
            (stdSimplex.obj₀Equiv.symm 0) (Ψ.app _ (ComposableArrows.mk₀ K))).app _
              (ComposableArrows.mk₁ η)))
    (hfamily : ∀ {W : X.left.Opens} (hW : IsAffineOpen W),
      haveI := smooth_functions (k := k) hW
      AreNaturallyEquivalentOver (moduleFamilyProj k)
      (nerveMap (ClassicalPoint.toReductionPoint (openPoint hW)) ▷ _ ≫ _ ◁ Ψ ≫
        MarkedPair.sectionFamily (moduleOneProj k)
          (fst _ Δ[0] ≫ nerveMap (ReductionPoint.forget X) ≫ resolvedPoints k)
          (stdSimplex.obj₀Equiv.symm 0) ≫
        (InfinityCat.fibre (moduleFamilyToNFin k) (NFin.pt.{u + 1} 1)).ι)
      (nerveMap (finiteTypePoints k Γ(X.left, W)).ι ▷ _ ≫ _ ◁ nerveMap (openSectionsComplex hW) ≫
        PointModels.pointPairs ≫ (PointModels.standard k Γ(X.left, W)).resolvedComparison)) :
    IsLocalizationAt (nerveEdges ((qcQuasiIso X).inverseImage (fromKFlat X))) Ψ := by
  have := isNoetherian_of_smoothSeparatedFiniteType hX
  obtain ⟨n, W, hcover, hW, hσ⟩ := exists_finite_formallyEtale_cover X
  refine isLocalizationAt_sections_of_affine_parts hX W hW hcover Ψ hΨ (fun m => ?_)
    fun m => hcart (hW m)
  obtain ⟨σ, _, _, _, _⟩ := hσ m
  exact exists_affinePart_localisation (σ := σ) (hW m) (openSectionsComplex (hW m)) Ψ
    (hfamily (hW m))

end SatakeTheory.RankOne.SmoothCrystalsLight

end
