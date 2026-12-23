import Canon.ClassicalLanglands.DModule.InverseImage
import Canon.Lemmas.LanglandsSatake.Convolution.RelativeDimensionParts
import Canon.Lemmas.SatakeTheory.CompactDeRham.SupportedPart
import Canon.Lemmas.SatakeTheory.Existence.InverseImage.ShiftedParts

/-!
# Sections with support of extraordinary inverse images

The extraordinary inverse image of D-modules is the inverse image, shifted on each part by the
relative dimension.  So its sections with support in a closed subset of one relative dimension map
to the shifted inverse image, and modules with this support have the same maps to both.

## Main results

* `SatakeTheory.exists_supportedShriek_toInverseImage`
-/

noncomputable section

universe w w' u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace ClassicalLanglands DerivedCategory
  LanglandsSatake DerivedGeometry

namespace SatakeTheory

variable {k : Type u} [Field k] {X Y : Over (Spec (CommRingCat.of k))}
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
  [HasDerivedCategory.{w'} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [Smooth X.hom] [Smooth Y.hom] [QuasiCompact X.hom] (q : X ⟶ Y) (E : Closeds X.left) {r : ℤ}
  (hr : (E : Set X.left) ⊆ relativeDimensionPart q r)

include hr

/-- **Sections with support of extraordinary inverse images**, where the map has one relative
dimension on the support. -/
theorem exists_supportedShriek_toInverseImage :
    ∃ σ : shriekPullback q ⋙ derivedSupportedSections E (differentialOperatorSheaf X) ⟶
        derivedInverseImage q ⋙ shiftFunctor _ r,
      ∀ M : SheafOfModules.{u} (differentialOperatorSheaf X),
        (∀ x ∉ E, IsZero ((SheafOfModules.stalkAb (differentialOperatorSheaf X) x).obj M)) →
          ∀ (n : ℤ) K, Function.Bijective fun f : (singleFunctor _ n).obj M ⟶
            (shriekPullback q ⋙ derivedSupportedSections E _).obj K => f ≫ σ.app K := by
  let (U : Opens X.left) := HasDerivedCategory.standard
    (SheafOfModules.{u} (restrictSheafRing U (differentialOperatorSheaf X)))
  have : CompactSpace X.left := compactSpace_of_quasiCompact X
  obtain ⟨τ, hτ⟩ := exists_componentShift_toShift (R := differentialOperatorSheaf X)
    (pairwise_disjoint_dimensionPairLocus q) (iSup_dimensionPairLocus q)
    (fun p => (p.1 : ℤ) - p.2) r
  refine ⟨Functor.whiskerLeft (shriekPullback q) (derivedSupportedSectionsι E _) ≫
    (Functor.rightUnitor _).hom ≫ Functor.whiskerLeft (derivedInverseImage q) τ, fun M hM n K => ?_⟩
  have h₁ := bijective_comp_derivedSupportedSectionsι (Z := E) (R := differentialOperatorSheaf X)
    (supportOutside_single E.compl (fun x hx => hM x hx) n) ((shriekPullback q).obj K)
  have h₂ := hτ ((singleFunctor _ n).obj M) ((derivedInverseImage q).obj K) fun p hp =>
    supportOutside_single (dimensionPairLocus q p) (fun x hx => hM x fun hxE => hp
      ((mem_relativeDimensionPart_iff q hx.1 hx.2).1 (hr hxE))) n
  refine Eq.mpr (congrArg Function.Bijective (funext fun f => ?_)) (h₂.comp h₁)
  exact (congrArg (f ≫ ·) (congrArg (_ ≫ ·) (Category.id_comp _))).trans (Category.assoc _ _ _).symm

end SatakeTheory

end
