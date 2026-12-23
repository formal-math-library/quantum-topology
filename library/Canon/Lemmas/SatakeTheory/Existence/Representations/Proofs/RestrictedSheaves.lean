import Canon.Lemmas.LanglandsTheory.Family.Proofs.SectionFibres
import Canon.Lemmas.LanglandsTheory.LevelFibre.IdentityPoints
import Canon.Lemmas.SatakeTheory.Tori.Scalars.RestrictionColimits

/-!
# Sheaves restricted to the points over a tuple preserve colimits

Sheaves on a space over the dg algebras restrict along maps to it from the points over a tuple, and
restriction preserves small colimits.

## Main results

* `SatakeTheory.preservesSmallColimits_of_restrict`
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat DerivedGeometry LanglandsSpectral

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] {Z C : SSet.{u + 1}} (b : Z ⟶ DGAlgebra k)

/-- Restriction of modules along a map of spaces over the dg algebras preserves small colimits. -/
theorem preservesSmallColimits_restriction_algebra {v : C ⟶ DGAlgebra k ⊗ NFin.{u + 1}}
    (r : C ⟶ Z) (h : r ≫ b ≫ lift (𝟙 _) (SSet.const (NFin.pt.{u + 1} 1)) = v) :
    SSet.PreservesSmallColimits.{u} (MarkedPair.restriction (moduleFamilyProj k) r h) := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have hp := isCoCartesianFibration_moduleFamilyProj k
  have := MarkedPair.quasicategory_sectionsOver hp.1
    (b ≫ lift (𝟙 _) (SSet.const (NFin.pt.{u + 1} 1)))
  have := MarkedPair.quasicategory_sectionsOver hp.1 v
  refine (preservesSmallColimits_iff _).2 fun L hL =>
    preservesColimitsOfShape_restriction_familyAt hp (NFin.pt.{u + 1} 1)
      (fun s => hasColimitsOfShape_moduleOne exists_isPresentable_moduleCategory s hL) (fun f => ?_)
      rfl r h
  obtain ⟨F, hF, hFc, -⟩ := LanglandsTheory.exists_moduleTransport f
  exact ⟨F, hF, hFc L hL⟩

/-- **Sheaves restricted along a map of spaces** preserve small colimits. -/
theorem preservesSmallColimits_of_restrict {v : C ⟶ DGAlgebra k ⊗ NFin.{u + 1}} {r : C ⟶ Z}
    (h : r ≫ b ≫ lift (𝟙 _) (SSet.const (NFin.pt.{u + 1} 1)) = v)
    {R : (underlying (coCartesianSectionsProj (moduleFamilyProj k) (b ▷ NFin.{u + 1})) :
      SSet.{u + 1}) ⟶ MarkedPair.sectionsOver (moduleFamilyProj k) v}
    (hR : C ◁ R ≫ MarkedPair.sectionFamily (moduleFamilyProj k) _ _ =
      r ▷ _ ≫ MarkedPair.sectionFamily (moduleFamilyProj k) (b ▷ NFin.{u + 1})
        (NFin.pt.{u + 1} 1)) : SSet.PreservesSmallColimits.{u} R := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have hp := isCoCartesianFibration_moduleFamilyProj k
  have hb : MarkedPair.baseAt (b ▷ NFin.{u + 1}) (NFin.pt.{u + 1} 1) =
      b ≫ lift (𝟙 _) (SSet.const (NFin.pt.{u + 1} 1)) := by
    rw [MarkedPair.baseAt, lift_whiskerRight, Category.id_comp, comp_lift, Category.comp_id,
      SSet.comp_const]
  have hb' := hb.trans
    (MarkedPair.baseAt_fst (b ≫ lift (𝟙 _) (SSet.const (NFin.pt.{u + 1} 1)))).symm
  obtain ⟨I, hI⟩ := MarkedPair.exists_restrict (q := moduleFamilyProj k) (𝟙 Z)
    ((Category.id_comp _).trans hb')
  have := MarkedPair.isIso_of_restrict_id hb' hI
  have e : I ≫ MarkedPair.restriction (moduleFamilyProj k) r h = R := by
    refine MarkedPair.sectionsAt_hom_ext ?_
    rw [MarkedPair.whiskerLeft_comp_sectionFamily hI (MarkedPair.restriction_family r h),
      Category.comp_id, hR]
  have := MarkedPair.quasicategory_sectionsAt hp.1 (g := b ▷ NFin.{u + 1}) (t := NFin.pt.{u + 1} 1)
  have := MarkedPair.quasicategory_sectionsOver hp.1
    (b ≫ lift (𝟙 _) (SSet.const (NFin.pt.{u + 1} 1)))
  exact e ▸ PresentableObj.preservesSmallColimits_comp
    (isEquivalence_of_isIso I).preservesSmallColimits
      (preservesSmallColimits_restriction_algebra b r h)

end SatakeTheory
