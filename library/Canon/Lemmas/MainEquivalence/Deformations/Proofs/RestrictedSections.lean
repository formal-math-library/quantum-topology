import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Sections.Functor
import Canon.Lemmas.DerivedGeometry.DGModule.Proofs.TransformationFamilies
import Canon.Lemmas.InfinityCat.CoCartesianFamilyReplacement
import Canon.Lemmas.InfinityCat.CoCartesianSectionsComparison
import Canon.Lemmas.InfinityCat.SectionsRestrictionReflects
import Canon.Lemmas.SatakeTheory.Unique.RestrictedTorsors

/-!
# Sections of restricted complexes of representations

Complexes of representations of an affine group scheme are coCartesian sections of modules over the
trivial torsors.  Along a homomorphism of groups the sections of the restrictions are those of the
complexes, restricted along the map of trivial torsors.

## Main results

* `SatakeTheory.MainEquivalence.areNaturallyEquivalentOver_restrictTo`: sections restrict in the same
  way along equivalent maps.
* `SatakeTheory.MainEquivalence.areNaturallyEquivalentOver_toSections`: the sections of restrictions.
-/

noncomputable section

universe u

open CategoryTheory SSet InfinityCat MonoidalCategory CartesianMonoidalCategory
  DerivedGeometry DerivedGeometry.ComoduleTuple DerivedGeometry.TrivialTorsors

namespace SatakeTheory.MainEquivalence

section Restriction

variable {X S T K K' : SSet.{u}} {q : X ⟶ S ⊗ T} {p : K ⟶ S}

/-- **Restrictions of sections along equivalent maps** are equivalent. -/
theorem areNaturallyEquivalentOver_restrictTo [Quasicategory (S ⊗ T)] [Quasicategory T]
    (hq : IsCoCartesianFibration q) {a a' : K' ⟶ K} (h : AreNaturallyEquivalentOver p a a')
    {g : K' ⊗ T ⟶ S ⊗ T} (ha : a ▷ T ≫ p ▷ T = g) (ha' : a' ▷ T ≫ p ▷ T = g) :
    AreNaturallyEquivalentOver (coCartesianSectionsProj q g)
      (coCartesianSectionsRestrictTo q a ha) (coCartesianSectionsRestrictTo q a' ha') := by
  have := hq.1
  have hf : ∀ {b : K' ⟶ K} (hb : b ▷ T ≫ p ▷ T = g),
      familyOf (coCartesianSectionsRestrictTo q b hb) = b ▷ _ ≫ familyOf (𝟙 _) := fun {b} hb => by
    subst hb
    exact familyOf_coCartesianSectionsRestrict _ _
  obtain ⟨W, rfl, rfl, hW, -⟩ := h.exists_invertibleTransformation
  refine areNaturallyEquivalentOver_of_familyOf ?_ ?_
  · rw [coCartesianSectionsRestrictTo_proj, coCartesianSectionsRestrictTo_proj]
  · rw [hf, hf]
    refine areNaturallyEquivalentOver_whiskerRight_familyOf hq W
      (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) _
    · have e : ((ι₀ ≫ W) ▷ T ≫ p ▷ T) ≫ fst S T = fst K' T ≫ (ι₀ ≫ W) ≫ p := by
        rw [Category.assoc, whiskerRight_fst, whiskerRight_fst_assoc]
      rw [TwoCells.timesHomotopy, Category.assoc, whiskerRight_fst, lift_fst_assoc, Category.assoc,
        hW, lift_fst_assoc, Category.assoc, Category.assoc (fst _ _) _ (fst S T), e]
    · rw [TwoCells.timesHomotopy, Category.assoc, whiskerRight_snd, lift_snd, Category.assoc,
        Category.assoc, whiskerRight_snd, whiskerRight_snd]

end Restriction

variable {k : Type u} [Field k] [CharZero k] {H H' : Type u} [CommRing H] [HopfAlgebra k H]
  [CommRing H'] [HopfAlgebra k H'] (π : H →ₐc[k] H')

/-- The resolved modules of tuples of complexes at the images of the trivial torsors. -/
def restrictResolved : (torsorsAlong π).prod (𝟭 (ComoduleTuple k H)) ⋙ resolvedBaseChange k H ≅
    (𝟭 (TrivialTorsors k H')).prod (ComoduleTuple.restrict π) ⋙ resolvedBaseChange k H' :=
  Functor.isoWhiskerRight (restrictExtensions π) (ModuleTuple.toSemifreeTuples k)

/-- The family of the restrictions of complexes is the pullback of the family of the complexes. -/
theorem areNaturallyEquivalentOver_torsorFamily :
    AreNaturallyEquivalentOver (moduleFamilyProj k)
      (nerveMap (torsorsAlong π) ▷ nerve (ComoduleTuple k H) ≫ torsorFamily k H)
      (nerve (TrivialTorsors k H') ◁ nerveMap (ComoduleTuple.restrict π) ≫ torsorFamily k H') := by
  let P : nerve (TrivialTorsors k H') ⊗ nerve (ComoduleTuple k H) ⟶
      nerve (TrivialTorsors k H' × ComoduleTuple k H) :=
    { app := fun _ => ↾fun x => Functor.prod' x.1 x.2
      naturality := fun _ _ _ => rfl }
  refine CatTransfer.areNaturallyEquivalentOver_comp_left P
    (SemifreeTuples.areNaturallyEquivalentOver_toFamily
      (F := (torsorsAlong π).prod (𝟭 (ComoduleTuple k H)) ⋙ resolvedBaseChange k H)
      (restrictResolved π).hom (fun c => ⟨rfl, ?_⟩) (fun c => ⟨rfl, rfl⟩) fun c => ?_)
  · exact (TrivialTorsors.resolutions k H').map_id c.1
  · have := quasicategory_moduleFamily k
    exact (isInvertibleEdge_iff_edge _).1
      ((isInvertibleEdge_edgeMk_of_isIso ((restrictResolved π).hom.app c)).map
        (SemifreeTuples.toFamily k))

/-- The trivial torsors have the algebras of their images. -/
theorem torsorsAlong_resolutionsMap :
    nerveMap (torsorsAlong π) ▷ NFin.{u + 1} ≫ resolutionsMap k H ▷ NFin.{u + 1} =
      resolutionsMap k H' ▷ NFin.{u + 1} :=
  rfl

/-- **Sections of restricted complexes** are the restrictions of the sections along the map of
trivial torsors. -/
theorem areNaturallyEquivalentOver_toSections :
    AreNaturallyEquivalentOver (sectionsProj k H')
      (toSections k H ≫ coCartesianSectionsRestrictTo (moduleFamilyProj k)
        (nerveMap (torsorsAlong π)) (torsorsAlong_resolutionsMap π))
      (nerveMap (ComoduleTuple.restrict π) ≫ toSections k H') := by
  have := quasicategory_dgAlgebra k
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have : Quasicategory (DGAlgebra k ⊗ NFin.{u + 1} : SSet.{u + 1}) := quasicategory_tensorObj _ _
  have := innerFibration_moduleFamilyProj k
  refine areNaturallyEquivalentOver_of_familyOf ?_ ?_
  · rw [Category.assoc, Category.assoc, coCartesianSectionsRestrictTo_proj, toSections_proj]
    exact (congrArg (nerveMap (ComoduleTuple.restrict π) ≫ ·) (toSections_proj k H')).symm
  · have h : familyOf (toSections k H ≫ coCartesianSectionsRestrictTo (moduleFamilyProj k)
        (nerveMap (torsorsAlong π)) (torsorsAlong_resolutionsMap π)) =
          nerveMap (torsorsAlong π) ▷ _ ≫ torsorFamily k H :=
      (uncurry_comp_coCartesianSectionsRestrict _ (toSections k H)).trans
        (congrArg (_ ≫ ·) (uncurry_toSections k H))
    have h' : familyOf (nerveMap (ComoduleTuple.restrict π) ≫ toSections k H') =
        _ ◁ nerveMap (ComoduleTuple.restrict π) ≫ torsorFamily k H' :=
      (familyOf_comp _ _).trans (congrArg (_ ≫ ·) (uncurry_toSections k H'))
    rw [h, h']
    exact areNaturallyEquivalentOver_torsorFamily π

end SatakeTheory.MainEquivalence

end
