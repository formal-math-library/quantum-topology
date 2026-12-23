import Canon.Lemmas.InfinityCat.CoCartesianSectionsRestrictColimits
import Canon.Lemmas.InfinityCat.MarkedDescent.BaseChange
import Canon.Lemmas.InfinityCat.SmallColimits
import Canon.Lemmas.InfinityCat.StableSections.SectionsOverValues

/-!
# Restriction of sections at one member of a family preserves colimits

Sections of a family over `S ⊗ T` over a map that is constant in `T` are sections of the member of
the family at the vertex.  If the fibres of this member have colimits of a shape and transports
keep them, then restriction of sections along maps keeps them.

## Main results

* `SatakeTheory.preservesColimitsOfShape_restriction_of_isPullback`: sections over maps that factor
  through a base change.
* `SatakeTheory.preservesColimitsOfShape_restriction_familyAt`: sections at one member of a family.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat
  InfinityCat.MarkedPair

namespace SatakeTheory

variable {M X B S T C K L : SSet.{u}}

/-- **Restriction of sections over maps that factor through a base change** preserves the colimits
that restriction of sections of the pulled back family preserves. -/
theorem preservesColimitsOfShape_restriction_of_isPullback {θ : M ⟶ X} {p : M ⟶ B} {q : X ⟶ S}
    {t : B ⟶ S} (sq : IsPullback θ p q t) (hq : IsCoCartesianFibration q) (v : K ⟶ B) (r : C ⟶ K)
    (h : PreservesColimitsOfShape L (restriction p r (rfl : r ≫ v = r ≫ v))) :
    PreservesColimitsOfShape L (restriction q r (Category.assoc r v t).symm) := by
  obtain ⟨F, hF, hFf⟩ := exists_isIso_sectionsOver_of_isPullback sq hq v
  obtain ⟨G, hG, hGf⟩ := exists_isIso_sectionsOver_of_isPullback sq hq (r ≫ v)
  have e : restriction p r (rfl : r ≫ v = r ≫ v) ≫ G =
      F ≫ restriction q r (Category.assoc r v t).symm := by
    refine sectionsAt_hom_ext ?_
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, hGf,
      reassoc_of% (restriction_family (q := p) r (rfl : r ≫ v = r ≫ v)),
      MonoidalCategory.whiskerLeft_comp, Category.assoc, restriction_family,
      whisker_exchange_assoc, hFf]
  have e' := (IsIso.inv_hom_id_assoc F _).symm.trans (congrArg (inv F ≫ ·) e.symm)
  intro g x hg
  refine (congrArg (fun φ : sectionsOver q (v ≫ t) ⟶ _ =>
    IsColimitCocone (g ≫ φ) (φ.app _ x)) e').mpr ?_
  exact (isColimitCocone_comp_iso_iff G _ _).2
    (h _ _ ((isColimitCocone_comp_iso_iff (inv F) g x).2 hg))

/-- **Restriction at one member of a family preserves colimits.** -/
theorem preservesColimitsOfShape_restriction_familyAt [Quasicategory S] {p : X ⟶ S ⊗ T}
    (hp : IsCoCartesianFibration p) (t : T _⦋0⦌)
    (hcol : ∀ s, HasColimitsOfShape L (fibre (familyAt p t) s : SSet.{u}))
    (hF : ∀ {s s' : S _⦋0⦌} (f : Edge s s'), ∃ F, IsAssociatedFunctor (familyAt p t) f F ∧
      PreservesColimitsOfShape L F)
    {v : K ⟶ S} {v' : K ⟶ S ⊗ T} (hv : v' = v ≫ lift (𝟙 S) (SSet.const t)) {u' : C ⟶ S ⊗ T}
    (r : C ⟶ K) (h : r ≫ v' = u') : PreservesColimitsOfShape L (restriction p r h) := by
  subst hv h
  exact preservesColimitsOfShape_restriction_of_isPullback (isPullback_familyAt p t) hp v r
    (preservesColimitsOfShape_restriction (hp.of_isPullback (isPullback_familyAt p t)) hcol hF r
      rfl)

end SatakeTheory
