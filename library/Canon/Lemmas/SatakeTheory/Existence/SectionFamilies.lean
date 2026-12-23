import Canon.Lemmas.LanglandsSpectral.HK.Family.SectionsOperators

/-!
# Families of coCartesian sections

Let `p` be a family over parameters and pointed finite sets.  Points of it along a space that move
along a simplicial set `C` over pointed finite sets and are coCartesian along the space are a map of
`C` to the coCartesian sections along the space, naturally in `C` and in the space.

## Main definitions and results

* `SatakeTheory.IsSectionFamily`: such points.
* `SatakeTheory.IsSectionFamily.value`: the map, with `value_whiskerLeft` and `value_pullback`.
-/

universe w

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat InfinityCat.Operators LanglandsSpectral
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace SatakeTheory

variable {B E K K' C C' : SSet.{w}}

/-- Points of a family along a space that move along `C` over pointed finite sets and are
coCartesian along the space. -/
structure IsSectionFamily (p : E ⟶ B ⊗ NFin.{w}) (a : K ⟶ B) (ν : C ⟶ NFin.{w})
    (T : K ⊗ C ⟶ E) : Prop where
  comp : T ≫ p = K ◁ ν ≫ a ▷ NFin.{w}
  isCoCartesianEdge : ∀ (e : K _⦋1⦌) (y : C _⦋0⦌), IsCoCartesianEdge p (T.app _ (e, C.σ 0 y))

namespace IsSectionFamily

variable {p : E ⟶ B ⊗ NFin.{w}} {a : K ⟶ B} {a' : K' ⟶ B} {ν : C ⟶ NFin.{w}} {T : K ⊗ C ⟶ E}
  (h : IsSectionFamily p a ν T)

/-- The map to the sections of such a family. -/
def value : C ⟶ sectionsOn p a :=
  (exists_hom_coCartesianSections T ν h.comp h.isCoCartesianEdge).choose

theorem uncurry_value :
    MonoidalClosed.uncurry (h.value ≫ (coCartesianSections p _).ι ≫ fst _ _) = T :=
  (exists_hom_coCartesianSections T ν h.comp h.isCoCartesianEdge).choose_spec.1

theorem value_proj : h.value ≫ coCartesianSectionsProj p _ = ν :=
  (exists_hom_coCartesianSections T ν h.comp h.isCoCartesianEdge).choose_spec.2

include h in
theorem whiskerLeft (φ : C' ⟶ C) : IsSectionFamily p a (φ ≫ ν) (K ◁ φ ≫ T) where
  comp := by rw [Category.assoc, h.comp, MonoidalCategory.whiskerLeft_comp_assoc]
  isCoCartesianEdge e y := by
    have := h.isCoCartesianEdge e (φ.app _ y)
    rwa [← σ_naturality_apply] at this

/-- The map to the sections is natural in the indices. -/
theorem value_whiskerLeft (φ : C' ⟶ C) : (h.whiskerLeft φ).value = φ ≫ h.value := by
  refine coCartesianSections_hom_ext ?_ ?_
  · rw [uncurry_value, Category.assoc, MonoidalClosed.uncurry_natural_left, uncurry_value]
  · exact (h.whiskerLeft φ).value_proj.trans
      ((congrArg (φ ≫ ·) h.value_proj).symm.trans (Category.assoc _ _ _).symm)

include h in
theorem pullback (f : K' ⟶ K) (hf : f ≫ a = a') : IsSectionFamily p a' ν (f ▷ C ≫ T) where
  comp := by
    subst hf
    rw [Category.assoc, h.comp, ← MonoidalCategory.whisker_exchange_assoc,
      MonoidalCategory.comp_whiskerRight]
  isCoCartesianEdge e y := h.isCoCartesianEdge (f.app _ e) y

/-- The map to the sections is natural in the space. -/
theorem value_pullback (f : K' ⟶ K) (hf : f ≫ a = a') :
    (h.pullback f hf).value = h.value ≫ sectionsPullback p f hf := by
  refine coCartesianSections_hom_ext ?_ ?_
  · rw [uncurry_value, Category.assoc, reassoc_of% (sectionsPullback_ι p f hf), whiskerRight_fst,
      ← Category.assoc, ← Category.assoc, MonoidalClosed.uncurry_pre_app, Category.assoc,
      uncurry_value]
  · refine (h.pullback f hf).value_proj.trans (h.value_proj.symm.trans ?_)
    rw [Category.assoc]
    exact congrArg (h.value ≫ ·) (sectionsPullback_proj p f hf).symm

end IsSectionFamily

end SatakeTheory

end
