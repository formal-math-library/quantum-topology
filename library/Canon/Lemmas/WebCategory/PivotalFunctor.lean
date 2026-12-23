import Canon.Lemmas.TensorCat.PivotalDuals
import Canon.Lemmas.WebCategory.PivotalStructure

/-!
# Pivotal functors on planar webs

A monoidal functor on a category of planar webs is pivotal as soon as it takes the strands, with
their cups and caps on both sides, to pivotal duals.

## Main results

* `Skein.PlanarWebCategory.isPivotalFunctor_iff`
-/

universe u v w

open CategoryTheory MonoidalCategory

namespace Skein.PlanarWebCategory

open TwoSidedDualB TensorCat

variable {K : Type u} [CommRing K] {S : PlanarWebSignature} {rel : S.Relations K}

/-- The nested cups and caps are those of the pivotal structure. -/
theorem isPivotal_wordTwoSidedDual (X : PlanarWebCategory S rel) :
    (wordTwoSidedDual rel X.word).IsPivotal := by
  refine ⟨𝟙 _, ?_, ?_⟩
  · rw [id_whiskerRight, MonoidalCategory.whiskerLeft_id]
    rfl
  · rw [id_whiskerRight, MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.id_comp]
    exact PivotalCategoryB.isoOfLeftDualPairing_hom_evaluation (wordTwoSidedDual rel X.word).left

/-- The cup and the cap of a strand on both sides are those of the pivotal structure. -/
theorem isPivotal_strandTwoSidedDual (c : S.Colour) : (strandTwoSidedDual rel c).IsPivotal :=
  (isPivotal_wordTwoSidedDual (ofColour rel c)).of_iso (ρ_ _).symm
    (strandTwoSidedDual rel c).balanced_rightUnitor_inv

variable {C : Type v} [Category.{w} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {F : PlanarWebCategory S rel ⥤ C} [F.Monoidal]

/-- A monoidal functor that is pivotal at a strand is pivotal at the dual strand. -/
theorem isPivotal_map_dual {c : S.Colour} (h : ((strandTwoSidedDual rel c).map F).IsPivotal) :
    ((strandTwoSidedDual rel (S.dual c)).map F).IsPivotal := by
  obtain ⟨g, hg⟩ := exists_balanced_dual rel c
  exact h.flip.of_iso (F.mapIso (Iso.refl _)) ((Balanced.symm (f := Iso.refl _) hg).map F)

/-- **A monoidal functor on planar webs is pivotal if and only if it is at the strands.** -/
theorem isPivotalFunctor_iff :
    IsPivotalFunctor F ↔ ∀ c, ((strandTwoSidedDual rel c).map F).IsPivotal := by
  refine ⟨fun h c => h.isPivotal_map (isPivotal_strandTwoSidedDual c), fun h =>
    isPivotalFunctor_iff_forall_isPivotal.2 fun X => ?_⟩
  have key : ∀ t, ((wordTwoSidedDual rel t).map F).IsPivotal := by
    intro t
    induction t with
    | nil => exact isPivotal_map_unit F
    | cons c t ih => exact isPivotal_map_tensor (h c) ih
  obtain ⟨g, hg⟩ := isPivotal_pivotal.exists_balanced (isPivotal_wordTwoSidedDual X) (𝟙 X)
  exact (key X.word).of_iso (F.mapIso (Iso.refl X)) (hg.map F)

end Skein.PlanarWebCategory
