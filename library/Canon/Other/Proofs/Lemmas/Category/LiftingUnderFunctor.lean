import Mathlib.CategoryTheory.SmallObject.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Preorder

/-!
# Saturated classes under a functor which preserves colimits

If a family of maps permits the small object argument and a functor preserving small colimits
sends it into a class defined by a left lifting property, then the functor sends the whole
saturated class into it.

## Main results

* `CategoryTheory.MorphismProperty.llp_rlp_le_inverseImage`
-/

universe w v v' u u'

namespace CategoryTheory.MorphismProperty

open Limits

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]

/-- A functor preserving small colimits which sends a family permitting the small object argument
into a left lifting class sends its saturation into that class. -/
theorem llp_rlp_le_inverseImage (I : MorphismProperty C) [HasSmallObjectArgument.{w} I]
    (F : C ⥤ D) [PreservesColimitsOfSize.{w, w} F] (T : MorphismProperty D)
    (h : I ≤ T.llp.inverseImage F) : I.rlp.llp ≤ T.llp.inverseImage F := by
  rw [llp_rlp_of_hasSmallObjectArgument', retracts_le_iff]
  have := PreservesColimitsOfSize.preservesFiniteColimits.{w, w} F
  have hp : (coproducts.{w} I).pushouts ≤ T.llp.inverseImage F := by
    rintro X Y g ⟨_, _, g', a, b, hg', sq⟩
    refine MorphismProperty.of_isPushout (P := T.llp) (sq.map F) ?_
    rw [coproducts_iff] at hg'
    obtain ⟨J, ⟨X₁, X₂, c₁, c₂, h₁, h₂, f, hf⟩⟩ := hg'
    refine colimitsOfShape_le _ (colimitsOfShape.mk' (X₁ ⋙ F) (X₂ ⋙ F) _ _
      (isColimitOfPreserves _ h₁) (isColimitOfPreserves _ h₂)
      (Functor.whiskerRight f _) (fun j ↦ h _ (hf j)) _ fun j ↦ ?_)
    simp only [Functor.mapCocone_ι_app, Functor.whiskerRight_app, ← Functor.map_comp,
      IsColimit.fac, NatTrans.comp_app]
  intro X Y g hg
  have : PreservesWellOrderContinuousOfShape I.smallObjectκ.ord.ToType F :=
    ⟨fun _ _ ↦ inferInstance⟩
  obtain ⟨hg⟩ := transfiniteCompositionsOfShape_monotone _ hp _ hg
  exact transfiniteCompositionsOfShape_le T.llp _ _ hg.map.mem

end CategoryTheory.MorphismProperty
