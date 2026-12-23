import Canon.Bridge.Proofs.InfinityCat.LinearTransform.LeftTensored
import Canon.Lemmas.InfinityCat.JoinFamiliesMonoidal
import Canon.Lemmas.InfinityCat.LinearTransform.EdgeFamilies
import Canon.Lemmas.InfinityCat.ModuleUnit.FibreTransformations
import Canon.Lemmas.InfinityCat.Monadicity.Transfer
import Canon.Lemmas.InfinityCat.PresentableTensor.InternalHom
import Canon.Lemmas.InfinityCat.Proofs.CocontinuousTransfer
import Canon.Lemmas.InfinityCat.TrivialFibrationSpan
import Canon.Lemmas.Quasicategory.NerveArrows

/-!
# Exterior products are balanced and preserve colimits in each variable

When the two monoidal functors preserve colimits and the tensor product of the target preserves
them in each variable, an exterior product is balanced and cocontinuous in each variable.
-/

universe w u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet hiding core coreMap coreMap_comp coreMap_id kanComplex_core rlp_coreMap

namespace SatakeTheory.RankOne.InfinityCat

open _root_.InfinityCat

namespace PreservesColimitsInEachVariable

/-- Precomposing each variable with functors that preserve small colimits keeps colimits in each
variable. -/
theorem tensorHom_comp {X Y X' Y' Z : SSet.{u}} {G : X' ⊗ Y' ⟶ Z}
    (hG : PreservesColimitsInEachVariable.{w} G) {a : X ⟶ X'} {b : Y ⟶ Y'}
    (ha : SSet.PreservesSmallColimits.{w} a) (hb : SSet.PreservesSmallColimits.{w} b) :
    PreservesColimitsInEachVariable.{w} ((a ⊗ₘ b) ≫ G) := by
  refine ⟨fun y => ?_, fun x => ?_⟩
  · have e : lift (𝟙 X) (SSet.const y) ≫ (a ⊗ₘ b) ≫ G =
        a ≫ lift (𝟙 X') (SSet.const (b.app _ y)) ≫ G := by
      rw [lift_map_assoc, ← Category.assoc a, comp_lift, Category.id_comp, Category.comp_id,
        const_comp, comp_const]
    exact e ▸ PresentableObj.preservesSmallColimits_comp ha (hG.1 _)
  · have e : lift (SSet.const x) (𝟙 Y) ≫ (a ⊗ₘ b) ≫ G =
        b ≫ lift (SSet.const (a.app _ x)) (𝟙 Y') ≫ G := by
      rw [lift_map_assoc, ← Category.assoc b, comp_lift, Category.id_comp, Category.comp_id,
        const_comp, comp_const]
    exact e ▸ PresentableObj.preservesSmallColimits_comp hb (hG.2 _)

end PreservesColimitsInEachVariable

end SatakeTheory.RankOne.InfinityCat
