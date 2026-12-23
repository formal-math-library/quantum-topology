import Canon.Lemmas.HigherFusion.FusionTwo.Resolution.StrictNerve
import Canon.Lemmas.Supplements.IdentificationSpace.PathNerve
import Canon.Lemmas.Supplements.IdentificationSpace.Resolution
import Canon.Lemmas.Supplements.IdentificationSpace.SquareHom

/-!
# Path objects and resolutions of identified multifusion 2-categories

The equivalences in identified multifusion 2-categories are path objects, and their standard
resolutions are resolutions for these.  So the homotopy coherent simplices of identified multifusion
2-categories form a space that is equivalent to the classifying space of the compatible monoidal
equivalences.

## Main definitions

* `Supplements.IdentificationSpace.multifusionData π`

## Main results

* `Supplements.IdentificationSpace.areEquivalent_identificationSpace`
-/

universe w u v₁ u₁ v₂ u₂

open CategoryTheory HigherFusion TensorCat

namespace Supplements.IdentificationSpace

open FurtherNotions.PathGray FurtherProofs.MultifusionClassification

section

variable {k : Type w} [Field k] {E : Type u₁} [Category.{v₁} E] [Preadditive E] [Linear k E]
  [MonoidalCategory E] [BraidedCategory E] {F : Type u₂} [Category.{v₂} F] [Preadditive F]
  [Linear k F] [MonoidalCategory F] [BraidedCategory F] (π : E ⥤ F) [π.Braided]

/-- Path objects and standard resolutions of identified multifusion 2-categories. -/
noncomputable def multifusionData : PathData (StrictIdentified.{w, u} (k := k) π) where
  P := pathFunctor π
  src := pathObjectSource
  tgt := pathObjectTarget
  const := pathObjectConstant
  map_src := pathObjectMap_source
  map_tgt := pathObjectMap_target
  const_map := pathObjectConstant_map
  const_src := pathObjectConstant_source
  const_tgt := pathObjectConstant_target
  Q := IdentifiedMultifusion.toStrict.obj
  ε := IdentifiedMultifusion.counitHom
  exists_lift := IsCofibrant.exists_lift (isCofibrant_resolution _) (isCovering_counit _)
  exists_lift_path := IsCofibrant.exists_lift_path (isCofibrant_resolution _) (isCovering_counit _)
  existsUnique_lift_square := existsUnique_square

end

variable {k : Type u} [Field k] {E F : Type (u + 1)} [Category.{u} E] [Preadditive E] [Linear k E]
  [MonoidalCategory E] [BraidedCategory E] [Category.{u} F] [Preadditive F] [Linear k F]
  [MonoidalCategory F] [BraidedCategory F] (π : E ⥤ F) [π.Braided]

/-- **The space of identified multifusion 2-categories** is equivalent to that of the homotopy
coherent simplices, whose triangles are filled by equivalences between compatible monoidal
equivalences, and whose tetrahedra are filled by equivalences between such. -/
theorem areEquivalent_identificationSpace :
    AreEquivalent (pathSimplices (@multifusionData.{u, u} k _ E _ _ _ _ _ F _ _ _ _ _ π _)).toSSet
      (@identificationSpace.{u, u} k _ E _ _ _ _ _ F _ _ _ _ _ π _) :=
  areEquivalent_pathSimplices.trans
    (.of_map (IdentifiedMultifusion.isWeakEquivalence_nerveMap_toIdentified k π))

end Supplements.IdentificationSpace
