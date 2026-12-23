import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Generators.Coherence
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.SerreZigzag

/-!
# Comparisons of zigzags in a presented bicategory

The flip of a zigzag and the comparison of the Serre automorphism with a zigzag are pastings of
coherence cells, so they commute with squares at all sentences.
-/

universe w v u u'

namespace Canon.SymmetricMonoidalPresentation.Free.Components.IsSquareCompatible

open CategoryTheory Bicategory SymmetricMonoidalBicategoryData SymmetricMonoidalComputad

variable {P : SymmetricMonoidalPresentation.{u}} {C : Type u'} [Bicategory.{w, v} C]
  [SymmetricMonoidalBicategory C] {H K : SymmetricMonoidalHomomorphism P.Free C}
  {D : Components H.toSymmetricMonoidalHomomorphismData K.toSymmetricMonoidalHomomorphismData}
  {σ : ∀ {x y : Word P.Obj} (f : P.Hom x y), D.SquareAt (ofHom f)}

set_option maxHeartbeats 1000000 in
-- The pasting is long.
set_option synthInstance.maxHeartbeats 400000 in
-- Compatibility of the pasting is found by instance search.
set_option synthInstance.maxSize 4000 in
/-- The comparison of the Serre automorphism with the zigzag is compatible. -/
instance serreZigzag_cell {x : P.Free} (d : SerreData x) :
    D.IsSquareCompatible σ (serreZigzagIso d).hom := by
  dsimp only [serreZigzagIso, blockBraiding, blockExchangeSquare, braidingLeftUnitor,
    braidingUnitIso, tensorSwap, untensorUnit, cancelEquivalence, bicategoricalIsoComp]
  simp only [BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.assoc_iso,
    BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso]
  repeat' first
    | infer_instance
    | refine @IsSquareCompatible.trans _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_
    | refine @IsSquareCompatible.whiskerLeft_iso _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_

set_option maxHeartbeats 1000000 in
-- The pasting is long.
set_option synthInstance.maxHeartbeats 400000 in
-- Compatibility of the pasting is found by instance search.
set_option synthInstance.maxSize 4000 in
/-- The flip of a zigzag is compatible. -/
instance zigzagFlip_cell {a b : P.Free} (e : tensorObj a b ⟶ unit)
    (c : unit ⟶ tensorObj b a) : D.IsSquareCompatible σ (zigzagFlip e c).hom := by
  dsimp only [zigzagFlip, compTensorRight, compTensorLeft,
    braidingUnitIso, tensorSwap, untensorUnit, cancelEquivalence, bicategoricalIsoComp]
  simp only [BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.assoc_iso,
    BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso,
    BicategoricalCoherence.right_iso, BicategoricalCoherence.right'_iso]
  infer_instance

set_option maxHeartbeats 4000000 in
-- The pasting is long.
set_option synthInstance.maxHeartbeats 400000 in
-- Compatibility of the pasting is found by instance search.
set_option synthInstance.maxSize 4000 in
/-- The comparison of the two zigzags followed by the evaluation is compatible. -/
instance zigzagEvIso_cell {a b : P.Free} (e : tensorObj a b ⟶ unit)
    (c : unit ⟶ tensorObj b a) : D.IsSquareCompatible σ (zigzagEvIso e c).hom := by
  dsimp only [zigzagEvIso, comp₅TensorRight, comp₅TensorLeft,
    associatorNatFirst, associatorNatSecond, associatorInvNatThird, associatorInvNat,
    pentagonatorMixed, tensorLeftUnitorInv, tensorRightUnitorInv, rightUnitorUnitIso,
    unitorsInverseIso, tensorLeftUnitorIso, cancelEquivalence, interchange, bicategoricalIsoComp]
  simp only [BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.assoc_iso,
    BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso,
    BicategoricalCoherence.left'_iso, BicategoricalCoherence.right_iso]
  infer_instance

end Canon.SymmetricMonoidalPresentation.Free.Components.IsSquareCompatible
