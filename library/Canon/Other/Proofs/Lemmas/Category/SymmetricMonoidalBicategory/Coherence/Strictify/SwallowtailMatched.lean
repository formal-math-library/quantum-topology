import Canon.Other.Proofs.Category.SymmetricMonoidalBicategory.Zigzag
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Strictify.MatchedClasses

/-!
# The swallowtail cell is matched

The cell comparing the two zigzags behind a coevaluation is pasted from structure cells other than
those of the braidings, so among classes of paragraphs it is matched in every congruence in which
sentences slide.

## Main results

* `SymmetricMonoidalComputad.LayerReading.isMatchedClass_zigzagCoevIso`.
-/

namespace Canon.SymmetricMonoidalComputad.LayerReading

open CategoryTheory Bicategory CategoryTheory.Prod SymmetricMonoidalBicategoryData
open SymmetricMonoidalPresentation

universe w v u t g

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]
  {Q : SymmetricMonoidalPresentation.{t}} {I : Q.Model B}
  {G : List Q.Obj → List Q.Obj → Type g}
  {layerHom : ∀ {L L' : List Q.Obj}, G L L' → (nest I.obj L ⟶ nest I.obj L')}
  {R : LayerReading I.obj I.hom G layerHom}
  {P : ∀ {L L' : List Q.Obj} {p q : Layers G L L'},
    (p.eval I.obj layerHom ≅ q.eval I.obj layerHom) → Prop}
  [hR : R.IsSlidingReading P] {a b : ModelWords I}

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 2000000 in
set_option synthInstance.maxSize 4000 in
/-- The coevaluation followed by either zigzag is rewritten to the common value by matched
cells. -/
theorem isMatchedClass_zigzagCoevIso (e : tensorObj a b ⟶ unit) (c : unit ⟶ tensorObj b a) :
    R.IsMatchedClass P (zigzagCoevIso e c).hom := by
  simp only [zigzagCoevIso, comp₅TensorLeft, rightUnitorUnitIso, unitorsInverseIso,
    cancelEquivalence, tensorLeftUnitorIso, comp₅TensorRight, leftUnitorInvTensor,
    rightUnitorInvTensor, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv, bicategoricalIsoComp,
    BicategoricalCoherence.iso, Iso.refl_hom, Iso.refl_inv]
  infer_instance

end Canon.SymmetricMonoidalComputad.LayerReading
