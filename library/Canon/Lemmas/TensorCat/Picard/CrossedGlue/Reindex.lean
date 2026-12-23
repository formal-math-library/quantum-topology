/-
Braided crossed extensions graded through an isomorphism of groups.
-/
import Canon.Lemmas.TensorCat.GCentre.FusionAnchor
import Canon.Lemmas.TensorCat.GradedExtension.Reindex
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.CentralExtension
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.CrossedToGraded

/-!
# Braided crossed extensions graded through an isomorphism of groups

* `TensorCat.GradedExtension.CentralStructure.reindex`: a central structure does not depend on the
  names of the degrees.
* `TensorCat.BraidedGCrossedExtension.reindex`: a braided crossed extension as one by an isomorphic
  group, with the same category.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory

universe w t t'

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} [BraidedCategory C.carrier]
  {H : Type t} [Group H] {G : Type t'} [Group G]

/-- A central structure of an extension as one of the extension by an isomorphic group. -/
def GradedExtension.CentralStructure.reindex {E : GradedExtension C H} (κ : E.CentralStructure)
    (e : H ≃* G) : (E.reindex e).CentralStructure where
  σ X :=
    { β := fun U hU => (κ.σ X).β U (E.grading.reindex_component_one e ▸ hU)
      monoidal := fun U V _ _ _ => (κ.σ X).monoidal U V _ _ _
      naturality := fun _ _ f => (κ.σ X).naturality _ _ f }
  naturality f U _ := κ.naturality f U _
  tensor X Y U _ := κ.tensor X Y U _
  braiding a b := κ.braiding a b

/-- A braided crossed extension as one by an isomorphic group, with the same category. -/
def BraidedGCrossedExtension.reindex [IsAlgClosed k] (X : BraidedGCrossedExtension k H C.carrier)
    (e : H ≃* G) : BraidedGCrossedExtension k G C.carrier :=
  let E := X.gradedExtension.reindex e
  haveI := E.isFusion
  haveI : IsIdempotentComplete E.total.carrier := IsFusion.isIdempotentComplete k
  (X.centralStructure.reindex e).crossedExtension
    (Grading.nonempty_anchor_of_isFaithful k E.grading E.isFaithful).some

end TensorCat

end
