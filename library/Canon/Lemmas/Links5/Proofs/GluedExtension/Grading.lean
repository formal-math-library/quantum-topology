/-
The grading of the glued extension is the one of the proofs.
-/
import Canon.Lemmas.Links5.Proofs.GluedExtension.Inclusion
import Canon.Published5.GluedGrading

/-!
# The grading of the glued extension

* `Links5.grading_component_iff`: the homogeneous objects are the same.
* `Links5.toExtension`: the equivalence of the glued extension with the extension of the proofs. It
  keeps the degrees (`Links5.isEquivalence_toExtension`) and the embedding of `C`
  (`Links5.extensionIso`).
-/

noncomputable section

open CategoryTheory MonoidalCategory TensorCat Published5

namespace Links5

universe w

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} {G : Type w} [Group G]
  (D : ExtensionData C G) [Finite G]

/-- **The gradings are the same.** -/
theorem grading_component_iff (g : G) (X : D.Glued) :
    D.gluingData.grading.component g (D.toGluing.obj X) ↔ D.grading.component g X :=
  forall_congr' fun _ => imp_congr_left ne_comm

variable (hC : IsFusion k C.carrier)

/-- The glued extension as the extension of the proofs. -/
def toExtension : D.Glued ⥤ (D.gluingData.extension hC).total.carrier :=
  D.toGluing

instance monoidal_toExtension : (toExtension D hC).Monoidal :=
  D.monoidal_toGluing

/-- The embeddings of `C` are the same. -/
def extensionIso : D.inclusion ⋙ toExtension D hC ≅ (D.gluingData.extension hC).incl :=
  (inclusionIso D).symm

instance isMonoidal_extensionIso : NatTrans.IsMonoidal (extensionIso D hC).hom :=
  have := isMonoidal_inclusionIso D
  have h : NatTrans.IsMonoidal (inclusionIso D).inv := inferInstance
  { unit := h.unit.trans (Category.id_comp _).symm
    tensor := fun c d => (h.tensor c d).trans (congrArg _ (Category.id_comp _).symm) }

/-- **The glued extension is the one of the proofs**: a tensor equivalence keeps the degrees and the
embedding of `C`. -/
theorem isEquivalence_toExtension : IsTensorFunctor k (toExtension D hC) ∧
    (toExtension D hC).IsEquivalence ∧ ∀ g X, D.grading.component g X →
      (D.gluingData.extension hC).grading.component g ((toExtension D hC).obj X) :=
  ⟨D.isTensorFunctor_toGluing, D.isEquivalence_toGluing, fun g X => (grading_component_iff D g X).2⟩

end Links5
