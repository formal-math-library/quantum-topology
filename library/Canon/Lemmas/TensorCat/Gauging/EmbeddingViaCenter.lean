/-
The embedding of the representations of a group, read through the Drinfeld centre.
-/
import Canon.Lemmas.TensorCat.Gauging.CentralOfBraided
import Canon.TensorCat.Gauging.ContainingRep

/-!
# Embeddings of representations through the Drinfeld centre

A braided fusion category `Y` containing the representations of a group has a central functor
from these representations.  The functor to `Y` under it is the embedding, with the same monoidal
structure up to composition with identities.  So `Y` does not change when its embedding is
replaced by that functor.

## Main results

* `TensorCat.Gauging.viaCenter Y`: `Y` with its embedding taken through the Drinfeld centre.
* `TensorCat.Gauging.viaCenter_eq`: it is `Y`.
-/

noncomputable section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

universe w v u

namespace TensorCat.Gauging

variable {k : Type w} [Field k] {G : Type w} [Group G]

/-- The functor to `D` under the central functor of `ι`, as a braided functor. -/
@[instance_reducible]
def braidedViaCenter {D : Type u} [Category.{v} D] [MonoidalCategory D] [BraidedCategory D]
    (ι : Rep.FinDim k G ⥤ D) [ι.Braided] :
    ((centralFunctorOfBraided ι).toFunctor ⋙ Center.forget D).Braided where
  toMonoidal := inferInstance
  braided := centralFunctorOfBraided_braided ι

/-- The functor to `D` under the central functor of `ι` is `ι`, as a braided functor. -/
theorem braidedViaCenter_eq {D : Type u} [Category.{v} D] [MonoidalCategory D] [BraidedCategory D]
    (ι : Rep.FinDim k G ⥤ D) [h : ι.Braided] : braidedViaCenter ι = h := by
  refine Functor.Braided.ext (centralFunctorOfBraided_ε ι)
    (funext fun V => funext fun W => centralFunctorOfBraided_μ ι V W) ?_
    (funext fun V => funext fun W => ?_)
  · change (η ι ≫ 𝟙 (𝟙_ D)) ≫ 𝟙 (𝟙_ D) = η ι
    simp
  · change (δ ι V W ≫ 𝟙 (ι.obj V ⊗ ι.obj W)) ≫ 𝟙 (ι.obj V ⊗ ι.obj W) = δ ι V W
    simp

/-- A braided fusion category containing the representations of `G`, with the embedding taken
through its Drinfeld centre. -/
def viaCenter (Y : BraidedFusionContainingRep.{w, v, u} k G) :
    BraidedFusionContainingRep.{w, v, u} k G where
  carrier := Y.carrier
  embedding := (centralFunctorOfBraided Y.embedding).toFunctor ⋙ Center.forget Y.carrier
  embeddingBraided := braidedViaCenter Y.embedding
  embedding_isTensorFunctor := Y.embedding_isTensorFunctor
  embedding_full := Y.embedding_full
  embedding_faithful := Y.embedding_faithful

/-- Taking the embedding through the Drinfeld centre changes nothing. -/
theorem viaCenter_eq (Y : BraidedFusionContainingRep.{w, v, u} k G) : viaCenter Y = Y := by
  obtain @⟨D, _, _, _, _, _, _, ι, hb, h1, h2, h3⟩ := Y
  exact congrArg (fun b => @BraidedFusionContainingRep.mk k _ G _ D _ _ _ _ _ _ ι b h1 h2 h3)
    (braidedViaCenter_eq ι)

end TensorCat.Gauging

end
