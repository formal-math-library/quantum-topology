import Canon.Lemmas.SatakeTheory.Existence.Gluing.CompletePoints
import Canon.Lemmas.SatakeTheory.Existence.SpectralSpace.Classes
import Canon.Lemmas.SatakeTheory.OneLabel.Incidence

/-!
# Tuples over complete algebras

## Main definitions

* `SatakeTheory.IsCompleteTuple`: tuples whose algebra is complete along the locus where their labels
  agree along a partition.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite DerivedGeometry ClassicalLanglands
  LanglandsStatement LanglandsSpectral

namespace SatakeTheory

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))

/-- A tuple is *complete* when its algebra is complete along the locus where its labels agree along
a partition off which they do not meet. -/
def IsCompleteTuple (s : (operationTuples X).left _⦋0⦌) : Prop :=
  ∃ C : Setoid (TupleLabel X (OneLabel.tupleAt X s)),
    (∀ i j, ¬ C i j → ¬ LabelsMeet X (OneLabel.tupleAt X s) i j) ∧
      IsCompleteAt (operationTuples.toAlgebras X) s fun _ g => ∀ i j, C i j →
        testHom (nerve.homEquiv (g.map (tupleChains X))).1.2 ≫ (OneLabel.tupleAt X s).2.down.1 i =
          testHom (nerve.homEquiv (g.map (tupleChains X))).1.2 ≫ (OneLabel.tupleAt X s).2.down.1 j

end SatakeTheory
