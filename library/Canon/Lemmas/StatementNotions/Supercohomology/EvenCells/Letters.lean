import Canon.Lemmas.ComplementaryLemmas.SuperFusion.SmallModels
import Canon.Lemmas.FurtherNotions.PositiveDelooping
import Canon.Lemmas.StatementNotions.Supercohomology.EvenCells.AtVertex
import Canon.Lemmas.StatementNotions.Supercohomology.EvenCells.Frames

/-!
# The universal context with names

The words in small super vector spaces form a context on one object.  Names for the super vector
spaces at a vertex of a context, if these are all the endomorphisms of the unit, are the same as a
morphism from the words.

## Main definitions

* `StatementNotions.superWords k`: the context of words.
* `StatementNotions.letters k`: its names, the words of one letter.

## Main results

* `StatementNotions.existsUnique_frame`: the universal property.
-/

universe u

open CategoryTheory Bicategory HigherFusion TensorCat

namespace StatementNotions

open FurtherProofs FurtherProofs.MultifusionClassification Cells GrayWords
open ComplementaryLemmas.SuperFusion (smallSuper smallEquivalence)
open ShortProofs.HigherFusion.WittVertices (positiveContext single)

variable (k : Type u) [Field k]

instance : (smallSuper k).embedding.IsEquivalence :=
  inferInstanceAs (smallEquivalence (SuperVec k).1).functor.IsEquivalence

/-- The context of words in small super vector spaces. -/
noncomputable def superWords : CentralCat.{u, u} k (Fin 1) (SuperVec k).1 :=
  (positiveContext (smallSuper k)).1

/-- Small super vector spaces as super vector spaces. -/
noncomputable def smallObj (a : (smallSuper k).carrier) : (SuperVec k).1 :=
  (smallSuper k).embedding.inv.obj a

/-- The words of one letter. -/
noncomputable def letters : VertexNames (superWords k) 0 (smallObj k) where
  name a := (single (smallSuper k).carrier).obj a
  iso a := (single (smallSuper k).carrier).mapIso
    ((smallSuper k).embedding.asEquivalence.counitIso.app a)

variable {k} {ι : Type} (X : CentralCat.{u, u} k ι (SuperVec k).1) (t : ι)

/-- **Names are morphisms from words.** -/
theorem existsUnique_frame (N : VertexNames X t (smallObj k)) :
    ∃! φ : superWords k ⟶ X.reindex (fun _ : Fin 1 => t),
      (letters k).map φ = N.reindex (fun _ => t) 0 :=
  existsUnique_map_letterNames (A := smallSuper k) (N.reindex (fun _ => t) 0)

end StatementNotions
