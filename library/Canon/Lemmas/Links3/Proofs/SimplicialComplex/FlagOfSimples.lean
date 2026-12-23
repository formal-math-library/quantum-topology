import Canon.Lemmas.GarsideBaxter.Polyhedron.DeleteVertex
import Canon.Lemmas.GarsideBaxter.Polyhedron.Flag
import Canon.Published3.SimplicialComplex.Deletion
import Canon.Published3.SimplicialComplex.FlagComplex
import Mathlib.Combinatorics.SimpleGraph.Cayley

/-!
# Deletions and the flag complex of the simple elements

The proof that a Garside group has a finite classifying space deletes vertices from simplicial
complexes and fills the cliques of group elements that differ by simple elements. The first is the
official deletion, and the second is the official flag complex of the Cayley graph for the simple
elements.

## Main results

* `Published3.Links.FlagOfSimples.deletion_eq`: the deletions agree.
* `Published3.Links.FlagOfSimples.flag_eq`: the flag complexes agree.
-/

namespace Published3.Links.FlagOfSimples

open GarsideBaxter

/-- **The deletion of a vertex** is the official one. -/
theorem deletion_eq {V : Type*} (K : PreAbstractSimplicialComplex V) (v : V) :
    Polyhedron.deletion K v = SimplicialComplex.deletion K v :=
  rfl

/-- **The flag complex of a set of simple elements** that contains `1` is the official flag complex
of the Cayley graph of the group for this set. -/
theorem flag_eq {G : Type*} [Group G] {I : Set G} (h1 : 1 ∈ I) :
    Polyhedron.flag I =
      (SimplicialComplex.flagComplex (.mulCayley I)).toPreAbstractSimplicialComplex := by
  ext σ
  refine and_congr_right fun _ => ⟨fun h a ha b hb hab => ?_, fun h a ha b hb => ?_⟩
  · exact (SimpleGraph.mulCayley_adj ..).2 ⟨hab, h a ha b hb⟩
  · rcases eq_or_ne a b with rfl | hab
    · simpa using h1
    · exact ((SimpleGraph.mulCayley_adj ..).1 (h ha hb hab)).2

end Published3.Links.FlagOfSimples
