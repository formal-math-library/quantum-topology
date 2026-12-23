import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.EndsLift
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.SegalLift
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Spine.GlueStrings
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.TupleHom
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.VerticesLift

/-!
# The diagram of strings satisfies the conditions in the first direction

Over no point there is one diagram, isomorphisms and equivalences at the ends of an edge lift,
diagrams and their strings glue along a vertex, and families on single points come from diagrams on
all points.

Original citation: Segal, Categories and cohomology theories.
See more: Douglas, Schommer-Pries, Snyder, Dualizable tensor categories, Section 2.2; Mandell, An
inverse K-theory functor, arXiv:1002.3622, Construction 3.1 with Variant 3.4 (after Segal, 1974).
-/

namespace Canon

variable {k : Type} [Field k]

/-- The diagram of strings of the Morita 3-category satisfies the conditions in the first
direction and over finite pointed sets as soon as families of diagrams on single points come from
diagrams on all of them. -/
theorem moritaStrings.isSegalDiagram_of_exists_tuple
    (h : ∀ {m a : ℕ} (x : Fin m → (moritaStrings k).cat 1 a 0),
      ∃ z : (moritaStrings k).cat m a 0,
        ∀ i, Nonempty (((moritaStrings k).restrPoint i a 0).obj z ≅ x i)) :
    (moritaStrings k).IsSegalDiagram where
  nonempty_iso_zero := moritaCondition.nonempty_iso_zero
  exists_lift := moritaCondition.exists_lift_ends
  exists_lift_vertices := moritaStrings.exists_lift_vertices
  exists_lift_invertible := moritaStrings.exists_lift_invertible
  exists_glue := moritaStrings_exists_glue
  glue_hom_ext := moritaStrings_glue_hom_ext
  exists_glue_hom := moritaStrings_exists_glue_hom
  exists_glue_edge := moritaStrings_exists_glue_edge
  exists_tuple := h
  tuple_hom_bijective := moritaCondition.tuple_hom_bijective
  exists_tuple_edge := moritaCondition.exists_tuple_edge

end Canon
