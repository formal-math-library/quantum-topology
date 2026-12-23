/-
The classes of oriented edges of a gluing are the official oriented edges.
-/
import Canon.Lemmas.NormalSurface.Gluing.EdgeClasses
import Canon.Published2.OrientedEdge

/-!
# The classes of oriented edges of a gluing

The proofs form the oriented edges of a triangulation given by glued tetrahedra as the classes of
pairs of corners with two different ends, `TetrahedralGluing.EdgeClass`.  These classes are the
official oriented edges `Published2.OrientedEdge`, with the same edge formed by an edge of a
tetrahedron and the same opposite orientation.

## Main definitions

* `Published3.Links.OrientedEdge.edgeClassEquiv`.

## Main results

* `Published3.Links.OrientedEdge.edgeClassEquiv_edgeClass`: the class of an edge of a tetrahedron.
* `Published3.Links.OrientedEdge.edgeClassEquiv_reverseClass`: the opposite orientation.
-/

open TetrahedralGluing

namespace Published3.Links.OrientedEdge

variable {τ : Type} (g : TetrahedralGluing τ)

/-- The class of pairs of corners of an official oriented edge. -/
def toEdgeClass : Published2.OrientedEdge g → g.EdgeClass :=
  Quot.lift g.edgeClass fun _ _ ⟨a, hi, hj, ht, hb, hc⟩ =>
    Subtype.ext (Quot.sound ⟨a, hi, hj, Prod.ext ht (Prod.ext hb hc)⟩)

/-- The official oriented edge of a pair of corners, if its ends are different. -/
def ofEndPair : g.EndPair → Option (Published2.OrientedEdge g) :=
  Quot.lift (fun x => if h : x.2.1 ≠ x.2.2 then some (.of g x.1 h) else none)
    fun x y ⟨a, hi, hj, h⟩ => by
      subst h
      by_cases he : x.2.1 = x.2.2
      · simp [he]
      · have he' := (g.vertexMap (x.1, a)).injective.ne he
        simp only [ne_eq, he, he', not_false_eq_true, dite_true, Option.some.injEq]
        exact Quot.sound ⟨a, hi, hj, rfl, rfl, rfl⟩

/-- The two maps are inverse to each other. -/
theorem ofEndPair_toEdgeClass (e : Published2.OrientedEdge g) :
    ofEndPair g (toEdgeClass g e).1 = some e := by
  obtain ⟨⟨x, h⟩, rfl⟩ := Quot.exists_rep e
  exact dif_pos h

/-- **The classes of oriented edges are the official oriented edges.** -/
noncomputable def edgeClassEquiv : g.EdgeClass ≃ Published2.OrientedEdge g :=
  (Equiv.ofBijective (toEdgeClass g) ⟨fun e e' h => Option.some_injective _ <| by
      rw [← ofEndPair_toEdgeClass, ← ofEndPair_toEdgeClass, h],
    fun C => by
      obtain ⟨o, rfl⟩ := g.exists_edgeClass C
      exact ⟨.of g o.1.1 o.2, rfl⟩⟩).symm

/-- **The class of an edge of a tetrahedron** is the official oriented edge that it forms. -/
theorem edgeClassEquiv_edgeClass (o : TetrahedralGluing.OrientedEdge τ) :
    edgeClassEquiv g (g.edgeClass o) = Published2.OrientedEdge.of g o.1.1 o.2 :=
  (Equiv.symm_apply_eq _).2 rfl

/-- **The reversed class** is the official opposite orientation. -/
theorem edgeClassEquiv_reverseClass (C : g.EdgeClass) :
    edgeClassEquiv g (g.reverseClass C) = (edgeClassEquiv g C).reverse := by
  obtain ⟨o, rfl⟩ := g.exists_edgeClass C
  rw [reverseClass_edgeClass, edgeClassEquiv_edgeClass, edgeClassEquiv_edgeClass]
  rfl

end Published3.Links.OrientedEdge
