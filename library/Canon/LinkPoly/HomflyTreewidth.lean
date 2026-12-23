import Canon.Complexity.Encoding
import Canon.Diagram.RecordCode
import Canon.Graph.Treewidth
import Canon.LinkPoly.HomflyPolynomial

/-!
# Computing the HOMFLY-PT polynomial, parameterised by treewidth

The problem of computing the HOMFLY-PT polynomial of an oriented link diagram, with the treewidth
of the graph of the diagram as its parameter.  The graph of a diagram has the crossings as its
vertices and the arcs between crossings as its edges.  The diagram is given by the word of its
planar-diagram code, `Diagram.PD.recordCode`.

* `Diagram.PD.arcGraph`: the graph of a diagram.
* `LinkPoly.homflyTreewidthProblem`: the problem, as the set of the triples of an input word,
  its parameter and its required output word.
-/

namespace Diagram

namespace PD

/-- The graph of a link diagram: the multigraph whose vertices are the crossings of the diagram
and whose edges are its arcs between crossings.  An arc is the pair of its two ends, the darts
`d` and `D.edge d`, and it joins the crossings at which these two darts lie.  An arc from a
crossing back to itself is a loop of the graph, and several arcs between two crossings are
parallel edges.  Components without crossings contribute nothing. -/
def arcGraph (D : PD) : Graph D.Crossing (Sym2 D.Dart) where
  vertexSet := Set.univ
  edgeSet := Set.range fun d => s(d, D.edge d)
  IsLink e x y := ∃ d, e = s(d, D.edge d) ∧ s(x, y) = s(d.1, (D.edge d).1)
  isLink_symm := by
    intro e _
    exact ⟨fun x y ⟨d, he, h⟩ => ⟨d, he, Sym2.eq_swap.trans h⟩⟩
  eq_or_eq_of_isLink_of_isLink := by
    rintro e x y v w ⟨d, he, h⟩ ⟨d', he', h'⟩
    have hd : s(d.1, (D.edge d).1) = s(d'.1, (D.edge d').1) := by
      rcases Sym2.eq_iff.1 (he.symm.trans he') with ⟨h1, -⟩ | ⟨h1, h2⟩
      · rw [h1]
      · rw [← h2, D.edge_edge]
        exact Sym2.eq_swap
    rcases Sym2.eq_iff.1 (h.trans (hd.trans h'.symm)) with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact Or.inl h1
    · exact Or.inr h1
  edge_mem_iff_exists_isLink := by
    intro e
    constructor
    · rintro ⟨d, rfl⟩
      exact ⟨d.1, (D.edge d).1, d, rfl, rfl⟩
    · rintro ⟨x, y, d, he, -⟩
      exact ⟨d, he.symm⟩
  left_mem_of_isLink := fun _ _ _ _ => Set.mem_univ _

end PD

end Diagram

namespace LinkPoly

open Computability

/-- The problem of computing the HOMFLY-PT polynomial of an oriented link diagram, parameterised
by treewidth.  It is given as the set of all triples of an input word, the parameter of the
input and the output word required for it.  An instance is an oriented link diagram `D`, written
as the word `Diagram.PD.recordCode` of its planar-diagram code: the number of crossings, the
record of each crossing (its four edge labels and its sign), and the components without
crossings.  Its parameter is the treewidth `Graph.treewidth` of the graph of the diagram, whose
vertices are the crossings of `D` and whose edges are the arcs of `D` between crossings.  The
required output is the HOMFLY-PT polynomial `LinkPoly.homflyPT` of the link that `D` represents,
a Laurent polynomial in two variables with integer coefficients, written as the word
`Complexity.monomialCode`: the list of its nonzero monomials, each with its two exponents and
its integer coefficient.  Two diagrams with the same word differ by a renumbering of the ends at
their crossings and in the directions of the components without crossings, so they have the same
parameter and the same output.  A word that writes no oriented diagram is no instance, and occurs
in no triple.

See more: burton-homfly-pt-fpt p.7
See more: burton-homfly-pt-fpt p.6
See more: burton-homfly-pt-fpt p.3
See more: burton-homfly-pt-fpt p.7
Convention: the set of the triples (input word, parameter, output word); the code of a diagram names its edges as Diagram.PD.recordCode does; the variables are the source's a, z (Kauffman's), with a P(L₊) - a⁻¹ P(L₋) = z P(L₀), so l = a⁻¹, m = z give l⁻¹ P(L₊) - l P(L₋) = m P(L₀); the parameter is an integer, -1 without crossings; the empty diagram has the polynomial 1. -/
noncomputable def homflyTreewidthProblem : Set (List Γ' × ℤ × List Γ') :=
  Set.range fun x : Σ D : Diagram.PD, D.Orientation =>
    (x.1.recordCode x.2, x.1.arcGraph.treewidth, Complexity.monomialCode (homflyPT x.1 x.2))

end LinkPoly
