import Canon.Other.Proofs.CharacterVariety.FockGoncharov.PositivePoints
import Canon.Other.Proofs.Skein.ChekhovFock.Seed
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Positive atlases of the Fock–Goncharov moduli spaces

A positive space is handled through the common positive real points of its charts, on which
rational functions are determined by their values. This file defines good Laurent polynomials,
good positive Laurent polynomials and their extremal elements for any family of charts, and the
atlases (sets of coordinate systems) of `A_{SL₂,S}` and
`X_{PSL₂,S}` of a surface with holes given by an ideal triangulation:
the Ptolemy and shear exchanges along diagonal exchanges. It also gives the change of decoration
at holes, by which charts of `A_{SL₂,S}` may be translated.

## Main definitions

* `Canon.goodLaurentPolynomials`, `Canon.goodPositiveLaurentPolynomials`,
  `Canon.extremalElements`;
* `Canon.TriangleGluing.flipA`, `Canon.TriangleGluing.flipX`,
  `Canon.TriangleGluing.horocycleLength`, `Canon.TriangleGluing.decorationAction`;
* `Canon.TriangleGluing.aCharts`, `Canon.TriangleGluing.xCharts`.
-/

noncomputable section

namespace Canon

section PositiveSpace

variable {P E : Type*}

/-- The coordinate functions of a chart and their inverses. -/
def chartGenerators (c : P → PositivePoints E) : Set (P → ℝ) :=
  {f | ∃ e, f = (fun p => (c p).1 e) ∨ f = fun p => ((c p).1 e)⁻¹}

/-- The good Laurent polynomials of a family of charts on a space of positive points: the
functions that are, in every chart, a Laurent polynomial with integer coefficients in the
coordinates of the chart.


-/
def goodLaurentPolynomials (C : Set (P → PositivePoints E)) : Subring (P → ℝ) :=
  ⨅ c ∈ C, Subring.closure (chartGenerators c)

/-- The semiring of good positive Laurent polynomials of a family of charts: the functions that
are, in every chart, a sum of Laurent monomials in its coordinates with natural coefficients.


-/
def goodPositiveLaurentPolynomials (C : Set (P → PositivePoints E)) : Subsemiring (P → ℝ) :=
  ⨅ c ∈ C, Subsemiring.closure (chartGenerators c)

/-- The extremal elements of a semiring inside a ring: its non-zero elements that are not the sum
of two non-zero elements of it.


-/
def extremalElements {R : Type*} [Semiring R] (M : Subsemiring R) : Set R :=
  {F | F ∈ M ∧ F ≠ 0 ∧ ∀ a ∈ M, ∀ b ∈ M, F = a + b → a = 0 ∨ b = 0}

end PositiveSpace

namespace TriangleGluing

open scoped Classical

variable {E F : Type*} [Fintype F] (G : TriangleGluing E F)

/-- The incidences of an edge, as a finite set. -/
def incidenceFinset (e : E) : Finset (F × Fin 3) :=
  Finset.univ.filter fun p => G.side p.1 p.2 = e

/-- The Ptolemy exchange of the coordinates of `A_{SL₂,S}` at an edge `i`: in the square with
sides `a₁, a₂, a₃, a₄` in cyclic order the new coordinate of `i` is `(A₁A₃ + A₂A₄)/Aᵢ`, and the
other coordinates stay. The opposite sides `a₁, a₃` are the ones that follow `i` anticlockwise in
the two faces at `i`, and `a₂, a₄` the ones that precede it.


-/
def flipA (i : E) (A : PositivePoints E) : PositivePoints E :=
  ⟨Function.update A.1 i ((∏ p ∈ G.incidenceFinset i, A.1 (G.side p.1 (p.2 + 1)) +
      ∏ p ∈ G.incidenceFinset i, A.1 (G.side p.1 (p.2 + 2))) / A.1 i), fun e => by
    by_cases h : e = i
    · subst h
      rw [Function.update_self]
      exact div_pos (add_pos (Finset.prod_pos fun p _ => A.2 _)
        (Finset.prod_pos fun p _ => A.2 _)) (A.2 _)
    · rw [Function.update_of_ne h]
      exact A.2 e⟩

/-- The exchange of the coordinates of `X_{PSL₂,S}` at an edge `i`: the coordinate of `i` is
inverted and, for each of the two faces at `i`, the side that follows `i` anticlockwise is
multiplied by `1 + Xᵢ` and the side that precedes it by `(1 + Xᵢ⁻¹)⁻¹`.


-/
def flipX (i : E) (X : PositivePoints E) : PositivePoints E :=
  ⟨fun e => if e = i then (X.1 i)⁻¹ else X.1 e * ∏ p ∈ G.incidenceFinset i,
      ((if G.side p.1 (p.2 + 1) = e then 1 + X.1 i else 1) *
        (if G.side p.1 (p.2 + 2) = e then (1 + (X.1 i)⁻¹)⁻¹ else 1)), fun e => by
    have hi := X.2 i
    dsimp only
    split_ifs
    · exact inv_pos.2 hi
    · have h₁ : 0 < 1 + X.1 i := add_pos one_pos hi
      have h₂ : 0 < (1 + (X.1 i)⁻¹)⁻¹ := inv_pos.2 (add_pos one_pos (inv_pos.2 hi))
      refine mul_pos (X.2 e) (Finset.prod_pos fun p _ => ?_)
      split_ifs <;> simp only [mul_pos, h₁, h₂, one_pos, mul_one, one_mul]⟩

omit [Fintype F] in
/-- The holes of the surface of a triangulation, as the vertices of the ideal triangulation: the
classes of the corners of its faces under turning about their vertices. When all edges are
interior they stand for the face paths of the dual ribbon graph, each of which bounds one
punctured disc of the surface.


-/
def Hole : Type _ := Quot G.NextCorner

omit [Fintype F] in
/-- The hole at a corner of a face. -/
def holeAt (c : F × Fin 3) : G.Hole := Quot.mk _ c

/-- The number `α(p)` of a hole `p`: the sum over the corners of faces at `p` of `a/(bc)`, with
`a` the coordinate of the opposite edge and `b`, `c` those of the two edges at the corner; on a
decorated hyperbolic surface it is the length of the horocycle at `p`.


-/
def horocycleLength (p : G.Hole) (A : PositivePoints E) : ℝ :=
  ∑ c ∈ Finset.univ.filter fun c => G.holeAt c = p,
    A.1 (G.side c.1 (c.2 + 2)) / (A.1 (G.side c.1 c.2) * A.1 (G.side c.1 (c.2 + 1)))

/-- The action of the element of `(ℤ/2)ⁿ` given by a set `s` of holes on the coordinates of
`A_{SL₂,S}`: the decoration at each hole `p` of `s` is multiplied by `α(p)`, so the coordinate of
an edge is multiplied by `α(p)` for each of its ends at such a `p`.


-/
def decorationAction (s : Set G.Hole) (A : PositivePoints E) : PositivePoints E :=
  ⟨fun e => A.1 e * ∏ c ∈ G.incidenceFinset e,
      if G.holeAt c ∈ s then G.horocycleLength (G.holeAt c) A else 1, fun e => by
    refine mul_pos (A.2 e) (Finset.prod_pos fun c _ => ?_)
    split_ifs
    · exact Finset.sum_pos (fun d _ => div_pos (A.2 _) (mul_pos (A.2 _) (A.2 _)))
        ⟨c, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩
    · exact one_pos⟩

/-- One diagonal exchange of a triangulation carried along with a chart, the coordinates changing
by the rule `μ`. -/
def ChartStep (μ : TriangleGluing E F → E → PositivePoints E → PositivePoints E)
    (a b : TriangleGluing E F × (PositivePoints E → PositivePoints E)) : Prop :=
  ∃ i, a.1.IsFlip b.1 i ∧ b.2 = μ a.1 i ∘ a.2

/-- The charts that a rule `μ` for diagonal exchanges gives from the coordinates of `G`, one for
each sequence of exchanges. -/
def flipCharts (μ : TriangleGluing E F → E → PositivePoints E → PositivePoints E) :
    Set (PositivePoints E → PositivePoints E) :=
  {c | ∃ H, Relation.ReflTransGen (ChartStep μ) (G, id) (H, c)}

/-- For a surface `S` with holes and no marked points on their boundaries, that is for a gluing
without boundary edges, the coordinate systems on `X_{PSL₂,S}` attached to the trivalent graphs on
`S`, on the positive part of the space: the coordinates of one triangulation identify it with
`E → ℝ_{>0}`, and each triangulation reached from it by diagonal exchanges has as coordinates
the composite of the exchange maps along the way.


-/
def xCharts : Set (PositivePoints E → PositivePoints E) := G.flipCharts flipX

/-- The collections of edge coordinate functions on `A_{SL₂,S}` attached to the trivalent graphs
on `S`, on the positive part of the space: the coordinates of one triangulation identify it with
`E → ℝ_{>0}`, and each triangulation reached from it by diagonal exchanges has as coordinates
the composite of the exchange maps along the way.


-/
def aCharts : Set (PositivePoints E → PositivePoints E) := G.flipCharts flipA

end TriangleGluing

end Canon

end
