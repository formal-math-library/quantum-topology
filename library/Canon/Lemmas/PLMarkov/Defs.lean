/-
Markov's theorem for polygonal links: the definitions of the polygonal core.
-/
import Canon.Lemmas.PLAlexander.Move

/-!
# Polygonal links about the axis: moves, Markov relations, sawteeth

The vertical axis of 3-space is the axis of all closed braids.  An edge `A B` of a polygonal
link is positive when it runs counterclockwise about the axis (`0 < cross2 A B`), and a link all
of whose edges are positive is a closed braid.  This file holds the definitions of the polygonal
part of the proof of Markov's theorem; it proves nothing.

* `PolyLink.Positive`, `PolyLink.AxisGeneric`: all edges are positive; no edge has
  `cross2 = 0`.
* `PolyLink.Rot`: two links have the same cyclic vertex lists.
* `PolyLink.Subdiv`, `PolyLink.TriMove`, `PolyLink.Tooth`, `PolyLink.SlideStep`: a new vertex on
  an edge; a new vertex across a triangle that meets the link in the edge only; a triangle move
  that replaces a negative edge by two positive edges; one vertex moves along a segment through
  embedded links.
* `PolyLink.MarkovRel E`: the relation `E` on positive embedded links is a partial equivalence
  relation that contains rotations, subdivisions, slides through positive links and
  stabilisations (a triangle move on a positive edge followed by a tooth on the one negative edge
  that it makes).
* `PolyLink.sawInner`, `PolyLink.sawTeeth`, `PolyLink.IsSawtooth`, `PolyLink.SawStep`: a
  sawtooth replaces a negative edge `A B` by the broken line `A D₁ x₁ D₂ x₂ … D_k B`, where the
  `x_j` lie in this order on the edge and every `x_{j-1} D_j x_j` is a tooth.
* `PolyLink.Resolves Q R`: finitely many sawtooth steps lead from `Q` to the positive link `R`.
* `PolyLink.Class E Q R₀`: the link `R₀` is `E`-related to a resolution of `Q`.
-/

namespace PolyLink

variable {n : ℕ}

/-- Every edge of the link runs counterclockwise about the vertical axis. -/
def Positive (P : PolyLink n) : Prop := ∀ e ∈ P.edges, 0 < cross2 e.1 e.2

/-- No edge of the link lies in a plane through the vertical axis: every edge runs strictly
counterclockwise or strictly clockwise about the axis. -/
def AxisGeneric (P : PolyLink n) : Prop := ∀ e ∈ P.edges, cross2 e.1 e.2 ≠ 0

/-- The two links have the same components, with cyclically rotated vertex lists. -/
def Rot (P P' : PolyLink n) : Prop := ∀ i, (P i).IsRotated (P' i)

/-- The link `P'` arises from `P` by putting a new vertex `C` on the edge `A B`. -/
def Subdiv (P P' : PolyLink n) : Prop :=
  ∃ (i : Fin n) (A B C : R3) (l : List R3), (P i).IsRotated (A :: B :: l) ∧
    C ∈ openSegment ℝ A B ∧ P' = Function.update P i (A :: C :: B :: l)

/-- The link `P'` arises from `P` by a triangle move: a new vertex `C`, off the line through
`A` and `B`, is put in between the end points of the edge `A B`, where the triangle `A B C` meets
`P` only in points of that edge. -/
def TriMove (P P' : PolyLink n) : Prop :=
  ∃ (i : Fin n) (A B C : R3) (l : List R3), (P i).IsRotated (A :: B :: l) ∧
    (∀ t : ℝ, C ≠ A + t • (B - A)) ∧
    (∀ x ∈ triangle A B C, x ∈ P.carrier → x ∈ segment ℝ A B) ∧
    P' = Function.update P i (A :: C :: B :: l)

/-- The link `P'` arises from `P` by a tooth: a negative edge `A B` is replaced by two positive
edges `A C`, `C B`, where the triangle `A B C` meets `P` only in points of the edge `A B`.  The
axis then passes through the triangle. -/
def Tooth (P P' : PolyLink n) : Prop :=
  ∃ (i : Fin n) (A B C : R3) (l : List R3), (P i).IsRotated (A :: B :: l) ∧
    cross2 A B < 0 ∧ 0 < cross2 A C ∧ 0 < cross2 C B ∧
    (∀ x ∈ triangle A B C, x ∈ P.carrier → x ∈ segment ℝ A B) ∧
    P' = Function.update P i (A :: C :: B :: l)

/-- The link `P'` arises from `P` by a slide: one vertex `V`, with neighbours `A` and `B`, moves
along the segment from `V` to `V'`, and all the links on the way are embedded.  The vertex may
stay where it is; the step then only rotates a vertex list. -/
def SlideStep (P P' : PolyLink n) : Prop :=
  ∃ (i : Fin n) (A V V' B : R3) (l : List R3), (P i).IsRotated (A :: V :: B :: l) ∧
    (∀ τ ∈ Set.Icc (0 : ℝ) 1,
      Embedded (Function.update P i (A :: AffineMap.lineMap V V' τ :: B :: l))) ∧
    P' = Function.update P i (A :: V' :: B :: l)

/-- A Markov relation: a relation between positive embedded polygonal links that is symmetric
and transitive, holds between every such link and itself, and contains the rotations of the
vertex lists, the subdivisions, the slides between positive links, and the stabilisations: a
triangle move on an edge of a positive link, followed by a tooth, with a positive result.  (The
triangle move then makes exactly one negative edge, and the tooth replaces it.) -/
structure MarkovRel (E : PolyLink n → PolyLink n → Prop) : Prop where
  /-- A positive embedded link is related to itself. -/
  refl : ∀ {P : PolyLink n}, P.Embedded → P.Positive → E P P
  /-- The relation is symmetric. -/
  symm : ∀ {P P' : PolyLink n}, E P P' → E P' P
  /-- The relation is transitive. -/
  trans : ∀ {P P' P'' : PolyLink n}, E P P' → E P' P'' → E P P''
  /-- Rotating the vertex lists of a positive embedded link gives a related link. -/
  rot : ∀ {P P' : PolyLink n}, P.Embedded → P.Positive → P.Rot P' → E P P'
  /-- Subdividing an edge of a positive embedded link gives a related link. -/
  subdiv : ∀ {P P' : PolyLink n}, P.Embedded → P.Positive → P.Subdiv P' → E P P'
  /-- A slide between positive links gives a related link. -/
  slide : ∀ {P P' : PolyLink n}, P.Embedded → P.Positive → P'.Positive → P.SlideStep P' → E P P'
  /-- A triangle move on a positive embedded link followed by a tooth, with a positive result,
  gives a related link. -/
  stab : ∀ {P P₁ P₂ : PolyLink n}, P.Embedded → P.Positive → P.TriMove P₁ → P₁.Tooth P₂ →
    P₂.Positive → E P P₂

/-! ### Sawteeth -/

/-- The vertices that a sawtooth puts in between the end points `A` and `B` of an edge.  The
sawtooth is given by the list `ts` of its teeth but the last, each with its apex and with the
parameter, on the segment from `A` to `B`, of the base point at which it ends, and by the apex
`D` of the last tooth: the vertices are `D₁, x₁, D₂, x₂, …, D`. -/
noncomputable def sawInner (A B : R3) : List (R3 × ℝ) → R3 → List R3
  | [], D => [D]
  | p :: ts, D => p.1 :: AffineMap.lineMap A B p.2 :: sawInner A B ts D

/-- The teeth of a sawtooth between `A` and `B` that starts at the base point `X`, each as the
triple of the base point at which it starts, its apex, and the base point at which it ends. -/
noncomputable def sawTeeth (A B : R3) : R3 → List (R3 × ℝ) → R3 → List (R3 × R3 × R3)
  | X, [], D => [(X, D, B)]
  | X, p :: ts, D =>
    (X, p.1, AffineMap.lineMap A B p.2) :: sawTeeth A B (AffineMap.lineMap A B p.2) ts D

/-- A sawtooth without inner base points has one tooth. -/
theorem sawTeeth_nil (A B X D : R3) : sawTeeth A B X [] D = [(X, D, B)] := by
  rw [sawTeeth]

/-- The data `ts`, `D` are a sawtooth on the edge `A B` of the link `Q`: the base points lie in
their order in the interior of the edge; the two upper edges of every tooth are positive; the
triangle of every tooth meets `Q` only in points of its base; and the triangles of two teeth
have no common points but points of both bases. -/
structure IsSawtooth (Q : PolyLink n) (A B : R3) (ts : List (R3 × ℝ)) (D : R3) : Prop where
  /-- The parameters of the base points increase. -/
  sorted : (ts.map Prod.snd).Pairwise (· < ·)
  /-- The base points lie in the interior of the edge. -/
  mem_Ioo : ∀ p ∈ ts, p.2 ∈ Set.Ioo (0 : ℝ) 1
  /-- The upper edges of the teeth are positive. -/
  pos : ∀ T ∈ sawTeeth A B A ts D, 0 < cross2 T.1 T.2.1 ∧ 0 < cross2 T.2.1 T.2.2
  /-- The triangle of a tooth meets the link only in points of its base. -/
  free : ∀ T ∈ sawTeeth A B A ts D, ∀ x ∈ triangle T.1 T.2.2 T.2.1, x ∈ Q.carrier →
    x ∈ segment ℝ T.1 T.2.2
  /-- The triangles of two teeth meet only in points of both bases. -/
  disjoint : (sawTeeth A B A ts D).Pairwise fun T T' =>
    ∀ x ∈ triangle T.1 T.2.2 T.2.1, x ∈ triangle T'.1 T'.2.2 T'.2.1 →
      x ∈ segment ℝ T.1 T.2.2 ∧ x ∈ segment ℝ T'.1 T'.2.2

/-- The link `Q'` arises from `Q` by a sawtooth step: a negative edge `A B` of `Q` is replaced
by a sawtooth. -/
def SawStep (Q Q' : PolyLink n) : Prop :=
  ∃ (i : Fin n) (A B : R3) (l : List R3) (ts : List (R3 × ℝ)) (D : R3),
    (Q i).IsRotated (A :: B :: l) ∧ cross2 A B < 0 ∧ IsSawtooth Q A B ts D ∧
    Q' = Function.update Q i (A :: (sawInner A B ts D ++ B :: l))

/-- The positive link `R` is a resolution of `Q`: it arises from `Q` by finitely many sawtooth
steps, each on a negative edge of the link reached so far. -/
def Resolves (Q R : PolyLink n) : Prop := Relation.ReflTransGen SawStep Q R ∧ R.Positive

/-- The class of the link `Q` with respect to the relation `E` contains `R₀`: some resolution
of `Q` is `E`-related to `R₀`. -/
def Class (E : PolyLink n → PolyLink n → Prop) (Q R₀ : PolyLink n) : Prop :=
  ∃ R, Q.Resolves R ∧ E R R₀

end PolyLink
