/-
The transverse Markov theorem for polygonal links: the definitions of the polygonal core.
-/
import Canon.Lemmas.Knot.Transverse.RadialChords
import Canon.Lemmas.PLMarkov.Sawtooth
import Canon.Lemmas.PLMarkov.SawtoothExists

/-!
# Transverse polygonal links about the axis

The contact form `dz + x dy - y dx` is linear along a straight segment from `p` to `q` and
integrates to `Knot.contactIncrement p q`, so a polygonal link is transverse when this number is
positive on every edge.  A transverse edge that runs clockwise about the axis rises steeply, and
only some of its sawteeth have transverse upper edges: the triangle of such a tooth contains a
horizontal segment from the edge to the axis.  This file holds the definitions of the transverse
form of the calculus of sawteeth; it proves nothing.

* `PolyLink.Transverse`, `PolyLink.Braided`: every edge is positively transverse; embedded,
  positive and transverse.
* `PolyLink.apexAt η p`: the point just beyond the axis point at the height of `p`, seen from `p`.
* `PolyLink.needle`, `PolyLink.Clear`, `PolyLink.Shades`: the horizontal segment from a point to
  the axis, a point whose needle meets the link in the point only, and the relation that the
  needles of an edge meet another edge.
* `PolyLink.Acyclic`: the negative edges can be ordered so that none is shaded by a later one.
* `PolyLink.ShortEdges`, `PolyLink.OffAxis`: the edges are short compared with their mutual
  distances; no vertex is on the axis.
* `PolyLink.IsTransSawtooth`, `PolyLink.TStep`, `PolyLink.TResolves`,
  `PolyLink.TSameClass`: transverse sawtooth steps on unshaded negative edges, resolutions, and
  having related resolutions.
* `PolyLink.TMarkovRel E`: a transverse Markov relation: it contains rotations, subdivisions,
  slides and the positive stabilisations by slivers.
-/

open Filter Set Topology

namespace PolyLink

variable {n : ℕ}

/-- Every edge of the link is positively transverse to the standard contact structure. -/
def Transverse (P : PolyLink n) : Prop :=
  ∀ e ∈ P.edges, 0 < Knot.contactIncrement e.1 e.2

/-- An embedded link whose edges run counterclockwise about the axis and are transverse: the
polygonal form of a transverse closed braid. -/
structure Braided (P : PolyLink n) : Prop where
  /-- The link is embedded. -/
  embedded : P.Embedded
  /-- Every edge runs counterclockwise about the axis. -/
  positive : P.Positive
  /-- Every edge is transverse. -/
  transverse : P.Transverse

/-- The point beyond the axis point at the height of `p`, seen from `p`, at `η` times the
distance. -/
noncomputable def apexAt (η : ℝ) (p : R3) : R3 := axisPt (p 2) + η • (axisPt (p 2) - p)

/-- The horizontal segment from a point to the axis. -/
noncomputable def needle (p : R3) : Set R3 := segment ℝ p (axisPt (p 2))

/-- The needle of the point `p` meets the link at most in `p`. -/
def Clear (P : PolyLink n) (p : R3) : Prop := ∀ x ∈ needle p, x ∈ P.carrier → x = p

/-- The segment `V` meets the needles of the points of the segment `U` elsewhere than in these
points. -/
def Shades (V U : R3 × R3) : Prop :=
  ∃ t ∈ Icc (0 : ℝ) 1, ∃ σ ∈ Ico (0 : ℝ) 1, ∃ x ∈ segment ℝ V.1 V.2,
    Knot.Coincides (AffineMap.lineMap U.1 U.2 t) x σ

/-- The edge `U` is shaded by no negative edge of the link. -/
def Unshaded (Q : PolyLink n) (U : R3 × R3) : Prop := ∀ V ∈ Q.negEdges, ¬ Shades V U

/-- The negative edges of the link can be ranked so that every edge that shades another comes
before it. -/
def Acyclic (Q : PolyLink n) : Prop :=
  ∃ rank : R3 × R3 → ℝ, ∀ U ∈ Q.negEdges, ∀ V ∈ Q.negEdges, Shades V U → rank V < rank U

/-- Any two edges that do not run counterclockwise about the axis are consecutive, or one lies
strictly below the other, or they are farther apart than the sum of their lengths. -/
def ShortEdges (Q : PolyLink n) : Prop :=
  ∀ U ∈ Q.edges, ∀ V ∈ Q.edges, U ≠ V → cross2 U.1 U.2 ≤ 0 → cross2 V.1 V.2 ≤ 0 →
    U.2 = V.1 ∨ V.2 = U.1 ∨ U.2 2 < V.1 2 ∨ V.2 2 < U.1 2 ∨
      ∀ x ∈ segment ℝ U.1 U.2, ∀ y ∈ segment ℝ V.1 V.2, dist U.1 U.2 + dist V.1 V.2 < dist x y

/-- No vertex of the link lies on the axis. -/
def OffAxis (Q : PolyLink n) : Prop := ∀ i, ∀ v ∈ Q i, v 0 ≠ 0 ∨ v 1 ≠ 0

/-- A sawtooth whose upper edges are transverse. -/
structure IsTransSawtooth (Q : PolyLink n) (A B : R3) (ts : List (R3 × ℝ)) (D : R3) : Prop where
  /-- The data form a sawtooth. -/
  isSawtooth : IsSawtooth Q A B ts D
  /-- The upper edges of the teeth are transverse. -/
  transverse : ∀ T ∈ sawTeeth A B A ts D,
    0 < Knot.contactIncrement T.1 T.2.1 ∧ 0 < Knot.contactIncrement T.2.1 T.2.2

/-- A transverse sawtooth step: an unshaded negative edge is replaced by a transverse
sawtooth. -/
def TStep (Q Q' : PolyLink n) : Prop :=
  ∃ (i : Fin n) (A B : R3) (l : List R3) (ts : List (R3 × ℝ)) (D : R3),
    (Q i).IsRotated (A :: B :: l) ∧ cross2 A B < 0 ∧ IsTransSawtooth Q A B ts D ∧
    Q.Unshaded (A, B) ∧ Q' = Function.update Q i (A :: (sawInner A B ts D ++ B :: l))

/-- The positive link `R` arises from `Q` by transverse sawtooth steps. -/
def TResolves (Q R : PolyLink n) : Prop := Relation.ReflTransGen TStep Q R ∧ R.Positive

/-- The two links have related resolutions. -/
def TSameClass (E : PolyLink n → PolyLink n → Prop) (Q Q' : PolyLink n) : Prop :=
  ∃ R R', Q.TResolves R ∧ Q'.TResolves R' ∧ E R R'

/-- The direction `u` at the point `t` is that of a transverse edge that runs clockwise about
the axis. -/
def IsRising (t u : R3) : Prop := cross2 t u < 0 ∧ 0 < u 2 + cross2 t u

/-- The vertices of a sliver before the point `t` in the direction `u`: a point just before `t`
and an apex beyond the axis. -/
noncomputable def sliverBefore (η δ : ℝ) (t u : R3) : List R3 :=
  [t - δ • u, apexAt η (t - (δ / 2) • u)]

/-- The vertices of a sliver after the point `t` in the direction `u`: an apex beyond the axis
and a point just after `t`. -/
noncomputable def sliverAfter (η δ : ℝ) (t u : R3) : List R3 :=
  [apexAt η (t + (δ / 2) • u), t + δ • u]

/-- A transverse Markov relation: a relation between braided polygonal links that is an
equivalence on them and contains rotations, subdivisions, slides between braided links, and the
stabilisations by short and thin slivers at clear vertices. -/
structure TMarkovRel (E : PolyLink n → PolyLink n → Prop) : Prop where
  /-- A braided link is related to itself. -/
  refl : ∀ {P : PolyLink n}, P.Braided → E P P
  /-- The relation is symmetric. -/
  symm : ∀ {P P' : PolyLink n}, E P P' → E P' P
  /-- The relation is transitive. -/
  trans : ∀ {P P' P'' : PolyLink n}, E P P' → E P' P'' → E P P''
  /-- Rotating the vertex lists gives a related link. -/
  rot : ∀ {P P' : PolyLink n}, P.Braided → P.Rot P' → E P P'
  /-- Subdividing an edge gives a related link. -/
  subdiv : ∀ {P P' : PolyLink n}, P.Braided → P.Subdiv P' → E P P'
  /-- A slide between braided links gives a related link. -/
  slide : ∀ {P P' : PolyLink n}, P.Braided → P'.Braided → P.SlideStep P' → E P P'
  /-- A sliver before a clear vertex that is entered from below gives a related link. -/
  stabBefore : ∀ {P : PolyLink n} {i : Fin n} {Y t u : R3} {l : List R3}, P.Braided →
    (P i).IsRotated (Y :: t :: l) → Y 2 < t 2 → P.Clear t → IsRising t u →
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ η in 𝓝[>] (0 : ℝ),
      E P (Function.update P i (Y :: (sliverBefore η δ t u ++ t :: l)))
  /-- A sliver after a clear vertex that is left upwards gives a related link. -/
  stabAfter : ∀ {P : PolyLink n} {i : Fin n} {t Y u : R3} {l : List R3}, P.Braided →
    (P i).IsRotated (t :: Y :: l) → t 2 < Y 2 → P.Clear t → IsRising t u →
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ η in 𝓝[>] (0 : ℝ),
      E P (Function.update P i (t :: (sliverAfter η δ t u ++ Y :: l)))

end PolyLink
