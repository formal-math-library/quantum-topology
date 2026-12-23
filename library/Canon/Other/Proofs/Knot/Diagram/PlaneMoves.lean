import Canon.Other.Proofs.Knot.Diagram.Plane
import Mathlib.Data.Set.Card
import Mathlib.Logic.Relation

/-!
# Reidemeister moves on plane diagrams

A move changes a diagram inside a closed round disc only. Each diagram meets the disc in a fixed
number of arcs with common ends on the boundary circle, and the two sides of a move are described
by the crossings that these arcs have inside the disc. Plane isotopies before and after a move
make the shape of the disc immaterial.
-/

noncomputable section

namespace Canon

/-- An arc of a diagram with `n` components: a component and a parameter interval of length less
than one.
-/
structure DiagramArc (n : ℕ) where
  /-- The component on which the arc lies. -/
  component : Fin n
  /-- The parameter at which the arc begins. -/
  start : ℝ
  /-- The parameter at which the arc ends. -/
  finish : ℝ
  start_lt : start < finish
  finish_lt : finish < start + 1

namespace DiagramArc

variable {n m : ℕ} (α : DiagramArc n)

/-- The parameters of the closed arc, modulo one. -/
def Contains (p : Fin n × ℝ) : Prop :=
  p.1 = α.component ∧ ∃ k : ℤ, p.2 + k ∈ Set.Icc α.start α.finish

/-- The parameters of the open arc, modulo one. -/
def ContainsInterior (p : Fin n × ℝ) : Prop :=
  p.1 = α.component ∧ ∃ k : ℤ, p.2 + k ∈ Set.Ioo α.start α.finish

/-- The same interval on a renumbered component. -/
def map (e : Fin n ≃ Fin m) : DiagramArc m := { α with component := e α.component }

end DiagramArc

/-- The closed round disc of the given centre and radius. -/
def roundDisc (c : ℝ × ℝ) (r : ℝ) : Set (ℝ × ℝ) :=
  {x | (x.1 - c.1) ^ 2 + (x.2 - c.2) ^ 2 ≤ r ^ 2}

/-- The open round disc of the given centre and radius. -/
def openRoundDisc (c : ℝ × ℝ) (r : ℝ) : Set (ℝ × ℝ) :=
  {x | (x.1 - c.1) ^ 2 + (x.2 - c.2) ^ 2 < r ^ 2}

namespace PlaneDiagram

variable (D : PlaneDiagram) {k : ℕ}

/-- The part of the diagram in a round disc consists exactly of the given disjoint arcs: each runs
in the open disc, begins and ends on the boundary circle, and the crossings in the disc are
interior to it. -/
def MeetsDiscIn (c : ℝ × ℝ) (r : ℝ) (arc : Fin k → DiagramArc D.numComponents) : Prop :=
  0 < r ∧
  (∀ p, D.curve p.1 p.2 ∈ roundDisc c r ↔ ∃ a, (arc a).Contains p) ∧
  (∀ a b p, (arc a).Contains p → (arc b).Contains p → a = b) ∧
  ∀ a, (∀ t ∈ Set.Ioo (arc a).start (arc a).finish,
      D.curve (arc a).component t ∈ openRoundDisc c r) ∧
    ∀ t ∈ ({(arc a).start, (arc a).finish} : Set ℝ),
      D.curve (arc a).component t ∉ openRoundDisc c r ∧
        ∀ q, D.curve (arc a).component t = D.curve q.1 q.2 → SameParam ((arc a).component, t) q

/-- The self-crossings of an arc, each as its pair of increasing parameters. -/
def selfCrossings (α : DiagramArc D.numComponents) : Set (ℝ × ℝ) :=
  {st | α.start < st.1 ∧ st.1 < st.2 ∧ st.2 < α.finish ∧
    D.curve α.component st.1 = D.curve α.component st.2}

/-- The crossings of one arc with another, each as its pair of parameters on the two arcs. -/
def mutualCrossings (α β : DiagramArc D.numComponents) : Set (ℝ × ℝ) :=
  {st | st.1 ∈ Set.Ioo α.start α.finish ∧ st.2 ∈ Set.Ioo β.start β.finish ∧
    D.curve α.component st.1 = D.curve β.component st.2}

/-- Two diagrams are related by a change inside a disc that meets both in the same `k` arcs:
outside the open arcs they are the same parametrised curves with the same over branches. -/
def IsLocalChange (D D' : PlaneDiagram) (e : Fin D.numComponents ≃ Fin D'.numComponents)
    (arc : Fin k → DiagramArc D.numComponents) : Prop :=
  ∃ c r, D.MeetsDiscIn c r arc ∧ D'.MeetsDiscIn c r (fun a => (arc a).map e) ∧
    ∀ p : Fin D.numComponents × ℝ, (∀ a, ¬ (arc a).ContainsInterior p) →
      D'.curve (e p.1) p.2 = D.curve p.1 p.2 ∧ (D'.IsOver (e p.1) p.2 ↔ D.IsOver p.1 p.2)

/-- The first Reidemeister move, in the direction that adds a crossing: in a disc an arc without
crossings is replaced by one that crosses itself once. -/
def AddsCurl (D D' : PlaneDiagram) : Prop :=
  ∃ e, ∃ arc : Fin 1 → DiagramArc D.numComponents, IsLocalChange D D' e arc ∧
    D.selfCrossings (arc 0) = ∅ ∧ (D'.selfCrossings ((arc 0).map e)).encard = 1

/-- The first Reidemeister move: inside a disc an arc without crossings is exchanged for an arc
with a single curl, of either crossing sign and on either side.

-/
def IsOmega1 (D D' : PlaneDiagram) : Prop := AddsCurl D D' ∨ AddsCurl D' D

/-- The second Reidemeister move, in the direction that adds two crossings: in a disc two
disjoint arcs without crossings are replaced by two arcs, neither crossing itself, that cross
each other twice, one of them over the other at both crossings. -/
def AddsBigon (D D' : PlaneDiagram) : Prop :=
  ∃ e, ∃ arc : Fin 2 → DiagramArc D.numComponents, IsLocalChange D D' e arc ∧
    (∀ a, D.selfCrossings (arc a) = ∅ ∧ D'.selfCrossings ((arc a).map e) = ∅) ∧
    D.mutualCrossings (arc 0) (arc 1) = ∅ ∧
    (D'.mutualCrossings ((arc 0).map e) ((arc 1).map e)).encard = 2 ∧
    ∀ st ∈ D'.mutualCrossings ((arc 0).map e) ((arc 1).map e), D'.IsOver (e (arc 0).component) st.1

/-- The second Reidemeister move: two arcs in a disc exchange the state of being disjoint for
that of crossing twice with the same arc over at both crossings.

-/
def IsOmega2 (D D' : PlaneDiagram) : Prop := AddsBigon D D' ∨ AddsBigon D' D

/-- The data of a third move: in both diagrams three arcs in a disc, none crossing itself, cross
each other once, arc `a` over arc `b` for `a < b`, and on each arc the two crossings come in
opposite orders in the two diagrams. -/
def SlidesTriangle (D D' : PlaneDiagram) (e : Fin D.numComponents ≃ Fin D'.numComponents)
    (arc : Fin 3 → DiagramArc D.numComponents) : Prop :=
  IsLocalChange D D' e arc ∧
    (∀ a, D.selfCrossings (arc a) = ∅ ∧ D'.selfCrossings ((arc a).map e) = ∅) ∧
    (∀ a b, a ≠ b → (D.mutualCrossings (arc a) (arc b)).encard = 1 ∧
      (D'.mutualCrossings ((arc a).map e) ((arc b).map e)).encard = 1) ∧
    (∀ a b, a < b → (∀ st ∈ D.mutualCrossings (arc a) (arc b), D.IsOver (arc a).component st.1) ∧
      ∀ st ∈ D'.mutualCrossings ((arc a).map e) ((arc b).map e),
        D'.IsOver (e (arc a).component) st.1) ∧
    ∀ a b c, a ≠ b → a ≠ c → b ≠ c →
      ∀ st ∈ D.mutualCrossings (arc a) (arc b), ∀ uv ∈ D.mutualCrossings (arc a) (arc c),
      ∀ st' ∈ D'.mutualCrossings ((arc a).map e) ((arc b).map e),
      ∀ uv' ∈ D'.mutualCrossings ((arc a).map e) ((arc c).map e),
        (st.1 < uv.1 ↔ uv'.1 < st'.1)

/-- The third Reidemeister move: inside a disc one strand slides past the crossing of two
others, the order of the three strands by height being kept.

-/
def IsOmega3 (D D' : PlaneDiagram) : Prop := ∃ e arc, SlidesTriangle D D' e arc

/-- A third move whose three crossings all have the same sign.

-/
def IsEqualSignOmega3 (D D' : PlaneDiagram) : Prop :=
  ∃ e arc, SlidesTriangle D D' e arc ∧ ∀ a b a' b' : Fin 3, a < b → a' < b' →
    ∀ st ∈ D.mutualCrossings (arc a) (arc b), ∀ uv ∈ D.mutualCrossings (arc a') (arc b'),
      (D.IsPositiveCrossing ((arc a).component, st.1) ((arc b).component, st.2) ↔
        D.IsPositiveCrossing ((arc a').component, uv.1) ((arc b').component, uv.2))

/-- The framed first move, in the direction that adds crossings: in a disc an arc without
crossings is replaced by an arc with two successive curls, of opposite signs and on the same
side of the strand, that is with both loops turning the same way. -/
def AddsCurlPair (D D' : PlaneDiagram) : Prop :=
  ∃ e, ∃ arc : Fin 1 → DiagramArc D.numComponents, IsLocalChange D D' e arc ∧
    D.selfCrossings (arc 0) = ∅ ∧
    ∃ s₁ t₁ s₂ t₂ : ℝ, t₁ < s₂ ∧
      D'.selfCrossings ((arc 0).map e) = {(s₁, t₁), (s₂, t₂)} ∧
      (0 < Link.planeCross (deriv (D'.curve (e (arc 0).component)) s₁)
          (deriv (D'.curve (e (arc 0).component)) t₁) ↔
        0 < Link.planeCross (deriv (D'.curve (e (arc 0).component)) s₂)
          (deriv (D'.curve (e (arc 0).component)) t₂)) ∧
      (D'.IsOver (e (arc 0).component) s₁ ↔ ¬ D'.IsOver (e (arc 0).component) s₂)

/-- The framed first Reidemeister move: an arc without crossings is exchanged, inside a disc, for
one bearing two curls of opposite signs on the same side of it.

-/
def IsFramedOmega1 (D D' : PlaneDiagram) : Prop := AddsCurlPair D D' ∨ AddsCurlPair D' D

/-- A Reidemeister move of one of the three types.
-/
def IsReidemeisterMove (D D' : PlaneDiagram) : Prop :=
  IsOmega1 D D' ∨ IsOmega2 D D' ∨ IsOmega3 D D'

/-- Two oriented diagrams are joined by finitely many steps, each an ambient isotopy of the plane
or one of the three moves, in any orientation of the strands.
-/
def ReidemeisterEquiv : PlaneDiagram → PlaneDiagram → Prop :=
  Relation.ReflTransGen fun D D' => D.IsIsotopic D' ∨ IsReidemeisterMove D D'

/-- The equivalence generated by plane isotopy, all first and second moves, and the third moves
with three equal signs.
-/
def RestrictedReidemeisterEquiv : PlaneDiagram → PlaneDiagram → Prop :=
  Relation.ReflTransGen fun D D' =>
    D.IsIsotopic D' ∨ IsOmega1 D D' ∨ IsOmega2 D D' ∨ IsEqualSignOmega3 D D'

/-- Two oriented diagrams are joined by finitely many plane isotopies and moves `FΩ1`, `Ω2`, `Ω3`.
-/
def FramedReidemeisterEquiv : PlaneDiagram → PlaneDiagram → Prop :=
  Relation.ReflTransGen fun D D' =>
    D.IsIsotopic D' ∨ IsFramedOmega1 D D' ∨ IsOmega2 D D' ∨ IsOmega3 D D'

/-- Two unoriented diagrams are joined by plane isotopies and the three moves: once some
components of the first are reversed, they are so joined as oriented diagrams.

-/
def ReidemeisterEquivUnoriented (D D' : PlaneDiagram) : Prop :=
  ∃ r : Fin D.numComponents → Bool, ReidemeisterEquiv (D.reverseComponents r) D'

/-- Two unoriented diagrams are joined by plane isotopies and moves `FΩ1`, `Ω2`, `Ω3`.

-/
def FramedReidemeisterEquivUnoriented (D D' : PlaneDiagram) : Prop :=
  ∃ r : Fin D.numComponents → Bool, FramedReidemeisterEquiv (D.reverseComponents r) D'

/-- One Reidemeister move, with plane isotopies permitted before and after it.
-/
def IsMoveStep (D D' : PlaneDiagram) : Prop :=
  ∃ E E', D.IsIsotopic E ∧ IsReidemeisterMove E E' ∧ E'.IsIsotopic D'

/-- The second diagram is reached from the first by exactly `n` Reidemeister moves, with plane
isotopies, which are not counted, before the first move, between any two and after the last.
-/
def ReachableInMoves : ℕ → PlaneDiagram → PlaneDiagram → Prop
  | 0, D, D' => D.IsIsotopic D'
  | n + 1, D, D' => ∃ E E', ReachableInMoves n D E ∧ IsReidemeisterMove E E' ∧ E'.IsIsotopic D'

end PlaneDiagram

end Canon
