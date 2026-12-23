/-
Crossing patterns on the edges of a polygonal configuration, the cyclic order of the passages
through the crossings, and the elementary changes of a pattern.
-/
import Mathlib.Order.Basic

/-!
# Crossing patterns

The shadow of a polygonal configuration in regular position is recorded by four relations on its
edges, collected in `Reidemeister.Pattern`: which pairs of edges cross, in which order the
crossings lie along each edge, which edge passes over the other one, and from which side an edge
is crossed.  Nothing else about the configuration enters the diagram read off its shadow.

* `Reidemeister.Pattern.IsValid`: the properties that the pattern of a regular configuration has.
* `Reidemeister.Pattern.Agree`: two patterns carry the same data.
* `Reidemeister.Pattern.TripleFlip`, `Reidemeister.Pattern.Poke`, `Reidemeister.Pattern.Migrate`,
  `Reidemeister.Pattern.Fold`, `Reidemeister.Pattern.FoldBack`: the changes of a pattern when a
  moving configuration passes through one of the elementary failures of regular position.

Edges are named by the vertices at which they start, so the edge after the edge `a` is `next a`.
-/

namespace Reidemeister

variable {ι : Type*}

/-- The data of a shadow: which edges cross, the order of the crossings along each edge, the
upper edge at each crossing, and the side from which an edge is crossed. -/
structure Pattern (ι : Type*) where
  /-- The two edges cross. -/
  cross : ι → ι → Prop
  /-- `before a b c`: going along the edge `a`, its crossing with `b` is met before its crossing
  with `c`. -/
  before : ι → ι → ι → Prop
  /-- `over a b`: at their crossing the edge `a` is the upper one. -/
  over : ι → ι → Prop
  /-- `left a b`: the edge `b` crosses the edge `a` from the right side of `a` to its left
  side. -/
  left : ι → ι → Prop

namespace Pattern

/-- The properties of the pattern of a configuration in regular position: crossing is a symmetric
relation, an edge crosses neither itself nor the next edge, at each crossing exactly one edge is
the upper one and exactly one is crossed from the right, and the crossings along an edge are
linearly ordered. -/
structure IsValid (next : ι → ι) (P : Pattern ι) : Prop where
  cross_symm : ∀ a b, P.cross a b → P.cross b a
  cross_irrefl : ∀ a, ¬ P.cross a a
  not_cross_next : ∀ a, ¬ P.cross a (next a)
  over_iff : ∀ a b, P.cross a b → (P.over b a ↔ ¬ P.over a b)
  left_iff : ∀ a b, P.cross a b → (P.left b a ↔ ¬ P.left a b)
  before_irrefl : ∀ a b, ¬ P.before a b b
  before_trans : ∀ a b c d, P.cross a b → P.cross a c → P.cross a d →
    P.before a b c → P.before a c d → P.before a b d
  before_total : ∀ a b c, P.cross a b → P.cross a c → b ≠ c → P.before a b c ∨ P.before a c b

/-- Two patterns carry the same data: the same pairs of edges cross, and at these crossings the
order along each edge, the upper edge and the side of crossing are the same. -/
structure Agree (P Q : Pattern ι) : Prop where
  cross : ∀ a b, P.cross a b ↔ Q.cross a b
  before : ∀ a b c, P.cross a b → P.cross a c → (P.before a b c ↔ Q.before a b c)
  over : ∀ a b, P.cross a b → (P.over a b ↔ Q.over a b)
  left : ∀ a b, P.cross a b → (P.left a b ↔ Q.left a b)

/-- The change of a pattern when three pairwise crossing edges `e`, `f`, `g` pass through a
common point of the shadow.  The crossings and their upper edges and sides stay; along each of
the three edges the order of its crossings with the other two is reversed, and everything else is
kept.  Before the change the two crossings are neighbours along each of the three edges
(`adj_e`, `adj_f`, `adj_g`), the three heights are not cyclically ordered (`acyclic`), and the
three edges bound a triangle (`side_e`, `side_f`, `side_g`: both ends of an edge see the triangle
on the same side). -/
structure TripleFlip (P Q : Pattern ι) (e f g : ι) : Prop where
  ne : e ≠ f ∧ e ≠ g ∧ f ≠ g
  cross_ef : P.cross e f
  cross_eg : P.cross e g
  cross_fg : P.cross f g
  cross : ∀ a b, P.cross a b ↔ Q.cross a b
  over : ∀ a b, P.cross a b → (P.over a b ↔ Q.over a b)
  left : ∀ a b, P.cross a b → (P.left a b ↔ Q.left a b)
  flip_e : Q.before e f g ↔ P.before e g f
  flip_f : Q.before f e g ↔ P.before f g e
  flip_g : Q.before g e f ↔ P.before g f e
  before : ∀ a b c, P.cross a b → P.cross a c →
    ¬ ((a = e ∨ a = f ∨ a = g) ∧ (b = e ∨ b = f ∨ b = g) ∧ (c = e ∨ c = f ∨ c = g)) →
    (P.before a b c ↔ Q.before a b c)
  adj_e : ∀ d, P.cross e d → d ≠ f → d ≠ g → (P.before e d f ↔ P.before e d g)
  adj_f : ∀ d, P.cross f d → d ≠ e → d ≠ g → (P.before f d e ↔ P.before f d g)
  adj_g : ∀ d, P.cross g d → d ≠ e → d ≠ f → (P.before g d e ↔ P.before g d f)
  acyclic : ¬ (P.over e f ∧ P.over f g ∧ P.over g e) ∧ ¬ (P.over f e ∧ P.over g f ∧ P.over e g)
  side_e : (P.before f e g ↔ P.left e f) ↔ (P.before g e f ↔ P.left e g)
  side_f : (P.before e f g ↔ P.left f e) ↔ (P.before g f e ↔ P.left f g)
  side_g : (P.before e g f ↔ P.left g e) ↔ (P.before f g e ↔ P.left g f)

/-- The change of a pattern when the corner between the edges `a` and `next a` is pushed across
the edge `b`: two new crossings appear, of `a` with `b` and of `next a` with `b`.  They are the
last crossing on `a` and the first one on `next a`, they are neighbours along `b`, the same edge
is the upper one at both, and `b` is crossed from opposite sides.  Everything else is kept. -/
structure Poke (next : ι → ι) (P Q : Pattern ι) (a b : ι) : Prop where
  ne : b ≠ a ∧ b ≠ next a ∧ a ≠ next a
  not_cross : ¬ P.cross a b ∧ ¬ P.cross (next a) b
  cross_new : Q.cross a b ∧ Q.cross (next a) b
  cross : ∀ c d, P.cross c d → Q.cross c d
  cross_old : ∀ c d, Q.cross c d →
    P.cross c d ∨ (c = a ∧ d = b) ∨ (c = b ∧ d = a) ∨ (c = next a ∧ d = b) ∨ (c = b ∧ d = next a)
  before : ∀ c d d', P.cross c d → P.cross c d' → (P.before c d d' ↔ Q.before c d d')
  over : ∀ c d, P.cross c d → (P.over c d ↔ Q.over c d)
  left : ∀ c d, P.cross c d → (P.left c d ↔ Q.left c d)
  over_new : Q.over a b ↔ Q.over (next a) b
  left_new : Q.left a b ↔ ¬ Q.left (next a) b
  last : ∀ d, P.cross a d → Q.before a d b
  first : ∀ d, P.cross (next a) d → Q.before (next a) b d
  adj : ∀ d, P.cross b d → (Q.before b d a ↔ Q.before b d (next a))

/-- The change of a pattern when the corner between the edges `a` and `next a` passes across the
edge `b` from one side to the other: the crossing of `a` with `b`, the last one on `a`, is
replaced by a crossing of `next a` with `b`, the first one on `next a`.  The new crossing takes
the place of the old one along `b` and has the same upper edge and the same side.  Everything
else is kept. -/
structure Migrate (next : ι → ι) (P Q : Pattern ι) (a b : ι) : Prop where
  ne : b ≠ a ∧ b ≠ next a ∧ a ≠ next a
  cross_old : P.cross a b ∧ ¬ P.cross (next a) b
  cross_new : ¬ Q.cross a b ∧ Q.cross (next a) b
  cross : ∀ c d, ¬ (c = a ∧ d = b) → ¬ (c = b ∧ d = a) → ¬ (c = next a ∧ d = b) →
    ¬ (c = b ∧ d = next a) → (P.cross c d ↔ Q.cross c d)
  before : ∀ c d d', P.cross c d → P.cross c d' → Q.cross c d → Q.cross c d' →
    (P.before c d d' ↔ Q.before c d d')
  over : ∀ c d, P.cross c d → Q.cross c d → (P.over c d ↔ Q.over c d)
  left : ∀ c d, P.cross c d → Q.cross c d → (P.left c d ↔ Q.left c d)
  over_new : (P.over a b ↔ Q.over (next a) b) ∧ (P.over b a ↔ Q.over b (next a))
  left_new : (P.left a b ↔ Q.left (next a) b) ∧ (P.left b a ↔ Q.left b (next a))
  last : ∀ d, P.cross a d → d ≠ b → P.before a d b
  first : ∀ d, Q.cross (next a) d → d ≠ b → Q.before (next a) b d
  place : ∀ d, P.cross b d → d ≠ a →
    (P.before b d a ↔ Q.before b d (next a)) ∧ (P.before b a d ↔ Q.before b (next a) d)

/-- The change of a pattern when the edge `e = next g` is folded back across the edge `g` and its
end point passes across `g`: the edge `e' = next e` after the folded one acquires a crossing with
`g`, its first crossing.  The edges `h` crossing the folded edge `e` cross `g` as well; their
crossings with `g` are exactly the crossings on `g` behind the new one, in the order opposite to
the order along `e`; along each such `h` the crossings with `g` and `e` are neighbours, `h` is
crossed by them from opposite sides, and their order is reversed.  Everything else is kept.
`acyclic` compares the heights of `g`, `e` and a through edge `h`, and `turn` says on which side
of `g` the folded edge lay. -/
structure Fold (next : ι → ι) (P Q : Pattern ι) (g : ι) : Prop where
  ne : g ≠ next g ∧ g ≠ next (next g) ∧ next g ≠ next (next g)
  not_cross : ¬ P.cross (next (next g)) g
  cross_new : Q.cross (next (next g)) g
  cross : ∀ c d, P.cross c d → Q.cross c d
  cross_old : ∀ c d, Q.cross c d →
    P.cross c d ∨ (c = next (next g) ∧ d = g) ∨ (c = g ∧ d = next (next g))
  over : ∀ c d, P.cross c d → (P.over c d ↔ Q.over c d)
  left : ∀ c d, P.cross c d → (P.left c d ↔ Q.left c d)
  through : ∀ h, P.cross (next g) h → P.cross g h
  flip : ∀ h, P.cross (next g) h → (Q.before h g (next g) ↔ P.before h (next g) g)
  before : ∀ c d d', P.cross c d → P.cross c d' →
    ¬ (P.cross (next g) c ∧ ((d = g ∧ d' = next g) ∨ (d = next g ∧ d' = g))) →
    (P.before c d d' ↔ Q.before c d d')
  adj : ∀ h, P.cross (next g) h → ∀ d, P.cross h d → d ≠ g → d ≠ next g →
    (P.before h d g ↔ P.before h d (next g))
  first : ∀ d, P.cross (next (next g)) d → Q.before (next (next g)) g d
  split : ∀ d, P.cross g d → (Q.before g (next (next g)) d ↔ P.cross (next g) d)
  nested : ∀ h h', P.cross (next g) h → P.cross (next g) h' →
    (P.before g h h' ↔ P.before (next g) h' h)
  acyclic : ∀ h, P.cross (next g) h →
    ¬ (Q.over (next (next g)) g ∧ P.over g h ∧ P.over h (next g)) ∧
    ¬ (Q.over g (next (next g)) ∧ P.over h g ∧ P.over (next g) h)
  anti : ∀ h, P.cross (next g) h → (P.left h g ↔ ¬ P.left h (next g))
  turn : ∀ h, P.cross (next g) h →
    ((P.before h (next g) g ↔ P.left g h) ↔ ¬ Q.left g (next (next g)))

/-- The change of a pattern when the edge `g` is folded back across the next edge `e = next g`
and its starting point passes across `e`: the edge `f` before the folded one (`next f = g`)
acquires a crossing with `e`, its last crossing.  The edges `h` crossing the folded edge `g`
cross `e` as well; their crossings with `e` are exactly the crossings on `e` ahead of the new
one, in the order opposite to the order along `g`; along each such `h` the crossings with `g` and
`e` are neighbours, `h` is crossed by them from opposite sides, and their order is reversed.
Everything else is kept.  `acyclic` compares the heights of `g`, `e` and a through edge `h`, and
`turn` says on which side of `e` the folded edge lay. -/
structure FoldBack (next : ι → ι) (P Q : Pattern ι) (f : ι) : Prop where
  ne : f ≠ next f ∧ f ≠ next (next f) ∧ next f ≠ next (next f)
  not_cross : ¬ P.cross f (next (next f))
  cross_new : Q.cross f (next (next f))
  cross : ∀ c d, P.cross c d → Q.cross c d
  cross_old : ∀ c d, Q.cross c d →
    P.cross c d ∨ (c = f ∧ d = next (next f)) ∨ (c = next (next f) ∧ d = f)
  over : ∀ c d, P.cross c d → (P.over c d ↔ Q.over c d)
  left : ∀ c d, P.cross c d → (P.left c d ↔ Q.left c d)
  through : ∀ h, P.cross (next f) h → P.cross (next (next f)) h
  flip : ∀ h, P.cross (next f) h →
    (Q.before h (next f) (next (next f)) ↔ P.before h (next (next f)) (next f))
  before : ∀ c d d', P.cross c d → P.cross c d' →
    ¬ (P.cross (next f) c ∧
      ((d = next f ∧ d' = next (next f)) ∨ (d = next (next f) ∧ d' = next f))) →
    (P.before c d d' ↔ Q.before c d d')
  adj : ∀ h, P.cross (next f) h → ∀ d, P.cross h d → d ≠ next f → d ≠ next (next f) →
    (P.before h d (next f) ↔ P.before h d (next (next f)))
  last : ∀ d, P.cross f d → Q.before f d (next (next f))
  split : ∀ d, P.cross (next (next f)) d →
    (Q.before (next (next f)) d f ↔ P.cross (next f) d)
  nested : ∀ h h', P.cross (next f) h → P.cross (next f) h' →
    (P.before (next f) h h' ↔ P.before (next (next f)) h' h)
  acyclic : ∀ h, P.cross (next f) h →
    ¬ (Q.over f (next (next f)) ∧ P.over (next (next f)) h ∧ P.over h (next f)) ∧
    ¬ (Q.over (next (next f)) f ∧ P.over h (next (next f)) ∧ P.over (next f) h)
  anti : ∀ h, P.cross (next f) h → (P.left h (next f) ↔ ¬ P.left h (next (next f)))
  turn : ∀ h, P.cross (next f) h →
    ((P.before h (next f) (next (next f)) ↔ P.left (next (next f)) h) ↔
      Q.left (next (next f)) f)

end Pattern

end Reidemeister
