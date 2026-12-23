import Canon.Other.Proofs.Knot.Cobordism.CriticalPoint
import Canon.Other.Proofs.Knot.Diagram.Drawing
import Canon.Other.Proofs.Knot.Diagram.MorseMove
import Canon.Other.Proofs.Knot.Diagram.PlaneMoves
import Mathlib.Topology.Order.LocalExtr

/-!
# Elementary pieces of a cobordism seen through its drawings

Between two nearby regular times a generic cobordism changes the drawing of its slice by an
isotopy of the plane, by a Reidemeister move, or by a birth, death or saddle. In the last cases the
change happens over an open round disc of the plane and the surface is constant outside it.

## Main definitions

* `LinkCobordism.Sweep`: the slices between two times form a continuous family of links;
* `LinkCobordism.IsPlanarIsotopyPiece`: the drawing changes by an isotopy only;
* `LinkCobordism.IsLocalIsotopyPiece`: the slices change by an isotopy over a disc;
* `LinkCobordism.IsCirclePiece`, `LinkCobordism.IsSaddlePiece`: the Morse moves.
-/

noncomputable section

open Set
open scoped ContDiff

namespace Canon

/-- The vertical cylinder over a set of the plane. -/
def cylinderOver (U : Set (ℝ × ℝ)) : Set (EuclideanSpace ℝ (Fin 3)) := {x | (x 0, x 1) ∈ U}

namespace LinkDiagram.Drawing

variable {D D' : LinkDiagram} {L L' : Link}

/-- Two drawings agree outside the set `U`: the links have the same points over its complement,
the crossings in `s` and in `s'` are drawn in `U`, and every other crossing `c` of the first lies
outside the closure of `U` at the same place as the crossing `e c` of the second, which is outside
`s'`; each free
circle `k` of the first has a point outside `U` that the second draws on the edge or free circle
of `f k`, so the first is the side with no circle wholly over `U`. Places, not numbers, identify
crossings and circles, and only points are compared: the pieces of a movie carry the directions
by oriented slices and sweeps. -/
def AgreesOutside (V : D.Drawing L) (V' : D'.Drawing L') (U : Set (ℝ × ℝ))
    (s : Finset (Fin D.numCrossings)) (s' : Finset (Fin D'.numCrossings))
    (e : Fin D.numCrossings → Fin D'.numCrossings)
    (f : Fin D.numFreeCircles → (Fin D'.numCrossings × Fin 4) ⊕ Fin D'.numFreeCircles) : Prop :=
  (∀ c, c ∉ s → e c ∉ s' ∧ V.crossingPoint c ∉ closure U ∧
      V'.crossingPoint (e c) = V.crossingPoint c) ∧
    (∀ c ∈ s, V.crossingPoint c ∈ U) ∧ (∀ c ∈ s', V'.crossingPoint c ∈ U) ∧
    (∀ k, ∃ p p', V.LiesOn (.inr k) p ∧ V'.LiesOn (f k) p' ∧ L.shadow p.1 p.2 ∉ U ∧
      L.curve p.1 p.2 = L'.curve p'.1 p'.2) ∧
    L.image \ cylinderOver U = L'.image \ cylinderOver U

/-- The link has exactly two arcs over the closed disc, one through a point of `r` over the open
disc and the other through one of `r'`; each goes on outside the disc. The two places may be one
edge or free circle, and only those points are asked to lie on them: where no crossing is drawn
over the disc, as in a saddle piece, each arc then lies wholly on its place. -/
def HasTwoArcsOver (V : D.Drawing L) (centre : ℝ × ℝ) (radius : ℝ)
    (r r' : (Fin D.numCrossings × Fin 4) ⊕ Fin D.numFreeCircles) : Prop :=
  let X := L.image ∩ cylinderOver (roundDisc centre radius)
  ∃ p q, V.LiesOn r p ∧ V.LiesOn r' q ∧
    L.shadow p.1 p.2 ∈ openRoundDisc centre radius ∧
    L.shadow q.1 q.2 ∈ openRoundDisc centre radius ∧
    (∃ s, L.shadow p.1 s ∉ roundDisc centre radius) ∧
    (∃ s, L.shadow q.1 s ∉ roundDisc centre radius) ∧
    connectedComponentIn X (L.curve p.1 p.2) ≠ connectedComponentIn X (L.curve q.1 q.2) ∧
    X ⊆ connectedComponentIn X (L.curve p.1 p.2) ∪ connectedComponentIn X (L.curve q.1 q.2)

end LinkDiagram.Drawing

namespace LinkCobordism

variable {L₀ L₁ : Link} (T : LinkCobordism L₀ L₁)

/-- The slices of a cobordism from time `a` to time `b` form a continuous family of links that
begins with `L` and ends with `L'`, with its components followed through the family; each is the
slice as an oriented link.

-/
structure Sweep (a b : ℝ) (L L' : Link) where
  le : a ≤ b
  /-- The link at each time. -/
  link : ℝ → Link
  /-- The component that each component of `L` has become. -/
  component : ∀ τ, Fin L.numComponents ≃ Fin (link τ).numComponents
  /-- The component of `L'` that each component of `L` becomes. -/
  final : Fin L.numComponents ≃ Fin L'.numComponents
  start_eq : ∀ i s, (link a).curve (component a i) s = L.curve i s
  final_eq : ∀ i, ∃ h : CircleReparam, ∀ s,
    L'.curve (final i) (h.toFun s) = (link b).curve (component b i) s
  continuousOn : ∀ i,
    ContinuousOn (fun p : ℝ × ℝ => (link p.1).curve (component p.1 i) p.2) (Icc a b ×ˢ univ)
  continuousOn_deriv : ∀ i,
    ContinuousOn (fun p : ℝ × ℝ => deriv ((link p.1).curve (component p.1 i)) p.2)
      (Icc a b ×ˢ univ)
  isSliceAt : ∀ τ ∈ Icc a b, T.IsSliceAt τ (link τ)

variable {D D' : LinkDiagram} {L L' : Link}

/-- Between times `a` and `b` the drawing changes by an isotopy of the plane only: all slices are
drawn by the code `D`, each crossing moves continuously, and the relabelling `M` says which
crossing and free circle of the last drawing each has become.

-/
def IsPlanarIsotopyPiece (a b : ℝ) (V : D.Drawing L) (V' : D'.Drawing L')
    (M : D.Relabelling D') : Prop :=
  ∃ (γ : T.Sweep a b L L') (W : ∀ τ, D.Drawing (γ.link τ)),
    (∀ c, ContinuousOn (fun τ => (W τ).crossingPoint c) (Icc a b) ∧
      (W a).crossingPoint c = V.crossingPoint c ∧
      (W b).crossingPoint c = V'.crossingPoint (M.crossing c)) ∧
    ∀ k, (∀ τ ∈ Icc a b, ((W τ).freeCircle k).1 = γ.component τ (V.freeCircle k).1) ∧
      ((V'.freeCircle (M.circle k)).1 : Fin L'.numComponents) = γ.final (V.freeCircle k).1

/-- Between times `a` and `b` the slices are links that change only over `U`, and every component
at time `a` has a point outside the closure of `U`, so none lies wholly over it. Taken alone this
says nothing of the diagrams: a Reidemeister step adds that the move is drawn over `U`. -/
def IsLocalIsotopyPiece (a b : ℝ) (L L' : Link) (U : Set (ℝ × ℝ)) : Prop :=
  (∀ i, ∃ s, L.shadow i s ∉ closure U) ∧
    ∃ γ : T.Sweep a b L L', ∀ τ ∈ Icc a b,
      (γ.link τ).image \ cylinderOver U = L.image \ cylinderOver U

/-- Over the closed disc between the two times the time has one critical point on the surface,
and it is non-degenerate: a single handle is added there. -/
def HasOneCriticalPointOver (a b : ℝ) (centre : ℝ × ℝ) (radius : ℝ) : Prop :=
  ∃ p, T.IsNondegenerateCriticalPoint p ∧
    p.1 ∈ cylinderOver (roundDisc centre radius) ∧ p.2 ∈ Icc a b ∧
    ∀ q, T.IsCriticalPoint q → q.1 ∈ cylinderOver (roundDisc centre radius) → q.2 ∈ Icc a b →
      q = p

/-- Between times `a` and `b` the surface is constant outside a round disc times space, where its
slices are the link `L`, and over the closed disc it is a disc on which the height is a smooth
function of the place in the plane and the time, so that it projects to both as an embedded surface,
and the time has one critical point on it, non-degenerate: one handle is added. Circle and saddle
pieces say which links the disc joins. -/
def IsHandlePiece (a b : ℝ) (L : Link) (centre : ℝ × ℝ) (radius : ℝ) : Prop :=
  let piece : Set (EuclideanSpace ℝ (Fin 3) × ℝ) :=
    {q ∈ T.carrier | q.1 ∈ cylinderOver (roundDisc centre radius) ∧ q.2 ∈ Icc a b}
  0 < radius ∧
    (∀ τ ∈ Icc a b, T.slice τ \ cylinderOver (openRoundDisc centre radius) =
      L.image \ cylinderOver (openRoundDisc centre radius)) ∧
    (∃ height : (ℝ × ℝ) × ℝ → ℝ, ContDiff ℝ ∞ height ∧
      ∀ q ∈ piece, q.1 2 = height ((q.1 0, q.1 1), q.2)) ∧
    Nonempty (piece ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
    T.HasOneCriticalPointOver a b centre radius

/-- A birth or a death, seen between times `a` and `b`: `V` draws the smaller diagram, whose link
misses a closed disc, and `V'` the one with one more circle, the last, which is drawn inside;
the surface there is a handle, and the two drawings agree outside; they draw the slices at the two
times.

-/
def IsCirclePiece (a b : ℝ) (V : D.Drawing L) (V' : D.addCircle.Drawing L') : Prop :=
  (T.IsSliceAt a L ∧ T.IsSliceAt b L' ∨ T.IsSliceAt a L' ∧ T.IsSliceAt b L) ∧
  ∃ centre radius, T.IsHandlePiece a b L centre radius ∧
    (∀ i s, L.shadow i s ∉ roundDisc centre radius) ∧
    V.AgreesOutside V' (openRoundDisc centre radius) ∅ ∅ (fun c => c)
      (fun k => .inr (k.castSucc : Fin (D.numFreeCircles + 1))) ∧
    ∀ s, L'.shadow (V'.freeCircle (Fin.last D.numFreeCircles)).1 s ∈ openRoundDisc centre radius

/-- A saddle along the band `band` from the slice at time `a`, drawn by `V`, to that at time `b`,
drawn by `V'`: over a closed disc without crossings both drawings have two arcs, through the ends
of the band before and through its sides after, the surface there is a handle whose critical point
is neither a maximum nor a minimum of the time, and the two drawings agree outside.
-/
def IsSaddlePiece (a b : ℝ) (band : D.SaddleBand) (V : D.Drawing L)
    (V' : (D.saddle band).Drawing L') : Prop :=
  (T.IsSliceAt a L ∧ T.IsSliceAt b L') ∧
  ∃ centre radius, T.IsHandlePiece a b L centre radius ∧
    (∀ c, V.crossingPoint c ∉ roundDisc centre radius ∧
      V'.crossingPoint c ∉ roundDisc centre radius) ∧
    V.AgreesOutside V' (openRoundDisc centre radius) ∅ ∅ (fun c => c)
      (fun k => band.point (.inr k)) ∧
    V.HasTwoArcsOver centre radius band.ends.1 band.ends.2 ∧
    V'.HasTwoArcsOver centre radius band.newEnds.1 band.newEnds.2 ∧
    ∀ p, T.IsCriticalPoint p → p.1 ∈ cylinderOver (roundDisc centre radius) → p.2 ∈ Icc a b →
      ¬ IsLocalExtrOn (fun q => q.2) T.carrier p

end LinkCobordism

end Canon
