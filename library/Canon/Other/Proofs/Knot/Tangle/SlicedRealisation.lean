import Canon.Other.Proofs.Manifold.EmbeddedRibbonGraph
import Canon.Other.Proofs.Knot.Tangle.Sliced
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The graph in space drawn by a sliced diagram

The `k`-th slice of a sliced diagram occupies the layer `k ≤ z ≤ k + 1` of space, the end number
`j`, counted from one, of a horizontal line lies at `x = j`, and the diagram is seen from the
side of negative `y`, with `x` to the right and `z` upwards. Strands lie in the plane `y = 0`,
except that the upper strand of a crossing bulges towards the eye. All pieces are vertical and
flat at their ends, so that they fit together smoothly.

## Main definitions

* `Canon.SlicedTangle.drawnStrands`, `Canon.SlicedTangle.drawnCoupons`: what a diagram draws.
* `Canon.EmbeddedRibbonGraph.drawnStrands`, `Canon.EmbeddedRibbonGraph.drawnCoupons`: what a graph
  in space covers.
* `Canon.planeFraming`: the framing parallel to the plane of the diagram.
-/

noncomputable section

open Set
open scoped Manifold ContDiff Real

namespace Canon

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- The vector at right angles to `v` in the `xz`-plane, to its left seen from negative `y`. -/
def planeFraming (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) := !₂[-(v 2), 0, v 0]

/-- The unit vector in the direction of `v`. -/
def directionOf (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) := ‖v‖⁻¹ • v

namespace SlicedTangle

/-- The step from `0` to `1` on the unit interval that is flat at both ends. -/
def swell (t : ℝ) : ℝ := Real.smoothTransition ((1 - Real.cos (π * t)) / 2)

/-- An upward piece in the layer above height `k` from `x = a` to `x = b`, with the depth `y`. -/
def risingCurve (k a b : ℝ) (y : ℝ → ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[a + (b - a) * swell t, y t, k + t]

/-- The bulge of the upper strand of a crossing. -/
def overDepth (t : ℝ) : ℝ := -swell (2 * t)

/-- A minimum in the layer above height `k`, run from its left end `x = a` to the right one. -/
def cupCurve (k a t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[a + swell t, 0, k + 1 - Real.sin (π * t) / 4]

/-- A maximum in the layer above height `k`, run from its left end `x = a` to the right one. -/
def capCurve (k a t : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[a + swell t, 0, k + Real.sin (π * t) / 4]

/-- The square of a coupon in the layer above height `k` with `l` strands to its left. -/
def couponBox (k l : ℝ) (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[l + 1 / 4 + p.1 / 2, 0, k + 1 / 3 + p.2 / 3]

/-- A piece of strand with the colour of the end `a`, given as it runs when `a` points up. -/
def orientPiece (a : TangleEnd κ) (γ : ℝ → EuclideanSpace ℝ (Fin 3)) :
    κ × (ℝ → EuclideanSpace ℝ (Fin 3)) :=
  (a.1, if a.2 then γ else fun t => γ (1 - t))

/-- The pieces of strands in an elementary tangle in the layer above height `k`, with `l` strands
to its left: a minimum with an upward left end is run from right to left, and the legs of a coupon
fill the lowest and the highest third of the layer. -/
def Generator.pieces (k l : ℝ) : Generator κ Coupon → List (κ × (ℝ → EuclideanSpace ℝ (Fin 3)))
  | .crossing a b o =>
    [orientPiece a (risingCurve k (l + 1) (l + 2) (if o then overDepth else 0)),
      orientPiece b (risingCurve k (l + 2) (l + 1) (if o then 0 else overDepth))]
  | .cup a => [orientPiece a.flip (cupCurve k (l + 1))]
  | .cap a => [orientPiece a (capCurve k (l + 1))]
  | @Generator.coupon _ _ s t _ =>
    s.mapIdx (fun j a => orientPiece a fun u =>
        !₂[l + (j + 1) + (l + 1 / 4 + ((j + 1 : ℝ) / (s.length + 1)) / 2 - (l + (j + 1))) * swell u,
          0, k + u / 3]) ++
      t.mapIdx fun j a => orientPiece a fun u =>
        !₂[l + 1 / 4 + ((j + 1 : ℝ) / (t.length + 1)) / 2 +
            (l + (j + 1) - (l + 1 / 4 + ((j + 1 : ℝ) / (t.length + 1)) / 2)) * swell u,
          0, k + 2 / 3 + u / 3]

/-- The pieces of strands in the `k`-th slice of a diagram. -/
def Slice.pieces (k : ℕ) (x : Slice κ Coupon) : List (κ × (ℝ → EuclideanSpace ℝ (Fin 3))) :=
  x.left.mapIdx (fun j a => orientPiece a (risingCurve k (j + 1) (j + 1) 0)) ++
    x.gen.pieces k x.left.length ++
      x.right.mapIdx fun j a => orientPiece a
        (risingCurve k (x.left.length + x.gen.src.length + (j + 1))
          (x.left.length + x.gen.tgt.length + (j + 1)) 0)

variable {s t : List (TangleEnd κ)} (d : SlicedTangle κ Coupon s t)

/-- All pieces of strands drawn by a diagram; one without slices draws vertical strands in one
layer. -/
def pieces : List (κ × (ℝ → EuclideanSpace ℝ (Fin 3))) :=
  if d.slices.isEmpty then
    s.mapIdx fun j a => orientPiece a (risingCurve 0 (j + 1) (j + 1) 0)
  else (d.slices.mapIdx Slice.pieces).flatten

theorem pieces_of_closed (d : SlicedTangle κ Coupon [] t) :
    d.pieces = (d.slices.mapIdx Slice.pieces).flatten := by
  cases h : d.slices <;> simp [pieces, h]

/-- What the strands of the diagram draw in space: each point of a strand with the colour of the
strand and its direction there.

-/
def drawnStrands : Set (κ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :=
  {q | ∃ γ ∈ d.pieces, ∃ u ∈ Icc (0 : ℝ) 1, q = (γ.1, γ.2 u, directionOf (deriv γ.2 u))}

/-- The coupons that the diagram draws: for each, what it carries and the point of space at each
parameter of its square, which lies in the plane of the diagram with its bottom side below.

-/
def drawnCoupons : Set (CouponLabel κ Coupon × ((Icc (0 : ℝ × ℝ) 1 : Set (ℝ × ℝ)) →
    EuclideanSpace ℝ (Fin 3))) :=
  {q | ∃ (k : ℕ) (x : Slice κ Coupon), d.slices[k]? = some x ∧
    x.gen = .coupon q.1.box ∧ ∀ p, q.2 p = couponBox k x.left.length p}

end SlicedTangle

namespace EmbeddedRibbonGraph

variable (T : EmbeddedRibbonGraph κ Coupon (𝓡 3) (EuclideanSpace ℝ (Fin 3)))

/-- What the strands of a graph in space cover: each point with the colour of its strand and the
direction of the strand there. -/
def drawnStrands : Set (κ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :=
  {q | ∃ e, ∃ t ∈ T.domain e, q = (T.strandColour e, T.curve e t, directionOf (T.velocity e t))}

/-- The coupons of a graph in space, each with what it carries. -/
def drawnCoupons : Set (CouponLabel κ Coupon × ((Icc (0 : ℝ × ℝ) 1 : Set (ℝ × ℝ)) →
    EuclideanSpace ℝ (Fin 3))) :=
  range fun c => (T.label c, fun p => T.coupon c p)

/-- The graph is framed parallel to the plane of the diagram. -/
def IsPlaneFramed : Prop :=
  ∀ e, ∀ t ∈ T.domain e, (T.band e t).2 = planeFraming (T.velocity e t)

end EmbeddedRibbonGraph

end Canon

end
