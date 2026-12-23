/-
The attaching sphere and the belt sphere of the handle attached by a surgery.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Attaching sphere and belt sphere

A surgery on a manifold `M` of dimension `k + m` is prescribed by a framed `k`-sphere, a map
`S` from the product `S^k × D^m` of the unit sphere of `ℝ^(k+1)` and the closed unit ball of
`ℝ^m` into `M`.  The surgery takes the image of `S^k × int D^m` out of `M` and puts
`D^(k+1) × S^(m-1)` in its place, each point `(u, v)` of `S^k × S^(m-1)` being glued to the point
`S (u, v)` of what is left of `M`.  Two spheres record the handle `D^(k+1) × D^m` which this
attaches: the image in `M` of the sphere `S^k × {0}` bounding the core `D^(k+1) × {0}` of the
handle, and the sphere `{0} × S^(m-1)` bounding its cocore `{0} × D^m`, at the centre of the new
piece.

## Main definitions

* `Surgery.attachingSphere S`: the subset `S (S^k × {0})` of `M`.
* `Surgery.Result S`: the space `M(S)` which the surgery along `S` makes out of `M`, with the two
  maps `Surgery.Result.ofRemainder S` and `Surgery.Result.handle S` of its two pieces into it.
* `Surgery.beltSphere S`: the subset `{0} × S^(m-1)` of `M(S)`.
-/

open Set Metric

namespace Surgery

variable {M : Type*} {k m : ℕ}

/-- The *attaching sphere* `a(S)` of the handle attached by the surgery along a framed
`k`-sphere `S : S^k × D^m → M`: the image `S (S^k × {0})` in `M` of the core sphere, the
product of the sphere `S^k` with the centre `0` of the ball `D^m`.

See more: beke-hayden-tour-dimension-four p.2
Convention: `S^k` is the unit sphere of `ℝ^(k+1)`, `D^m` the closed unit ball of `ℝ^m`, and `m` stands for the difference `n - k` of the source, so that `M` has dimension `k + m` there; the subset is defined for every map `S` into every type `M`, the source taking an orientation-reversing embedding into an oriented smooth manifold, and neither the orientations nor the smooth structures enter it. -/
def attachingSphere (S : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ×
    closedBall (0 : EuclideanSpace ℝ (Fin m)) 1 → M) : Set M :=
  S '' {p | (p.2 : EuclideanSpace ℝ (Fin m)) = 0}

/-- What a surgery along `S : S^k × D^m → M` leaves of `M`: the complement of the image of
`S^k × int D^m`, the product of the sphere with the open unit ball.  This image is the interior
of the image of `S` whenever `S` extends to an open embedding of `S^k × ℝ^m`. -/
def remainder (S : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ×
    closedBall (0 : EuclideanSpace ℝ (Fin m)) 1 → M) : Set M :=
  (S '' {p | ‖(p.2 : EuclideanSpace ℝ (Fin m))‖ < 1})ᶜ

/-- The gluing of a surgery along `S : S^k × D^m → M`: a point `(u, v)` of the part
`S^k × S^(m-1)` of the new piece `D^(k+1) × S^(m-1)` is attached to the point `S (u, v)` of the
remainder of `M`. -/
def Glue (S : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ×
    closedBall (0 : EuclideanSpace ℝ (Fin m)) 1 → M)
    (a b : remainder S ⊕ closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ×
      sphere (0 : EuclideanSpace ℝ (Fin m)) 1) : Prop :=
  ∃ (u : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)
    (v : sphere (0 : EuclideanSpace ℝ (Fin m)) 1)
    (h : S (u, ⟨v, sphere_subset_closedBall v.2⟩) ∈ remainder S),
    a = Sum.inl ⟨S (u, ⟨v, sphere_subset_closedBall v.2⟩), h⟩ ∧
      b = Sum.inr (⟨u, sphere_subset_closedBall u.2⟩, v)

/-- The result `M(S)` of the surgery on `M` along `S : S^k × D^m → M`: the disjoint union of
the remainder of `M` and of `D^(k+1) × S^(m-1)`, with each point `(u, v)` of `S^k × S^(m-1)`
identified with `S (u, v)`.  When `M` is a topological space it carries the quotient topology of
the disjoint union. -/
abbrev Result (S : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ×
    closedBall (0 : EuclideanSpace ℝ (Fin m)) 1 → M) : Type _ :=
  Quot (Glue S)

/-- The map of the remainder of `M` into the result `M(S)` of the surgery along `S`. -/
def Result.ofRemainder (S : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ×
    closedBall (0 : EuclideanSpace ℝ (Fin m)) 1 → M) (x : remainder S) : Result S :=
  Quot.mk _ (Sum.inl x)

/-- The map of the new piece `D^(k+1) × S^(m-1)` into the result `M(S)` of the surgery along
`S`. -/
def Result.handle (S : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ×
    closedBall (0 : EuclideanSpace ℝ (Fin m)) 1 → M)
    (q : closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ×
      sphere (0 : EuclideanSpace ℝ (Fin m)) 1) : Result S :=
  Quot.mk _ (Sum.inr q)

/-- The *belt sphere* `b(S)` of the handle attached by the surgery along a framed `k`-sphere
`S : S^k × D^m → M`: the sphere `{0} × S^(m-1)` at the centre `0` of the ball `D^(k+1)`, in the
piece `D^(k+1) × S^(m-1)` which the surgery glues in, as a subset of the result `M(S)`.

See more: beke-hayden-tour-dimension-four p.2
Convention: `M(S)` is `Surgery.Result S`, the remainder of `M` (the complement of the image of `S^k × int D^m`, which is the interior of the image of `S` whenever `S` extends to an open embedding of `S^k × ℝ^m`, a tubular neighbourhood of the sphere) with `D^(k+1) × S^(m-1)` glued in along `S` on `S^k × S^(m-1)`, as a topological space; the smoothing of the corners of the source concerns the smooth structure of `M(S)` alone, and the subset is defined for every map `S` into every type `M`, with `m` for `n - k`. -/
def beltSphere (S : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ×
    closedBall (0 : EuclideanSpace ℝ (Fin m)) 1 → M) : Set (Result S) :=
  Result.handle S '' {q | (q.1 : EuclideanSpace ℝ (Fin (k + 1))) = 0}

end Surgery
