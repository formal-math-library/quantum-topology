import Canon.Other.Proofs.FiniteType.SingularKnot
import Canon.Other.Proofs.Knot.Tangle.Basic

/-!
# String links and their finite type invariants

A string link is a tangle without circles whose strands join each bottom point to the top point
above it. Allowing transverse double points gives singular string links, and resolving them
gives the finite type invariants of string links, as for knots. These are the classical string
links, over the disc; string links over other surfaces, with their composition, are
`SurfaceStringLink`, of which these are the case of the plane with the points `(i + 1, 0)`.
-/

noncomputable section

open scoped ContDiff
open Function

namespace Canon

/-- A tangle is a string link when it has no circles and each bottom point is the initial end of
an arc whose final end is the top point in the same position. This is the oriented notion: the
strands run from the bottom points to the top ones, and the tangle lies in the slab `ℝ² × [0, 1]`,
the cylinder over an open disc up to diffeomorphism.

-/
def Tangle.IsStringLink {m : ℕ} (T : Tangle m m) : Prop :=
  T.numCircles = 0 ∧ ∀ i : Fin m, ∃ a : Fin T.numArcs,
    T.endpoint (a, 0) = Sum.inl i ∧ T.endpoint (a, 1) = Sum.inr i

/-- A string link on `m` strands in the slab `ℝ² × [0, 1]`, the cylinder over an open disc up to
diffeomorphism: a tangle made of `m` arcs, the `i`-th running from the `i`-th bottom point to the
top point straight above it. These are the
string links over the disc; over an arbitrary surface they are `SurfaceStringLink`.

-/
def StringLink (m : ℕ) : Type := {T : Tangle m m // T.IsStringLink}

namespace StringLink

variable {m : ℕ}

/-- The strand of a string link that starts at the `i`-th bottom point. -/
def strand (L : StringLink m) (i : Fin m) : ℝ → EuclideanSpace ℝ (Fin 3) :=
  L.1.arc (L.1.endpoint.symm (Sum.inl i)).1

/-- Two string links are isotopic when they are isotopic as tangles: by an ambient isotopy fixing
everything outside the open slab. -/
protected def setoid (m : ℕ) : Setoid (StringLink m) :=
  (Tangle.isotopySetoid m m).comap Subtype.val

end StringLink

/-- String links on `m` strands up to isotopy fixing the boundary.
-/
def StringLinkType (m : ℕ) : Type := Quotient (StringLink.setoid m)

/-- The isotopy class of a string link.
-/
def StringLink.type {m : ℕ} (L : StringLink m) : StringLinkType m :=
  Quotient.mk (StringLink.setoid m) L

/-- A singular string link on `m` strands: `m` smooth arcs in the slab with nowhere vanishing
velocity, the `i`-th running from the `i`-th bottom point to the top point above it and vertical
near its ends, whose only intersections are finitely many transverse double points.

-/
structure SingularStringLink (m : ℕ) where
  /-- The arcs. -/
  toFun : Fin m → ℝ → EuclideanSpace ℝ (Fin 3)
  smooth : ∀ i, ContDiff ℝ ∞ (toFun i)
  deriv_ne_zero : ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) 1, deriv (toFun i) t ≠ 0
  map_zero : ∀ i, toFun i 0 = tangleBoundaryPoint (m := m) (Sum.inl i)
  map_one : ∀ i, toFun i 1 = tangleBoundaryPoint (n := m) (Sum.inr i)
  mem_slab : ∀ i, ∀ t ∈ Set.Ioo (0 : ℝ) 1, toFun i t 2 ∈ Set.Ioo (0 : ℝ) 1
  vertical_near_ends : ∀ i, ∃ δ > (0 : ℝ), ∀ t ∈ Set.Icc (0 : ℝ) 1, t < δ ∨ 1 - δ < t →
    toFun i t 0 = (i : ℝ) + 1 ∧ toFun i t 1 = 0
  eq_or_eq : ∀ p q r : Fin m × Set.Icc (0 : ℝ) 1, toFun p.1 p.2 = toFun q.1 q.2 →
    toFun p.1 p.2 = toFun r.1 r.2 → p = q ∨ p = r ∨ q = r
  transverse : ∀ p q : Fin m × Set.Icc (0 : ℝ) 1, toFun p.1 p.2 = toFun q.1 q.2 → p ≠ q →
    LinearIndependent ℝ ![deriv (toFun p.1) p.2, deriv (toFun q.1) q.2]
  finite_doublePoints : {x | ∃ p q : Fin m × Set.Icc (0 : ℝ) 1,
    p ≠ q ∧ toFun p.1 p.2 = x ∧ toFun q.1 q.2 = x}.Finite

namespace SingularStringLink

variable {m : ℕ}

/-- The double points of a singular string link. -/
def doublePoints (S : SingularStringLink m) : Finset (EuclideanSpace ℝ (Fin 3)) :=
  S.finite_doublePoints.toFinset

/-- `S.IsResolvingFamily ε H` says that `H` starts at `S`, stands still near the ends of the
arcs, consists of string links at the times in `(0, 1]`, and moves the two branches through each
double point `x` apart, at first order, so that they form a crossing of sign `ε x`. -/
def IsResolvingFamily (S : SingularStringLink m) (ε : S.doublePoints → ℤˣ)
    (H : ℝ → Fin m → ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  (∀ i, ContDiff ℝ ∞ (uncurry fun u t => H u i t)) ∧
    (∀ i, ∀ t ∈ Set.Icc (0 : ℝ) 1, H 0 i t = S.toFun i t) ∧
    (∃ δ > (0 : ℝ), ∀ i, ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, t < δ ∨ 1 - δ < t →
      H u i t = S.toFun i t) ∧
    (∀ u ∈ Set.Ioc (0 : ℝ) 1, ∃ L : StringLink m,
      ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) 1, L.strand i t = H u i t) ∧
    ∀ (x : S.doublePoints) (p q : Fin m × Set.Icc (0 : ℝ) 1),
      S.toFun p.1 p.2 = x → S.toFun q.1 q.2 = x → p ≠ q →
        0 < ((ε x : ℤ) : ℝ) * tripleProduct (deriv (S.toFun p.1) p.2) (deriv (S.toFun q.1) q.2)
          (deriv (fun u => H u p.1 p.2 - H u q.1 q.2) 0)

/-- `S.IsResolution ε k` says that `k` is the class of the string link obtained from `S` by
resolving every double point `x` into a crossing of sign `ε x`.

-/
def IsResolution (S : SingularStringLink m) (ε : S.doublePoints → ℤˣ)
    (k : StringLinkType m) : Prop :=
  ∃ H, S.IsResolvingFamily ε H ∧ ∃ L : StringLink m,
    (∀ i, ∀ t ∈ Set.Icc (0 : ℝ) 1, L.strand i t = H 1 i t) ∧ L.type = k

end SingularStringLink

open scoped Classical in
/-- An invariant of string links with values in an abelian group has order at most `n` if on
every singular string link with more than `n` double points the sum of its values over all
resolutions, each times the product of its signs, vanishes.

-/
def IsStringLinkVassiliev {m : ℕ} {A : Type*} [AddCommGroup A] (n : ℤ)
    (v : StringLinkType m → A) : Prop :=
  ∀ S : SingularStringLink m, n < S.doublePoints.card →
    ∀ K : (S.doublePoints → ℤˣ) → StringLinkType m, (∀ ε, S.IsResolution ε (K ε)) →
      ∑ ε : S.doublePoints → ℤˣ, ((∏ x, ε x : ℤˣ) : ℤ) • v (K ε) = 0

end Canon
