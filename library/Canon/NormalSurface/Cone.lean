/-
Haken's normal cone of a triangulation and its vertex solutions,
after Hass–Lagarias–Pippenger, Sections 5 and 6.
-/
import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
import Mathlib.Geometry.Convex.Cone.Face.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Real.Basic

/-!
# The Haken normal cone

Let `K` be a simplicial complex on the vertices `Fin n`.  Its tetrahedra are the faces with four
vertices.  A normal surface meets each tetrahedron in discs of seven types, and is recorded by
the number of discs of each type in each tetrahedron: a vector indexed by
`{s // s ∈ K ∧ s.card = 4} × Fin 7`.

The vertices of a tetrahedron are ranked `0, 1, 2, 3` in increasing order.  A disc type is given
by the set of vertices on one side of the disc:

* type `k` with `k < 4`: the triangle cutting off the vertex of rank `k`;
* types `4, 5, 6`: the quadrilateral separating the vertices of rank `0, 1`, resp. `0, 2`,
  resp. `0, 3`, from the other two.

## Main definitions

* `NormalSurface.hakenCone K`: the cone of the nonnegative real vectors that satisfy the matching
  equations of `K`.
* `NormalSurface.IsMinimalVertexSolution C v`: the integral vector `v` is the least nonzero
  integral point of an extreme ray of the cone `C`.
-/

open Finset

namespace NormalSurface

variable {n : ℕ}

/-- The table of the seven disc types, as sets of ranks: the four vertex triangles, then the three
quadrilaterals, each named by its side that holds the vertex of rank `0`. -/
def cutRanks : Fin 7 → Finset ℕ :=
  ![{0}, {1}, {2}, {3}, {0, 1}, {0, 2}, {0, 3}]

/-- The vertices of `s` on the marked side of a disc of type `k`: those whose rank in `s`, the
number of smaller vertices of `s`, is listed in the table at `k`. -/
def discCut (s : Finset (Fin n)) (k : Fin 7) : Finset (Fin n) :=
  s.filter fun v => (s.filter fun w => w < v).card ∈ cutRanks k

/-- The number of normal arcs that cut off the corner `u` of the triangle `F`, on the discs that
`x` counts in the tetrahedron `s`: the sum of `x (s, k)` over the disc types `k` of `s` whose two
sides separate `u` from the other two vertices of `F`. -/
def arcCount {R : Type*} [AddCommMonoid R] (K : AbstractSimplicialComplex (Fin n))
    (x : {s : Finset (Fin n) // s ∈ K ∧ s.card = 4} × Fin 7 → R)
    (s : {s : Finset (Fin n) // s ∈ K ∧ s.card = 4}) (F : Finset (Fin n)) (u : Fin n) : R :=
  ∑ k : Fin 7, if discCut s.1 k ∩ F = {u} ∨ F \ discCut s.1 k = {u} then x (s, k) else 0

/-- The matching conditions on a vector `x` of disc counts: whenever a triangle `F` is a face of
the tetrahedra `s` and `s'`, the discs of `s` and the discs of `s'` have equally many arcs cutting
off each corner of `F`. -/
def IsMatching {R : Type*} [AddCommMonoid R] (K : AbstractSimplicialComplex (Fin n))
    (x : {s : Finset (Fin n) // s ∈ K ∧ s.card = 4} × Fin 7 → R) : Prop :=
  ∀ s s' : {s : Finset (Fin n) // s ∈ K ∧ s.card = 4}, ∀ F : Finset (Fin n), F.card = 3 →
    F ⊆ s.1 → F ⊆ s'.1 → ∀ u ∈ F, arcCount K x s F u = arcCount K x s' F u

theorem arcCount_add {R : Type*} [AddCommMonoid R] (K : AbstractSimplicialComplex (Fin n))
    (x y : {s : Finset (Fin n) // s ∈ K ∧ s.card = 4} × Fin 7 → R)
    (s : {s : Finset (Fin n) // s ∈ K ∧ s.card = 4}) (F : Finset (Fin n)) (u : Fin n) :
    arcCount K (x + y) s F u = arcCount K x s F u + arcCount K y s F u := by
  unfold arcCount
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> simp

theorem arcCount_smul (K : AbstractSimplicialComplex (Fin n)) (c : ℝ)
    (x : {s : Finset (Fin n) // s ∈ K ∧ s.card = 4} × Fin 7 → ℝ)
    (s : {s : Finset (Fin n) // s ∈ K ∧ s.card = 4}) (F : Finset (Fin n)) (u : Fin n) :
    arcCount K (c • x) s F u = c * arcCount K x s F u := by
  unfold arcCount
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> simp

/-- The Haken normal cone of `K`: the real vectors of disc counts that are nonnegative and satisfy
the matching conditions.

See more: hass-lagarias-pippenger-complexity p.12; hass-lagarias-pippenger-complexity p.15
Convention: coordinates are indexed by the pairs of a tetrahedron and a number below 7, the disc types being numbered as in the table `cutRanks`. -/
def hakenCone (K : AbstractSimplicialComplex (Fin n)) :
    PointedCone ℝ ({s : Finset (Fin n) // s ∈ K ∧ s.card = 4} × Fin 7 → ℝ) where
  carrier := {x | (∀ i, 0 ≤ x i) ∧ IsMatching K x}
  add_mem' := by
    rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
    refine ⟨fun i => add_nonneg (hx i) (hy i), fun s s' F hF hs hs' u hu => ?_⟩
    rw [arcCount_add, arcCount_add, hx' s s' F hF hs hs' u hu, hy' s s' F hF hs hs' u hu]
  zero_mem' := ⟨fun i => le_rfl, fun s s' F _ _ _ u _ => by simp [arcCount]⟩
  smul_mem' := by
    rintro ⟨c, hc⟩ x ⟨hx, hx'⟩
    refine ⟨fun i => mul_nonneg hc (hx i), fun s s' F hF hs hs' u hu => ?_⟩
    change arcCount K (c • x) s F u = arcCount K (c • x) s' F u
    rw [arcCount_smul, arcCount_smul, hx' s s' F hF hs hs' u hu]

/-- The integral vector `v` is a minimal vertex solution of the cone `C`: it is not zero, the ray
that it spans is a face of `C`, and every integral point of that ray is a multiple of `v` by a
natural number.

See more: hass-lagarias-pippenger-complexity p.15; hass-lagarias-pippenger-complexity p.16 -/
def IsMinimalVertexSolution {ι : Type*} (C : PointedCone ℝ (ι → ℝ)) (v : ι → ℤ) : Prop :=
  v ≠ 0 ∧ (PointedCone.hull ℝ {fun i => (v i : ℝ)}).IsFaceOf C ∧
    ∀ w : ι → ℤ, (fun i => (w i : ℝ)) ∈ PointedCone.hull ℝ {fun i => (v i : ℝ)} →
      ∃ m : ℕ, w = m • v

end NormalSurface
