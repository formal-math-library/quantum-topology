/-
Lattices with an alternating unimodular form, adjacency and transports along adjacent vectors.
-/
import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.Algebra.Group.Basic
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Unimodular adjacency

For an alternating form `ω` on an abelian group `V` two vectors are adjacent when their product is
`1` or `-1`.  A transport assigns an element of a group to each pair of adjacent vectors, the
inverse to the opposite pair, and composes along small triangles: those in which the third vector
differs from a combination of the first two by zero or a primitive vector orthogonal to both.

## Main definitions

* `StableMappingClass.Unimodular.Adj`: adjacency.
* `StableMappingClass.Unimodular.IsLattice`: an alternating form in which every vector is a
  multiple of a primitive one.
* `StableMappingClass.Unimodular.IsTransport`: a transport.
-/

namespace StableMappingClass.Unimodular

variable {V G : Type*} [AddCommGroup V] [Group G] {ω : LinearMap.BilinForm ℤ V}

/-- Two vectors are adjacent when their product is `1` or `-1`. -/
def Adj (ω : LinearMap.BilinForm ℤ V) (x y : V) : Prop := ω x y = 1 ∨ ω x y = -1

/-- A vector is primitive when some vector has product one with it. -/
def IsPrimitive (ω : LinearMap.BilinForm ℤ V) (x : V) : Prop := ∃ w, ω x w = 1

/-- An alternating form in which every vector other than zero is a positive multiple of a
primitive one. -/
structure IsLattice (ω : LinearMap.BilinForm ℤ V) : Prop where
  alt : ∀ x, ω x x = 0
  divides : ∀ r, r ≠ 0 → ∃ (d : ℤ) (u : V), 0 < d ∧ r = d • u ∧ IsPrimitive ω u

/-- A triangle whose third vertex differs from a combination of the first two by a vector
orthogonal to both that is zero or primitive. -/
def IsSmallTriangle (ω : LinearMap.BilinForm ℤ V) (x y z : V) : Prop :=
  Adj ω x y ∧ Adj ω y z ∧ Adj ω x z ∧
    ∃ (s t : ℤ) (r : V), z = s • x + t • y + r ∧ ω x r = 0 ∧ ω y r = 0 ∧
      (r = 0 ∨ IsPrimitive ω r)

/-- A group-valued function on adjacent pairs that inverts with the pair and composes along small
triangles. -/
structure IsTransport (ω : LinearMap.BilinForm ℤ V) (τ : V → V → G) : Prop where
  inv : ∀ x y, Adj ω x y → τ y x = (τ x y)⁻¹
  small : ∀ x y z, IsSmallTriangle ω x y z → τ x y * τ y z = τ x z

namespace IsLattice

variable (h : IsLattice ω)
include h

/-- The form is antisymmetric. -/
theorem swap (x y : V) : ω y x = -ω x y := by
  have := h.alt (x + y)
  simp only [map_add, LinearMap.add_apply, h.alt x, h.alt y] at this
  linarith

/-- Adjacency is symmetric. -/
theorem adj_symm {x y : V} (hxy : Adj ω x y) : Adj ω y x := by
  rcases hxy with hxy | hxy <;> simp [Adj, h.swap x y, hxy]

end IsLattice

/-- The first end of an adjacent pair is primitive. -/
theorem Adj.isPrimitive {x y : V} (hxy : Adj ω x y) : IsPrimitive ω x := by
  rcases hxy with hxy | hxy
  · exact ⟨y, hxy⟩
  · exact ⟨-y, by simp [hxy]⟩

/-- The square of the product of adjacent vectors is one. -/
theorem Adj.mul_self {x y : V} (h : Adj ω x y) : ω x y * ω x y = 1 := by
  rcases h with h | h <;> simp [h]

/-- A product of absolute value one means adjacency. -/
theorem adj_iff_natAbs {x y : V} : Adj ω x y ↔ (ω x y).natAbs = 1 := by
  rw [Int.natAbs_eq_iff]; simp [Adj]

/-- Adjacency to the opposite vector. -/
theorem Adj.neg_right {x y : V} (h : Adj ω x y) : Adj ω x (-y) := by
  rcases h with h | h <;> simp [Adj, h]

/-- The negative of a primitive vector is primitive. -/
theorem IsPrimitive.neg {x : V} (h : IsPrimitive ω x) : IsPrimitive ω (-x) := by
  obtain ⟨w, hw⟩ := h
  exact ⟨-w, by simp [hw]⟩

end StableMappingClass.Unimodular
