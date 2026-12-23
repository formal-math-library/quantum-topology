/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Topology.PiecewiseLinear.Pachner
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Analysis.Convex.StdSimplex

/-!
# Functions in general position to a gluing

A function on the space of a gluing is in general position when it has no zero at a vertex,
changes its sign at every zero on an edge, and near every zero on a face has one positive and one
negative side there.  Its zeros then trace a pattern on the faces.

* `NormalSurfaces.Haken.readTetrahedron`: a function read on one tetrahedron.
* `NormalSurfaces.Haken.faceSide`: the part of a face where it takes values in a set.
* `NormalSurfaces.Haken.IsInGeneralPosition`: general position.
* `NormalSurfaces.Haken.HasObstructedHom`: a homomorphism to a finite commutative group does not
  lift, which excludes free fundamental groups.

This file contains auxiliary definitions only.
-/

open Set Topology

namespace NormalSurfaces.Haken

variable {τ : Type} {g : TetrahedralGluing τ}

/-- A function on the space of a gluing, read on one tetrahedron. -/
def readTetrahedron (f : g.space → ℝ) (t : τ) (z : stdSimplex ℝ (Fin 4)) : ℝ :=
  f (Quot.mk _ ⟨t, z⟩)

/-- The point of the edge from the corner `x` to the corner `y` at the parameter `s`, which is
clamped to the unit interval. -/
noncomputable def edgeParam (x y : Fin 4) (s : ℝ) : stdSimplex ℝ (Fin 4) :=
  ⟨(1 - (projIcc 0 1 zero_le_one s : ℝ)) • Pi.single x 1 +
      (projIcc 0 1 zero_le_one s : ℝ) • Pi.single y 1,
    convex_stdSimplex ℝ (Fin 4) (single_mem_stdSimplex ℝ x) (single_mem_stdSimplex ℝ y)
      (sub_nonneg.2 (projIcc 0 1 zero_le_one s).2.2) (projIcc 0 1 zero_le_one s).2.1
      (sub_add_cancel _ _)⟩

/-- The points of a face at which the function takes values in `A`. -/
def faceSide (f : g.space → ℝ) (φ : τ × Fin 4) (A : Set ℝ) : Set (stdSimplex ℝ (Fin 4)) :=
  {z | (z : Fin 4 → ℝ) φ.2 = 0 ∧ readTetrahedron f φ.1 z ∈ A}

/-- General position to the tetrahedra: no zero at a vertex, a change of the sign at every zero on
an edge, and near every zero on a face one positive and one negative side of the face. -/
structure IsInGeneralPosition (g : TetrahedralGluing τ) (f : g.space → ℝ) : Prop where
  /-- The function is continuous. -/
  continuous : Continuous f
  /-- It has no zero at a vertex. -/
  vertex_ne : ∀ t a, f (g.vertex t a) ≠ 0
  /-- It changes its sign at every zero on an edge. -/
  edge : ∀ t x y, x ≠ y → ∀ s ∈ Ioo (0 : ℝ) 1, readTetrahedron f t (edgeParam x y s) = 0 →
    ∀ᶠ u in 𝓝[>] (0 : ℝ),
      readTetrahedron f t (edgeParam x y (s - u)) * readTetrahedron f t (edgeParam x y (s + u)) < 0
  /-- Near a zero on a face there is one positive and one negative side. -/
  face : ∀ φ : τ × Fin 4, ∀ z ∈ faceSide f φ {0}, ∃ V ∈ 𝓝 z,
    (∀ p ∈ V ∩ faceSide f φ (Ioi 0), ∀ q ∈ V ∩ faceSide f φ (Ioi 0),
      JoinedIn (faceSide f φ (Ioi 0)) p q) ∧
    (∀ p ∈ V ∩ faceSide f φ (Iio 0), ∀ q ∈ V ∩ faceSide f φ (Iio 0),
      JoinedIn (faceSide f φ (Iio 0)) p q) ∧
    z ∈ closure (faceSide f φ (Ioi 0)) ∧ z ∈ closure (faceSide f φ (Iio 0))

/-- At some point a homomorphism of the fundamental group to a finite commutative group does not
lift to a given finite group above it. -/
def HasObstructedHom (X : Type) [TopologicalSpace X] : Prop :=
  ∃ (B Q : Type) (_ : CommGroup B) (_ : Group Q) (_ : Finite B) (_ : Finite Q) (π : Q →* B)
    (x : X) (χ : FundamentalGroup X x →* B),
    Function.Surjective π ∧ ∀ ψ : FundamentalGroup X x →* Q, π.comp ψ ≠ χ

end NormalSurfaces.Haken
