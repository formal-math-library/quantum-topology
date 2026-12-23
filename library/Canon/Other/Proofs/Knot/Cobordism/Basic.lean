import Canon.Other.Proofs.Knot.Link.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-!
# Cobordisms of links

An oriented cobordism between two links of `ℝ³` is a compact oriented surface, neatly and smoothly
embedded in the slab `ℝ³ × [0, 1]`, whose ends are the two links. Slices at intermediate times are
compared with links by the same rule as the ends.

## Main definitions

* `Canon.LinkCobordism L₀ L₁`: an oriented cobordism from `L₀` to `L₁`;
* `Canon.LinkCobordism.IsSliceAt`: the slice of a cobordism at a time is a given oriented link;
* `Canon.LinkCobordism.IsIsotopicRelBoundary`: isotopy of cobordisms fixing both ends.
-/

noncomputable section

open scoped ContDiff

namespace Canon

/-- The span of the directions tangent to a set at one of its points. -/
def tangentSpan {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (S : Set V) (p : V) :
    Submodule ℝ V :=
  Submodule.span ℝ (tangentConeAt ℝ S p)

/-- The part of `S` at time `t` is the oriented link `L`: it covers the same points, and at each of
them `S` has a tangent vector rising in time that makes a positive frame with the velocity of
`L`. -/
def IsOrientedSlice (S : Set (EuclideanSpace ℝ (Fin 3) × ℝ))
    (pos : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ →
      EuclideanSpace ℝ (Fin 3) × ℝ → Prop) (t : ℝ) (L : Link) : Prop :=
  {x | (x, t) ∈ S} = L.image ∧
    ∀ i s, ∃ w : EuclideanSpace ℝ (Fin 3) × ℝ,
      0 < w.2 ∧ pos (L.curve i s, t) w (deriv (L.curve i) s, 0)

/-- An oriented cobordism between the links `L₀` and `L₁` of `ℝ³`: a smooth, oriented, compact,
properly embedded surface in `ℝ³ × [0, 1]` that meets `ℝ³ × {0}` in `L₀` and `ℝ³ × {1}` in `L₁`.
Around each point smooth coordinates `(y₀, y₁, y₂, y₃)` turn the slab into `y₀ ≥ 0` and the
surface into the part of the plane `y₂ = y₃ = 0` with `y₀ ≥ 0`. Neither connectedness nor nonempty
ends are required.

-/
@[ext]
structure LinkCobordism (L₀ L₁ : Link) where
  /-- The underlying set. -/
  carrier : Set (EuclideanSpace ℝ (Fin 3) × ℝ)
  /-- `IsPositiveFrame p u v` says that `(u, v)` is a positive basis of the tangent plane at `p`. -/
  IsPositiveFrame : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ →
    EuclideanSpace ℝ (Fin 3) × ℝ → Prop
  isCompact : IsCompact carrier
  exists_chart : ∀ p ∈ carrier,
    ∃ φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3) × ℝ) (EuclideanSpace ℝ (Fin 4)),
      p ∈ φ.source ∧ ContDiffOn ℝ ∞ φ φ.source ∧ ContDiffOn ℝ ∞ φ.symm φ.target ∧
      (∀ x ∈ φ.source, x.2 ∈ Set.Icc (0 : ℝ) 1 ↔ 0 ≤ φ x 0) ∧
      ∀ x ∈ φ.source, x ∈ carrier ↔ 0 ≤ φ x 0 ∧ φ x 2 = 0 ∧ φ x 3 = 0
  exists_form : ∃ form : EuclideanSpace ℝ (Fin 3) × ℝ →
      EuclideanSpace ℝ (Fin 3) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) × ℝ →L[ℝ] ℝ,
    ContinuousOn form carrier ∧
    (∀ p ∈ carrier, ∀ u, form p u u = 0) ∧
    (∀ p ∈ carrier, ∀ u ∈ tangentSpan carrier p, ∀ v ∈ tangentSpan carrier p,
      LinearIndependent ℝ ![u, v] → form p u v ≠ 0) ∧
    ∀ p u v, IsPositiveFrame p u v ↔
      p ∈ carrier ∧ u ∈ tangentSpan carrier p ∧ v ∈ tangentSpan carrier p ∧ 0 < form p u v
  slice_zero : IsOrientedSlice carrier IsPositiveFrame 0 L₀
  slice_one : IsOrientedSlice carrier IsPositiveFrame 1 L₁

namespace LinkCobordism

variable {L₀ L₁ : Link}

/-- A cobordism lies in the slab. -/
theorem mem_slab (S : LinkCobordism L₀ L₁) : ∀ p ∈ S.carrier, p.2 ∈ Set.Icc (0 : ℝ) 1 := by
  intro p hp
  obtain ⟨φ, hpφ, -, -, hslab, hmem⟩ := S.exists_chart p hp
  exact (hslab p hpφ).2 ((hmem p hpφ).1 hp).1

/-- The set of points of `ℝ³` that a cobordism covers at time `t`. -/
def slice (S : LinkCobordism L₀ L₁) (t : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | (x, t) ∈ S.carrier}

/-- The slice of the cobordism at time `t` is the oriented link `L`: it has the same points, and
at each of them some tangent vector rising in time makes a positive frame with the velocity of
`L`, as at the two ends.

-/
def IsSliceAt (S : LinkCobordism L₀ L₁) (t : ℝ) (L : Link) : Prop :=
  IsOrientedSlice S.carrier S.IsPositiveFrame t L

/-- Two cobordisms between the same links are isotopic relative to the boundary when a smooth
family of diffeomorphisms of space-time, starting at the identity, fixing both ends pointwise and
preserving the slab, carries the first oriented surface onto the second at time `1`.

-/
def IsIsotopicRelBoundary (S S' : LinkCobordism L₀ L₁) : Prop :=
  ∃ F : ℝ → (EuclideanSpace ℝ (Fin 3) × ℝ) ≃ (EuclideanSpace ℝ (Fin 3) × ℝ),
    ContDiff ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin 3) × ℝ => F q.1 q.2) ∧
    ContDiff ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin 3) × ℝ => (F q.1).symm q.2) ∧
    F 0 = Equiv.refl _ ∧
    (∀ s x, F s (x, 0) = (x, 0) ∧ F s (x, 1) = (x, 1)) ∧
    (∀ s p, (F s p).2 ∈ Set.Icc (0 : ℝ) 1 ↔ p.2 ∈ Set.Icc (0 : ℝ) 1) ∧
    F 1 '' S.carrier = S'.carrier ∧
    ∀ p u v, S.IsPositiveFrame p u v →
      S'.IsPositiveFrame (F 1 p) (fderiv ℝ (F 1) p u) (fderiv ℝ (F 1) p v)

end LinkCobordism

end Canon
