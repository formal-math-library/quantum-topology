/-
Complex orbifold charts on a topological space.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.Algebra.Module.Equiv

/-!
# Orbifold charts

A chart of dimension `d` identifies an open subset of a space with the quotient of a convex
neighbourhood of `0` in `ℂ^d` by a finite group acting linearly, not necessarily faithfully.  An
atlas has charts centred at all points, a weight whose value at the image of a point is the order
of the stabiliser of that point, and changes of charts that are holomorphic near densely many
points.  This is what the fundamental class with complex orientation and weights `1 / a` uses.

## Main definitions

* `OrbifoldChart`, `OrbifoldChart.IsCompatible`, `IsOrbifoldAtlas`.
-/

open Set Topology

universe u

noncomputable section

namespace StableMappingClass.Moduli

/-- A linear chart of a complex orbifold of dimension `d` on a space `X`. -/
structure OrbifoldChart (d : ℕ) (X : Type u) [TopologicalSpace X] where
  /-- The group of the chart. -/
  G : Type
  /-- The group structure. -/
  [group : Group G]
  /-- The group is finite. -/
  [finite : Finite G]
  /-- The linear action. -/
  act : G →* ((Fin d → ℂ) ≃L[ℂ] (Fin d → ℂ))
  /-- The domain. -/
  source : Set (Fin d → ℂ)
  /-- The domain is open. -/
  isOpen_source : IsOpen source
  /-- The domain is convex. -/
  convex_source : Convex ℝ source
  /-- The centre lies in the domain. -/
  zero_mem : (0 : Fin d → ℂ) ∈ source
  /-- The domain is invariant. -/
  act_mem : ∀ γ, ∀ v ∈ source, act γ v ∈ source
  /-- The chart map. -/
  toFun : (Fin d → ℂ) → X
  /-- The chart map is continuous. -/
  continuousOn : ContinuousOn toFun source
  /-- The chart map is open. -/
  isOpen_image : ∀ U ⊆ source, IsOpen U → IsOpen (toFun '' U)
  /-- The fibres of the chart map are the orbits. -/
  eq_iff : ∀ v ∈ source, ∀ w ∈ source, toFun v = toFun w ↔ ∃ γ, act γ v = w

variable {d : ℕ} {X : Type u} [TopologicalSpace X]

instance (c : OrbifoldChart d X) : Group c.G :=
  c.group

instance (c : OrbifoldChart d X) : Finite c.G :=
  c.finite

namespace OrbifoldChart

/-- The image of a chart. -/
def target (c : OrbifoldChart d X) : Set X :=
  c.toFun '' c.source

/-- The image of a chart is open. -/
theorem isOpen_target (c : OrbifoldChart d X) : IsOpen c.target :=
  c.isOpen_image _ Subset.rfl c.isOpen_source

/-- The centre of a chart. -/
theorem center_mem_target (c : OrbifoldChart d X) : c.toFun 0 ∈ c.target :=
  mem_image_of_mem _ c.zero_mem

/-- The order of the stabiliser of a point of the domain. -/
def stabilizerCard (c : OrbifoldChart d X) (v : Fin d → ℂ) : ℕ :=
  Nat.card {γ : c.G // c.act γ v = v}

/-- The charts have holomorphic transition maps near densely many points of their overlap. -/
def IsCompatible (c c' : OrbifoldChart d X) : Prop :=
  ∀ U ⊆ c.source, IsOpen U → U.Nonempty → MapsTo c.toFun U c'.target →
    ∃ W ⊆ U, IsOpen W ∧ W.Nonempty ∧ ∃ φ : (Fin d → ℂ) → (Fin d → ℂ),
      DifferentiableOn ℂ φ W ∧ InjOn φ W ∧ MapsTo φ W c'.source ∧
        EqOn (c'.toFun ∘ φ) c.toFun W

end OrbifoldChart

/-- Charts centred at all points, compatible, with stabilisers of the order given by `weight`. -/
structure IsOrbifoldAtlas (weight : X → ℕ) (chart : X → OrbifoldChart d X) : Prop where
  /-- The chart at a point is centred there. -/
  apply_zero : ∀ x, (chart x).toFun 0 = x
  /-- The weight is the order of the stabiliser. -/
  weight_eq : ∀ x, ∀ v ∈ (chart x).source,
    weight ((chart x).toFun v) = (chart x).stabilizerCard v
  /-- The charts are compatible. -/
  compatible : ∀ x y, (chart x).IsCompatible (chart y)

end StableMappingClass.Moduli
