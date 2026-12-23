/-
Gradient-like fields of open handlebodies.
-/
import Canon.HeegaardFloer.SpinClass
import Canon.Lemmas.Manifold3.OpenHandlebody

/-!
# Gradient-like fields of open handlebodies

An open handlebody has a vector field that is the time direction on its end, has one zero of index
zero and one zero of index one for every attaching circle, and whose trajectories through the points
of a circle start at the zero of the circle.  Near the zeros and these trajectories it is linear in
charts, in which the trajectories are rays.

## Main definitions

* `Manifold3.IsRayChart k w K c n e`: in the chart `e` at the zero `c` the field `w` is linear, and
  the trajectories through the points of `K` are rays.
* `Manifold3.IsHandlebodyField a z k w c e`: a gradient-like field with its zeros and charts.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3

/-- The linear vector field `(ε₀ x₀, ε₁ x₁, ε₂ x₂)` of `ℝ³`, where `εᵢ = -1` for `i < n` and
`εᵢ = 1` for the others. -/
def saddle (n : ℕ) : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 fun i : Fin 3 => (if (i : ℕ) < n then -1 else 1) * x i
      map_add' := fun x y => by
        ext i
        simp [mul_add]
      map_smul' := fun r x => by
        ext i
        simp [mul_left_comm] }

variable {S : Type} {V : Type} [TopologicalSpace V] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) V]
  [IsManifold (𝓡 3) ∞ V] {d : ℕ}

/-- In the chart `e` about the zero `c` the field `w` is the linear one of index `n`.  The chart
contains the trajectories `t ↦ k (p, t)` of the points `p` of `K` up to the time one, and they are
rays there. -/
structure IsRayChart (k : S × ℝ → V) (w : ∀ y : V, TangentSpace (𝓡 3) y) (K : Set S) (c : V)
    (n : ℕ) (e : OpenPartialHomeomorph V (EuclideanSpace ℝ (Fin 3))) : Prop where
  /-- The chart is smooth. -/
  mem_maximalAtlas : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ V
  /-- It contains the zero. -/
  mem_source : c ∈ e.source
  /-- The zero is its centre. -/
  apply_center : e c = 0
  /-- The field is linear. -/
  apply_field : ∀ y ∈ e.source,
    (show EuclideanSpace ℝ (Fin 3) from mfderiv (𝓡 3) (𝓡 3) e y (w y)) = saddle n (e y)
  /-- The chart contains the trajectories up to the time one. -/
  end_mem_source : ∀ p ∈ K, ∀ t ≤ 1, k (p, t) ∈ e.source
  /-- They start in the directions in which the field is the identity. -/
  saddle_end : ∀ p ∈ K, saddle n (e (k (p, 0))) = e (k (p, 0))
  /-- They are rays. -/
  apply_end : ∀ p ∈ K, ∀ t ≤ 1, e (k (p, t)) = Real.exp t • e (k (p, 0))
  /-- The points of the rays are those of the trajectories. -/
  eq_end : ∀ p ∈ K, ∀ y ∈ e.source, ∀ t, e y = Real.exp t • e (k (p, 0)) → y = k (p, t)

variable [TopologicalSpace S] [ChartedSpace ℂ S]

/-- The vector field `w` is a *gradient-like field* of the open handlebody `V` with the attaching
circles `a` and the point `z` on its boundary.  Its zeros are `c none`, of index zero, and
`c (some i)`, of index one, for the circles; the charts `e` about them are disjoint, and contain the
trajectory of `z` and those of the points of the circles. -/
structure IsHandlebodyField (a : Fin d → Circle → S) (z : S) (k : S × ℝ → V)
    (w : ∀ y : V, TangentSpace (𝓡 3) y) (c : Option (Fin d) → V)
    (e : Option (Fin d) → OpenPartialHomeomorph V (EuclideanSpace ℝ (Fin 3))) : Prop where
  /-- The field is smooth. -/
  contMDiff : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun y => (⟨y, w y⟩ : TangentBundle (𝓡 3) V)
  /-- On the end it is the time direction. -/
  apply_end : ∀ q, w (k q) = mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) k q ((0 : ℂ), (1 : ℝ))
  /-- It has no other zeros. -/
  exists_eq_of_eq_zero : ∀ y, w y = 0 → ∃ i, c i = y
  /-- The charts. -/
  isRayChart : ∀ i,
    IsRayChart k w (i.elim {z} fun i => range (a i)) (c i) (i.elim 0 fun _ => 1) (e i)
  /-- They are disjoint. -/
  disjoint : Pairwise fun i j => Disjoint (e i).source (e j).source
  /-- Only the trajectories through its circle start at a zero of index one. -/
  mem_range_of_tendsto : ∀ i p, Tendsto (fun t => k (p, t)) atBot (𝓝 (c (some i))) → p ∈ range (a i)
  /-- A smooth function, the time near the surface, increases along the field. -/
  exists_height : ∃ h : V → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h ∧
    (∀ y, w y ≠ 0 → 0 < (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h y (w y))) ∧
    (∀ p t, -1 ≤ t → h (k (p, t)) = t) ∧ ∀ y ∉ k '' (univ ×ˢ Ici (-1)), h y < -1

end Manifold3
