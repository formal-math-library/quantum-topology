/-
Families of curves of pairs between two cables.
-/
import Canon.Models.StatementNotions.Shapes.Basic

/-!
# Profiles of cobordisms of cables

A profile between two cables is a finite family of curves of pairs (radius, place) over the unit
interval in the shell outside the radius `r`, pairwise disjoint over each component, which end on
the strands of the first cable at radius `r` and on those of the second at radius `1`.  The curves
are directed so that velocity and direction of the component are positive: where the radius grows
at an end the strand runs forwards.  Where the radius is stationary the velocity has a real part,
so that the vector `I` is nowhere tangent.

## Main definitions

* `Lasagna.Shape.ofCurves`: the shape of a family of curves.
* `Lasagna.Shape.IsProfile r k l comp curve`: a profile from `L(k⁺, k⁻)` to `L(l⁺, l⁻)`.
-/

open scoped Manifold ContDiff Topology
open Metric Set

noncomputable section

namespace Lasagna.Shape

variable {m : ℕ}

/-- The positively scaled velocities of curves over the unit interval. -/
def ofCurves {κ : Type} (comp : κ → Fin m) (curve : κ → ℝ → ℝ × ℂ) : Shape m :=
  {q | ∃ α, ∃ u ∈ Icc (0 : ℝ) 1, ∃ c : ℝ, 0 < c ∧
    q = (comp α, curve α u, c • deriv (curve α) u)}

/-- The family of curves is **a profile** outside the radius `r` from the cable of `k` copies to
that of `l` copies. -/
structure IsProfile (r : ℝ) (k l : (Fin m → ℕ) × (Fin m → ℕ)) {κ : Type} (comp : κ → Fin m)
    (curve : κ → ℝ → ℝ × ℂ) : Prop where
  /-- The curves are smooth. -/
  contDiff : ∀ α, ContDiff ℝ ∞ (curve α)
  /-- They stay in the closed shell. -/
  mem_Icc : ∀ α, ∀ u ∈ Icc (0 : ℝ) 1, (curve α u).1 ∈ Icc r 1
  /-- Their inner points are in the open shell. -/
  mem_Ioo : ∀ α, ∀ u ∈ Ioo (0 : ℝ) 1, (curve α u).1 ∈ Ioo r 1
  /-- They are immersed, and the vector `I` is not tangent. -/
  re_ne_zero : ∀ α, ∀ u ∈ Icc (0 : ℝ) 1, (deriv (curve α) u).1 = 0 →
    (deriv (curve α) u).2.re ≠ 0
  /-- They are embedded and disjoint over each component. -/
  injective : ∀ α β, ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, comp α = comp β →
    curve α u = curve β v → α = β ∧ u = v
  /-- The ends are strands, running with the growing radius. -/
  exists_strand : ∀ α, ∀ u : ℝ, u = 0 ∨ u = 1 →
    (∃ a : Strand k, comp α = a.1 ∧ curve α u = (r, a.point) ∧
      0 < a.direction * (deriv (curve α) u).1) ∨
    ∃ a : Strand l, comp α = a.1 ∧ curve α u = (1, a.point) ∧
      0 < a.direction * (deriv (curve α) u).1
  /-- Every strand of the inner cable is an end. -/
  exists_inner : ∀ a : Strand k, ∃ α, ∃ u : ℝ, (u = 0 ∨ u = 1) ∧ comp α = a.1 ∧
    curve α u = (r, a.point)
  /-- Every strand of the outer cable is an end. -/
  exists_outer : ∀ a : Strand l, ∃ α, ∃ u : ℝ, (u = 0 ∨ u = 1) ∧ comp α = a.1 ∧
    curve α u = (1, a.point)

end Lasagna.Shape

end
