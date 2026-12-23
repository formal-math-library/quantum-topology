/-
Functions on a discrete space, seen as a manifold of dimension zero: critical points and smooth
families.
-/
import Canon.Lemmas.Manifold.Morse
import Canon.Manifold.Morse
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Functions on a manifold of dimension zero

A discrete space `X` is a manifold of dimension zero, modelled on the space `Fin 0 → ℝ`, with
Mathlib's charts `ChartedSpace.ofDiscreteTopology`.  Every function on it is smooth, every point
is a non-degenerate critical point of every function, and a family of functions is smooth on
`X × ℝ` as soon as it is smooth in the parameter at each point.  A curve in `X` which is
continuous at a time is constant near that time.

## Main definitions

* `Manifold.finFamily n c`: the family of functions `i ↦ i * c t` on the points `0, …, n - 1`.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

/-- The family of functions `i ↦ i * c t` on the discrete space of the points `0, …, n - 1`, for
a function `c` of the parameter `t`. -/
def finFamily (n : ℕ) (c : ℝ → ℝ) (t : ℝ) (i : Fin n) : ℝ := (i : ℕ) * c t

section Discrete

attribute [local instance] ChartedSpace.ofDiscreteTopology

variable {X : Type*} [TopologicalSpace X] [DiscreteTopology X]

/-- Every point of a discrete space is a critical point of every function. -/
theorem isCriticalPoint_of_discreteTopology (g : X → ℝ) (x : X) :
    IsCriticalPoint 𝓘(ℝ, Fin 0 → ℝ) g x := by
  refine ⟨(contMDiff_of_discreteTopology (n := 1) x).mdifferentiableAt one_ne_zero, ?_⟩
  ext v
  have hv : v = 0 := Subsingleton.elim (α := Fin 0 → ℝ) v 0
  rw [hv, map_zero]
  rfl

/-- Every point of a discrete space is a non-degenerate critical point of every function. -/
theorem isNondegenerateCriticalPointB_of_discreteTopology [IsManifold 𝓘(ℝ, Fin 0 → ℝ) 2 X]
    (g : X → ℝ) (x : X) :
    IsNondegenerateCriticalPointB 𝓘(ℝ, Fin 0 → ℝ) g x :=
  isNondegenerateCriticalPoint_iff_of_boundaryless.2
    ⟨isCriticalPoint_of_discreteTopology g x, fun u hu => (hu (Subsingleton.elim u 0)).elim⟩

/-- A family of functions on a discrete space which is smooth in the parameter at each point is
smooth on the product of the space and the line. -/
theorem contMDiff_family_of_discreteTopology {f : ℝ → X → ℝ}
    (h : ∀ x : X, ContDiff ℝ ∞ fun t : ℝ => f t x) :
    ContMDiff (𝓘(ℝ, Fin 0 → ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ (fun p : X × ℝ => f p.2 p.1) := by
  intro p
  have h1 : ContMDiffAt (𝓘(ℝ, Fin 0 → ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun q : X × ℝ => f q.2 p.1) p :=
    ((h p.1).contMDiff.comp contMDiff_snd) p
  refine h1.congr_of_eventuallyEq ?_
  have h2 : Prod.fst ⁻¹' {p.1} ∈ 𝓝 p :=
    continuous_fst.continuousAt.preimage_mem_nhds ((isOpen_discrete {p.1}).mem_nhds rfl)
  filter_upwards [h2] with q hq
  have hq' : q.1 = p.1 := hq
  rw [hq']

/-- A curve in a discrete space which is continuous at a time is constant near that time. -/
theorem eventually_eq_of_continuousAt_of_discreteTopology {γ : ℝ → X} {s : ℝ}
    (h : ContinuousAt γ s) : ∀ᶠ t in 𝓝 s, γ t = γ s :=
  h.preimage_mem_nhds ((isOpen_discrete {γ s}).mem_nhds rfl)

end Discrete

end Manifold
