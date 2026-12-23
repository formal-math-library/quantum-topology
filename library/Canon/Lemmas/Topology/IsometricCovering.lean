/-
Quotient covering maps of metric spaces by groups of isometries.
-/
import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.MetricSpace.IsometricSMul
import Mathlib.Topology.Bases

/-!
# Quotient covering maps by groups of isometries

Let a group `G` act on a space `E` and let `f : E → X` be a quotient covering map for this
action, so that `X` is the orbit space of `E`. This file shows that `X` has a countable basis
when `E` has one, and that `X` is a Hausdorff space when `E` is a metric space on which `G` acts
by isometries: if the images of two points `x` and `y` had no disjoint neighbourhoods, points of
the orbit of `x` would come arbitrarily close to `y`; these points are far apart from each other
unless they are equal, since some ball around `x` is moved off itself by every element of `G`
other than `1`, and so `y` lies in the orbit of `x`.

## Main results

* `IsQuotientCoveringMap.secondCountableTopology`: the base has a countable basis.
* `IsQuotientCoveringMap.t2Space_of_isIsometricSMul`: the base is a Hausdorff space.
-/

open Metric Set Topology

variable {E X G : Type*} [Group G] [MulAction G E] [TopologicalSpace X] {f : E → X}

/-- The base of a quotient covering map of a second countable space is second countable. -/
theorem IsQuotientCoveringMap.secondCountableTopology [TopologicalSpace E]
    [SecondCountableTopology E] (hf : IsQuotientCoveringMap f G) : SecondCountableTopology X :=
  hf.toIsQuotientMap.secondCountableTopology hf.isCoveringMap.isOpenMap

/-- The base of a quotient covering map of a metric space by a group that acts by isometries is
a Hausdorff space. -/
theorem IsQuotientCoveringMap.t2Space_of_isIsometricSMul [MetricSpace E] [IsIsometricSMul G E]
    (hf : IsQuotientCoveringMap f G) : T2Space X := by
  refine ⟨fun a b hab => ?_⟩
  obtain ⟨x, rfl⟩ := hf.surjective a
  obtain ⟨y, rfl⟩ := hf.surjective b
  obtain ⟨U, hU, hUg⟩ := hf.disjoint x
  obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.1 hU
  by_contra hcon
  have key : ∀ ε > 0, ∃ g : G, dist (g • x) y < 2 * ε := by
    intro ε hε
    by_contra hne
    rw [not_exists] at hne
    refine hcon ⟨f '' ball x ε, f '' ball y ε, hf.isCoveringMap.isOpenMap _ isOpen_ball,
      hf.isCoveringMap.isOpenMap _ isOpen_ball, ⟨x, mem_ball_self hε, rfl⟩,
      ⟨y, mem_ball_self hε, rfl⟩, ?_⟩
    rw [Set.disjoint_left]
    rintro _ ⟨x', hx', rfl⟩ ⟨y', hy', hxy⟩
    obtain ⟨g, rfl⟩ := hf.apply_eq_iff_mem_orbit.1 hxy
    refine hne g ?_
    calc dist (g • x) y ≤ dist (g • x) (g • x') + dist (g • x') y := dist_triangle _ _ _
      _ < ε + ε := by
        refine add_lt_add ?_ (mem_ball.1 hy')
        rw [dist_smul, dist_comm]
        exact mem_ball.1 hx'
      _ = 2 * ε := by ring
  obtain ⟨g₁, hg₁⟩ := key (δ / 4) (by positivity)
  have hy : g₁ • x = y := by
    refine eq_of_forall_dist_le fun ε hε => ?_
    obtain ⟨g₂, hg₂⟩ := key (min (δ / 4) (ε / 2)) (lt_min (by positivity) (by positivity))
    have h1 : dist (g₂ • x) y < δ / 2 := by
      have := min_le_left (δ / 4) (ε / 2)
      linarith
    have h2 : dist (g₂ • x) y < ε := by
      have := min_le_right (δ / 4) (ε / 2)
      linarith
    have hd : dist ((g₂⁻¹ * g₁) • x) x < δ := by
      have h3 : dist (g₁ • x) (g₂ • x) < δ := by
        calc dist (g₁ • x) (g₂ • x) ≤ dist (g₁ • x) y + dist y (g₂ • x) := dist_triangle _ _ _
          _ < 2 * (δ / 4) + δ / 2 := by
            refine add_lt_add hg₁ ?_
            rw [dist_comm]
            exact h1
          _ = δ := by ring
      rwa [mul_smul, ← dist_smul g₂, smul_inv_smul]
    have h12 : g₂⁻¹ * g₁ = 1 :=
      hUg _ ⟨(g₂⁻¹ * g₁) • x, ⟨x, mem_of_mem_nhds hU, rfl⟩, hδU (mem_ball.2 hd)⟩
    have h21 : g₁ = g₂ := by
      rw [inv_mul_eq_one] at h12
      exact h12.symm
    rw [h21]
    exact h2.le
  exact hab (hf.apply_eq_iff_mem_orbit.2 ⟨g₁⁻¹, by
    change g₁⁻¹ • y = x
    rw [← hy, inv_smul_smul]⟩)
