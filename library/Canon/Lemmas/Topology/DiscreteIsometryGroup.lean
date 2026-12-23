/-
Discrete groups of isometries of proper metric spaces act properly discontinuously.
-/
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Algebra.Group.Subgroup.Defs

/-!
# Discrete groups of isometries

A group `Γ` of isometries of a metric space `X` is discrete, for the topology of pointwise
convergence, when some neighbourhood of the identity contains no other element of `Γ`: there are
finitely many points of `X` and an `ε > 0` such that only the identity of `Γ` moves each of these
points by less than `ε`.

## Main results

* `IsometryEquiv.finite_setOf_image_closedBall_inter`: a discrete group of isometries of a proper
  metric space acts properly discontinuously: every closed ball meets only finitely many of its
  translates.
-/

open Metric Set

/-- **A discrete group of isometries of a proper metric space acts properly discontinuously.**
If only the identity of the group `Γ` moves each point of the finite set `F` by less than `ε`,
then every closed ball meets only finitely many of its translates by elements of `Γ`. -/
theorem IsometryEquiv.finite_setOf_image_closedBall_inter {X : Type*} [MetricSpace X]
    [ProperSpace X] (Γ : Subgroup (X ≃ᵢ X)) {F : Finset X} {ε : ℝ} (hε : 0 < ε)
    (hΓ : ∀ g ∈ Γ, (∀ x ∈ F, dist (g x) x < ε) → g = 1) (c : X) (r : ℝ) :
    {g : X ≃ᵢ X | g ∈ Γ ∧ (g '' closedBall c r ∩ closedBall c r).Nonempty}.Finite := by
  classical
  set S := {g : X ≃ᵢ X | g ∈ Γ ∧ (g '' closedBall c r ∩ closedBall c r).Nonempty} with hS
  -- the values of the elements of `S` on `F` lie in a compact set
  set K : Set (F → X) := Set.pi univ fun y : F => closedBall c (dist (y : X) c + 2 * r) with hK
  have hKc : IsCompact K := isCompact_univ_pi fun y => isCompact_closedBall _ _
  let Φ : (X ≃ᵢ X) → (F → X) := fun g y => g y
  have hΦ : ∀ g ∈ S, Φ g ∈ K := by
    rintro g ⟨-, _, ⟨u, hu, rfl⟩, hgu⟩ y -
    rw [mem_closedBall] at hu hgu ⊢
    have h1 : dist (g y) (g u) = dist (y : X) u := g.dist_eq _ _
    have h2 : dist (y : X) u ≤ dist (y : X) c + dist c u := dist_triangle _ _ _
    have h3 : dist (g y) c ≤ dist (g y) (g u) + dist (g u) c := dist_triangle _ _ _
    rw [dist_comm c u] at h2
    change dist (g y) c ≤ _
    linarith
  -- two elements of `S` with nearby values on `F` are equal
  have hsep : ∀ g ∈ S, ∀ g' ∈ S, dist (Φ g) (Φ g') < ε → g = g' := by
    intro g hg g' hg' hd
    have h1 : g⁻¹ * g' = 1 := hΓ _ (Γ.mul_mem (Γ.inv_mem hg.1) hg'.1) fun x hx => by
      have h2 : dist (g x) (g' x) < ε := (dist_pi_lt_iff hε).1 hd ⟨x, hx⟩
      have h3 : dist ((g⁻¹ * g') x) x = dist (g ((g⁻¹ * g') x)) (g x) := (g.dist_eq _ _).symm
      have h4 : g ((g⁻¹ * g') x) = g' x := g.apply_symm_apply (g' x)
      rw [h3, h4, dist_comm]
      exact h2
    exact inv_mul_eq_one.1 h1
  obtain ⟨t, htf, htK⟩ := Metric.totallyBounded_iff.1 hKc.totallyBounded (ε / 2) (half_pos hε)
  have hsub : S ⊆ ⋃ y ∈ t, {g | g ∈ S ∧ Φ g ∈ ball y (ε / 2)} := by
    intro g hg
    obtain ⟨y, hy, hgy⟩ := mem_iUnion₂.1 (htK (hΦ g hg))
    exact mem_iUnion₂.2 ⟨y, hy, hg, hgy⟩
  refine (htf.biUnion fun y _ => Set.Subsingleton.finite ?_).subset hsub
  rintro g ⟨hg, hgy⟩ g' ⟨hg', hgy'⟩
  refine hsep g hg g' hg' ?_
  calc dist (Φ g) (Φ g') ≤ dist (Φ g) y + dist y (Φ g') := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add (mem_ball.1 hgy) (by rw [dist_comm]; exact mem_ball.1 hgy')
    _ = ε := add_halves ε
