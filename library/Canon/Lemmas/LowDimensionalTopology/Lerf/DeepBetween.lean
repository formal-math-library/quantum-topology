/-
Points deep between far points of a set in a hyperbolic metric space.
-/
import Canon.Lemmas.Hyperbolic.VirtualProperties.WordHyperbolic.Morse
import Mathlib.Topology.MetricSpace.Isometry

/-!
# Deep points

A point `x` is deep between the points of a set `A` if there are pairs of points of `A`
arbitrarily far from `x` whose Gromov product at `x` is at most `D`: coarsely, `x` is near a line
with both ends in the limit set of `A`.  This serves as the convex core of `A`, with no reference
to a boundary at infinity.

## Main results

* `LowDimensionalTopology.DeepBetween.shift`: it hardly changes when the set moves a bounded distance.
-/

open Metric.FourPoint

namespace LowDimensionalTopology

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] {δ : ℝ}

/-- `x` is deep between the points of `A`: arbitrarily far from `x` there are pairs of points of
`A` with Gromov product at most `D` at `x`. -/
def DeepBetween (A : Set X) (D : ℝ) (x : X) : Prop :=
  ∀ N : ℕ, ∃ a ∈ A, ∃ b ∈ A, (N : ℝ) ≤ dist x a ∧ (N : ℝ) ≤ dist x b ∧ product x a b ≤ D

/-- A larger set and a larger bound keep deep points deep. -/
theorem DeepBetween.mono {A B : Set X} {D E : ℝ} {x : X} (h : DeepBetween A D x) (hAB : A ⊆ B)
    (hDE : D ≤ E) : DeepBetween B E x := fun N =>
  let ⟨a, ha, b, hb, h1, h2, h3⟩ := h N
  ⟨a, hAB ha, b, hAB hb, h1, h2, h3.trans hDE⟩

/-- An isometric map carries deep points to deep points. -/
theorem DeepBetween.map {A : Set X} {D : ℝ} {x : X} (h : DeepBetween A D x) {f : X → Y}
    (hf : Isometry f) : DeepBetween (f '' A) D (f x) := fun N => by
  obtain ⟨a, ha, b, hb, h1, h2, h3⟩ := h N
  refine ⟨f a, ⟨a, ha, rfl⟩, f b, ⟨b, hb, rfl⟩, ?_, ?_, ?_⟩ <;>
    simp only [product, hf.dist_eq] <;> assumption

/-- When every point of `A` is within a fixed distance of a point of `A'`, deep points for `A`
are deep for `A'`, the bound growing by `δ` alone. -/
theorem DeepBetween.shift
    (hδ : ∀ x y z w : X, dist x z + dist y w ≤
      max (dist x y + dist z w) (dist x w + dist y z) + δ)
    (hδ0 : 0 ≤ δ) {A A' : Set X} {D d : ℝ} {x : X} (h : DeepBetween A D x)
    (hd : ∀ a ∈ A, ∃ a' ∈ A', dist a a' ≤ d) : DeepBetween A' (D + δ) x := fun N => by
  obtain ⟨M, hM⟩ := exists_nat_gt ((N : ℝ) + d + |D| + δ)
  obtain ⟨a, ha, b, hb, h1, h2, h3⟩ := h M
  obtain ⟨a', ha', hda⟩ := hd a ha
  obtain ⟨b', hb', hdb⟩ := hd b hb
  have hab := le_abs_self D
  have hD := abs_nonneg D
  have t1 := dist_triangle x a' a
  have t2 := dist_triangle x b' b
  have c1 := dist_comm a a'
  have c2 := dist_comm b b'
  refine ⟨a', ha', b', hb', by linarith, by linarith, ?_⟩
  have k1 : product x a' b ≤ D + δ / 2 := by
    have h4 := min_product_le hδ x a a' b
    rcases min_le_iff.1 h4 with h5 | h5
    · simp only [product] at h3 h5 ⊢
      linarith
    · linarith
  have h4 := min_product_le hδ x a' b' b
  rcases min_le_iff.1 h4 with h5 | h5
  · linarith
  · simp only [product] at k1 h5 ⊢
    linarith

/-- The Gromov product at `x` is bounded by a product at `x` and one at another point `p`. -/
theorem product_le_product_add (x p a b : X) : product x a b ≤ product x p a + product p a b := by
  simp only [product]
  linarith [dist_triangle x p b]

/-- If `x` is near the middle of two points `P` and `Q`, and points `p⁺, p⁻` beyond `P` and
`q⁺, q⁻` beyond `Q` make small products there, one of three pairs of these points makes a small
product at `x`. -/
theorem product_le_of_four_ends
    (hδ : ∀ x y z w : X, dist x z + dist y w ≤
      max (dist x y + dist z w) (dist x w + dist y z) + δ)
    (hδ0 : 0 ≤ δ) {x P Q p p' q q' : X} {D C : ℝ} (hPQ : product x P Q ≤ D)
    (hp : product P p p' ≤ C) (hq : product Q q q' ≤ C) (hC : 0 ≤ C) :
    product x p p' ≤ D + C + δ ∨ product x p q ≤ D + C + δ ∨ product x q q' ≤ D + C + δ := by
  rcases min_le_iff.1 (min_product_le hδ x P p Q) with h1 | h1
  · exact Or.inl ((product_le_product_add x P p p').trans (by linarith))
  rcases min_le_iff.1 (min_product_le hδ x p q Q) with h2 | h2
  · exact Or.inr (Or.inl (by linarith))
  · refine Or.inr (Or.inr ((product_le_product_add x Q q q').trans ?_))
    rw [product_comm x q Q] at h2
    linarith

end LowDimensionalTopology
