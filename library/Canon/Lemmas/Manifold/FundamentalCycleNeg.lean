/-
Fundamental cycles and the opposite orientation.
-/
import Canon.Manifold.FundamentalCycle
import Canon.Lemmas.Manifold.Orientation.Neg

/-!
# The negative of a fundamental cycle

The negative of a fundamental cycle is a fundamental cycle for the opposite orientation.

## Main results

* `Manifold.IsFundamentalCycle.neg_orientation`
-/

open scoped Manifold
open AlgebraicTopology

universe u

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- The negative of a fundamental cycle is one for the reversed orientation. -/
theorem IsFundamentalCycle.neg_orientation {o : Orientation I M} {n : ℕ} {z : singularChain M n}
    (h : IsFundamentalCycle o z) : IsFundamentalCycle (-o) (-z) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, ?_, fun x hx => ?_⟩
  · rw [map_neg]
    exact Submodule.neg_mem _ h2
  · obtain ⟨a, b, t₀, τ, w, u, c, hab, hor, ht₀, hsum, hτ, hu, hw⟩ := h3 x hx
    refine ⟨a, b, t₀, τ, -w, -u, -c, hab, ?_, ht₀, hsum, hτ, Submodule.neg_mem _ hu, ?_⟩
    · rcases hor with ⟨hb, hc⟩ | ⟨hb, hc⟩
      · exact Or.inr ⟨hb.trans (_root_.neg_neg (o.toFun x)).symm, by rw [hc]⟩
      · exact Or.inl ⟨hb, by rw [hc, _root_.neg_neg]⟩
    · rw [map_neg, hw, Finsupp.single_neg]
      abel

end Manifold
