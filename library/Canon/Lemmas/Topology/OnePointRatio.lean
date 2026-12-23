import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Algebra.Order.Group
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Ratios with values in the one-point compactification of the real line

The ratio of two continuous real functions without common zero is continuous as a map to
`ℝ ∪ {∞}`, with the value `∞` at the zeros of the denominator.  Also: a map out of a product with
a disjoint union is continuous as soon as its two restrictions are.
-/

open Filter Topology Set

/-- A map on `A × (B ⊔ C)` is continuous if its restrictions to `A × B` and `A × C` are. -/
theorem continuous_prod_sum_dom {A B C D : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] [TopologicalSpace D] {g : A × (B ⊕ C) → D}
    (h₁ : Continuous fun p : A × B => g (p.1, Sum.inl p.2))
    (h₂ : Continuous fun p : A × C => g (p.1, Sum.inr p.2)) : Continuous g :=
  (Homeomorph.prodSumDistrib (X := A) (Y := B) (Z := C)).symm.comp_continuous_iff'.1
    (continuous_sum_dom.2 ⟨h₁, h₂⟩)

/-- A map on `(A ⊔ B) × C` is continuous if its restrictions to `A × C` and `B × C` are. -/
theorem continuous_sum_prod_dom {A B C D : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] [TopologicalSpace D] {g : (A ⊕ B) × C → D}
    (h₁ : Continuous fun p : A × C => g (Sum.inl p.1, p.2))
    (h₂ : Continuous fun p : B × C => g (Sum.inr p.1, p.2)) : Continuous g :=
  (Homeomorph.sumProdDistrib (X := A) (Y := B) (Z := C)).symm.comp_continuous_iff'.1
    (continuous_sum_dom.2 ⟨h₁, h₂⟩)

namespace OnePoint

/-- For continuous real functions `num` and `den` without common zero, the ratio `num / den`,
with the value `∞` at the zeros of `den`, is continuous into `ℝ ∪ {∞}`. -/
theorem continuous_ite_div {A : Type*} [TopologicalSpace A] {num den : A → ℝ}
    (hn : Continuous num) (hd : Continuous den) (h : ∀ a, den a = 0 → num a ≠ 0) :
    Continuous fun a =>
      if den a = 0 then (∞ : OnePoint ℝ) else ((num a / den a : ℝ) : OnePoint ℝ) := by
  rw [continuous_iff_continuousAt]
  intro a
  by_cases ha : den a = 0
  · rw [ContinuousAt, if_pos ha]
    refine hasBasis_nhds_infty.tendsto_right_iff.2 fun s hs => ?_
    obtain ⟨R, hR⟩ := hs.2.isBounded.subset_closedBall (0 : ℝ)
    have hna : 0 < |num a| := abs_pos.2 (h a ha)
    have h1 : ∀ᶠ x in 𝓝 a, |num a| / 2 < |num x| :=
      hn.abs.continuousAt.eventually (lt_mem_nhds (half_lt_self hna))
    have h2 : ∀ᶠ x in 𝓝 a, |den x| * (|R| + 1) < |num a| / 2 := by
      have hc : Continuous fun x => |den x| * (|R| + 1) := hd.abs.mul continuous_const
      refine hc.continuousAt.eventually (gt_mem_nhds ?_)
      change |den a| * (|R| + 1) < |num a| / 2
      rw [ha, abs_zero, zero_mul]
      exact half_pos hna
    filter_upwards [h1, h2] with x hx1 hx2
    by_cases hx : den x = 0
    · rw [if_pos hx]
      exact Or.inr rfl
    · rw [if_neg hx]
      refine Or.inl ⟨num x / den x, fun hmem => ?_, rfl⟩
      have hb := hR hmem
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_div] at hb
      have hdx : 0 < |den x| := abs_pos.2 hx
      have hle : |num x| ≤ R * |den x| := (div_le_iff₀ hdx).1 hb
      nlinarith [le_abs_self R, abs_nonneg (den x)]
  · have he : ∀ᶠ x in 𝓝 a, ((num x / den x : ℝ) : OnePoint ℝ) =
        if den x = 0 then (∞ : OnePoint ℝ) else ((num x / den x : ℝ) : OnePoint ℝ) := by
      filter_upwards [hd.continuousAt.eventually_ne ha] with x hx
      rw [if_neg hx]
    exact (continuous_coe.continuousAt.comp ((hn.continuousAt).div hd.continuousAt ha)).congr he

end OnePoint
