/-
Differences of the points of a set in a chart.
-/
import Canon.Lemmas.Manifold.CompactConfigurations.Pieces

/-!
# Differences of the points of a set in a chart

In any chart the differences of the points of a set from one of them are the product of the scales
of the sets that contain it times a smooth configuration that is not constant.

## Main results

* `Manifold.ConfigurationPiece.exists_setGap`: the differences of the points of a set.
-/

open Set Filter Jacobi.PointClusters
open scoped Manifold ContDiff Topology RealInnerProductSpace

noncomputable section

namespace Manifold

universe u

variable {m : ℕ} {M : Type u}

/-- The component along a screen does not see constants. -/
theorem ScreenFamily.scale_eq_mul {F : ScreenFamily m} {S : ↥F.sets} {v w : Fin m → E3} {a : E3}
    {κ : ℝ} (h : ∀ i ∈ S.1, v i = a + κ • w i) : F.scale S v = κ * F.scale S w := by
  have h1 : ∀ y : Fin m → E3, F.scale S y = ∑ i ∈ S.1, ⟪F.screen S i, y i⟫ := fun y => by
    rw [F.scale_apply]
    exact (Finset.sum_subset (Finset.subset_univ S.1) fun i _ hi => by
      rw [(F.isScreen S).eq_zero i hi, inner_zero_left]).symm
  rw [h1, h1, Finset.mul_sum, Finset.sum_congr rfl fun i hi => by
    rw [h i hi, inner_add_right, inner_smul_right], Finset.sum_add_distrib, ← sum_inner,
    (F.isScreen S).sum_eq_zero, inner_zero_left, zero_add]

namespace ConfigurationPiece

variable [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {P : ConfigurationPiece m M} {z₀ : EuclideanSpace ℝ (Fin (3 * m))}

/-- **The differences of the points of a set** in a chart are the product of the scales of the sets
that contain it times a smooth configuration that is not zero. -/
theorem exists_setGap {S : Finset (Fin m)} (hS : 2 ≤ S.card) {k : Fin m} (hk : k ∈ S) {c : M}
    (hz : z₀ ∈ P.domain) (hc : ∀ i ∈ S, P.points z₀ i ∈ (chartAt E3 c).source) :
    ∃ g : EuclideanSpace ℝ (Fin (3 * m)) → Fin m → E3, (∃ i ∈ S, g z₀ i ≠ 0) ∧
      ∀ᶠ z in 𝓝 z₀, ContDiffAt ℝ ∞ g z ∧ ∀ i ∈ S, extChartAt (𝓡 3) c (P.points z i) =
        extChartAt (𝓡 3) c (P.points z k) + commonScale (P.chart.toFun z).2.2 S • g z i := by
  have h1 : ∀ i, ∃ E : EuclideanSpace ℝ (Fin (3 * m)) → E3, (i ∈ S → i ≠ k → E z₀ ≠ 0) ∧
      ∀ᶠ z in 𝓝 z₀, ContDiffAt ℝ ∞ E z ∧ (i ∈ S → extChartAt (𝓡 3) c (P.points z i) -
        extChartAt (𝓡 3) c (P.points z k) = commonScale (P.chart.toFun z).2.2 {i, k} • E z) := by
    intro i
    by_cases h : i ∈ S ∧ i ≠ k
    · obtain ⟨E, hE, hE'⟩ := exists_pointGap hz h.2 (hc i h.1) (hc k hk)
      exact ⟨E, fun _ _ => hE, hE'.mono fun z hz => ⟨hz.1, fun _ => hz.2⟩⟩
    · refine ⟨0, fun h2 h3 => absurd ⟨h2, h3⟩ h, Eventually.of_forall fun z =>
        ⟨contDiffAt_const, fun h2 => ?_⟩⟩
      rw [not_not.1 (not_and.1 h h2), sub_self, Pi.zero_apply, smul_zero]
  choose E hE hE' using h1
  obtain ⟨i, hi, hik, hmin⟩ := exists_forall_pair_subset P.family.nested hS hk
  refine ⟨fun z i => scaleRatio (P.chart.toFun z).2.2 S {i, k} • E i z, ⟨i, hi, ?_⟩, ?_⟩
  · show scaleRatio _ S {i, k} • E i z₀ ≠ 0
    rw [scaleRatio, Finset.prod_eq_one fun T _ => if_neg fun h => h.2 (hmin T.1 T.2 h.1), one_smul]
    exact hE i hi hik
  · filter_upwards [eventually_all.2 hE'] with z hz
    refine ⟨contDiffAt_pi.2 fun i => ((contDiff_scaleRatio _ _).comp (contDiff_snd.comp
      (contDiff_snd.comp P.chart.contDiff_toFun))).contDiffAt.smul (hz i).1, fun i hi => ?_⟩
    rw [smul_smul, commonScale_mul_scaleRatio _ fun T _ h => ?_, ← (hz i).2 hi, add_sub_cancel]
    exact Finset.insert_subset (h hi) (Finset.singleton_subset_iff.2 (h hk))

end ConfigurationPiece

end Manifold

end
