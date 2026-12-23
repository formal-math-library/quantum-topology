/-
The complement of a disc in a connected open set.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Connected

/-!
# The complement of a disc

* `Virtual.isPreconnected_annulus`: an open annulus of the plane is connected.
* `Virtual.isPreconnected_diff_disc`: removing an embedded closed disc from a connected open subset
  of a Hausdorff space leaves a connected set.
-/

open Set

namespace Virtual

/-- The open annulus between the radii `1` and `r` in the plane is connected. -/
theorem isPreconnected_annulus (r : ℝ) :
    IsPreconnected (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r \ Metric.closedBall 0 1) := by
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    have h := Module.lt_rank_of_lt_finrank (R := ℝ) (M := EuclideanSpace ℝ (Fin 2)) (n := 1)
      (by rw [finrank_euclideanSpace_fin]; norm_num)
    exact_mod_cast h
  have hS : IsPreconnected (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    (isConnected_sphere hrank 0 zero_le_one).isPreconnected
  have hprod : IsPreconnected (Ioo (1 : ℝ) r ×ˢ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    isPreconnected_Ioo.prod hS
  have him : (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => p.1 • p.2) ''
      (Ioo (1 : ℝ) r ×ˢ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) =
        Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r \ Metric.closedBall 0 1 := by
    ext x
    simp only [mem_image, mem_prod, mem_Ioo, mem_sphere_iff_norm, sub_zero, Prod.exists,
      mem_sdiff, Metric.mem_ball, dist_zero_right, Metric.mem_closedBall, not_le]
    constructor
    · rintro ⟨t, u, ⟨⟨ht1, ht2⟩, hu⟩, rfl⟩
      rw [norm_smul, hu, mul_one, Real.norm_of_nonneg (by linarith)]
      exact ⟨ht2, ht1⟩
    · rintro ⟨h1, h2⟩
      refine ⟨‖x‖, ‖x‖⁻¹ • x, ⟨⟨h2, h1⟩, ?_⟩, ?_⟩
      · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (by linarith)]
      · rw [smul_smul, mul_inv_cancel₀ (by linarith), one_smul]
  rw [← him]
  exact hprod.image _ (continuous_fst.smul continuous_snd).continuousOn

/-- Removing an embedded closed disc from a connected open subset of a Hausdorff space leaves a
connected set.  The disc is the image of the closed unit disc under an injective continuous
open map of the plane which carries a slightly larger open disc into the subset. -/
theorem isPreconnected_diff_disc {X : Type*} [TopologicalSpace X] [T2Space X] {s : Set X}
    (hs : IsPreconnected s) (hso : IsOpen s) {d : EuclideanSpace ℝ (Fin 2) → X} (hd : Continuous d)
    (hinj : Function.Injective d) (hopen : IsOpenMap d) {r : ℝ} (hr : 1 < r)
    (hsub : d '' Metric.ball 0 r ⊆ s) :
    IsPreconnected (s \ d '' Metric.closedBall 0 1) := by
  have hDc : IsClosed (d '' Metric.closedBall 0 1) :=
    ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).image hd).isClosed
  have hUo : IsOpen (d '' Metric.ball 0 r) := hopen _ Metric.isOpen_ball
  have hA : IsPreconnected (d '' (Metric.ball 0 r \ Metric.closedBall 0 1)) :=
    (isPreconnected_annulus r).image d hd.continuousOn
  have hAT : d '' (Metric.ball 0 r \ Metric.closedBall 0 1) ⊆ s \ d '' Metric.closedBall 0 1 := by
    rintro _ ⟨x, ⟨hx1, hx2⟩, rfl⟩
    refine ⟨hsub ⟨x, hx1, rfl⟩, ?_⟩
    rintro ⟨y, hy, hxy⟩
    exact hx2 (hinj hxy ▸ hy)
  have hUA : d '' Metric.ball 0 r ⊆
      d '' (Metric.ball 0 r \ Metric.closedBall 0 1) ∪ d '' Metric.closedBall 0 1 := by
    rintro _ ⟨x, hx, rfl⟩
    by_cases h : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
    · exact Or.inr ⟨x, h, rfl⟩
    · exact Or.inl ⟨x, ⟨hx, h⟩, rfl⟩
  have hDU : d '' Metric.closedBall 0 1 ⊆ d '' Metric.ball 0 r :=
    image_mono (Metric.closedBall_subset_ball hr)
  have hTo : IsOpen (s \ d '' Metric.closedBall 0 1) := hso.sdiff hDc
  -- if the annulus lies in one of two disjoint open pieces of the complement, the other is empty
  have key : ∀ u v : Set X, IsOpen u → IsOpen v → Disjoint u v →
      u ⊆ s \ d '' Metric.closedBall 0 1 → v ⊆ s \ d '' Metric.closedBall 0 1 →
      s \ d '' Metric.closedBall 0 1 ⊆ u ∪ v →
      d '' (Metric.ball 0 r \ Metric.closedBall 0 1) ⊆ u → u.Nonempty → ¬ v.Nonempty := by
    intro u v hu hv huv hus hvs hcov hAu hune hvne
    have hcov' : s ⊆ (u ∪ d '' Metric.ball 0 r) ∪ v := by
      intro x hx
      by_cases hxD : x ∈ d '' Metric.closedBall 0 1
      · exact Or.inl (Or.inr (hDU hxD))
      · rcases hcov ⟨hx, hxD⟩ with h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inr h
    obtain ⟨a, ha⟩ := hune
    obtain ⟨b, hb⟩ := hvne
    obtain ⟨x, -, hx1, hx2⟩ := hs _ _ (hu.union hUo) hv hcov' ⟨a, (hus ha).1, Or.inl ha⟩
      ⟨b, (hvs hb).1, hb⟩
    rcases hx1 with h | h
    · exact Set.disjoint_left.1 huv h hx2
    · rcases hUA h with h' | h'
      · exact Set.disjoint_left.1 huv (hAu h') hx2
      · exact (hvs hx2).2 h'
  intro u v hu hv hcov hune hvne
  by_contra hemp
  have hdisj : Disjoint (u ∩ (s \ d '' Metric.closedBall 0 1))
      (v ∩ (s \ d '' Metric.closedBall 0 1)) := by
    rw [Set.disjoint_left]
    rintro x ⟨hxu, hxT⟩ ⟨hxv, -⟩
    exact hemp ⟨x, hxT, hxu, hxv⟩
  have hcovT : s \ d '' Metric.closedBall 0 1 ⊆
      u ∩ (s \ d '' Metric.closedBall 0 1) ∪ v ∩ (s \ d '' Metric.closedBall 0 1) :=
    fun x hx => (hcov hx).imp (fun h => ⟨h, hx⟩) (fun h => ⟨h, hx⟩)
  have hune' : (u ∩ (s \ d '' Metric.closedBall 0 1)).Nonempty := by
    obtain ⟨x, hxT, hxu⟩ := hune
    exact ⟨x, hxu, hxT⟩
  have hvne' : (v ∩ (s \ d '' Metric.closedBall 0 1)).Nonempty := by
    obtain ⟨x, hxT, hxv⟩ := hvne
    exact ⟨x, hxv, hxT⟩
  rcases hA.subset_or_subset (hu.inter hTo) (hv.inter hTo) hdisj (hAT.trans hcovT) with h | h
  · exact key _ _ (hu.inter hTo) (hv.inter hTo) hdisj inter_subset_right inter_subset_right
      hcovT h hune' hvne'
  · exact key _ _ (hv.inter hTo) (hu.inter hTo) hdisj.symm inter_subset_right inter_subset_right
      (fun x hx => (hcovT hx).symm) h hvne' hune'

end Virtual
