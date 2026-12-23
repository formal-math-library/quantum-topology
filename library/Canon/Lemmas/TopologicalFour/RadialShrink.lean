import Mathlib.Analysis.Convex.Star
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Topology.Order.IntermediateValue

/-!
# Radial homeomorphisms of a normed space that squeeze a star-convex set

For a closed set `K` that is star-convex about `c`, the distance to `K` grows along the rays from
`c`.  Hence scaling the rays by a positive increasing function of this distance is a homeomorphism;
where the function is `1` it fixes every point, and on `K` it is a homothety.

* `TopologicalFour.infDist_combo_le`: the distance to `K` along a segment from `c`;
* `TopologicalFour.exists_radial_homeomorph`: the homeomorphism.
-/

open Metric Set Filter Topology

namespace TopologicalFour

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E} {c : E}

/-- A nonempty star-convex set contains its centre. -/
theorem center_mem_of_starConvex (hK : StarConvex ℝ c K) (hne : K.Nonempty) : c ∈ K := by
  obtain ⟨k, hk⟩ := hne
  simpa using hK hk zero_le_one le_rfl (add_zero 1)

/-- Going towards the centre of a star-convex set shortens the distance to it proportionally. -/
theorem infDist_combo_le (hK : StarConvex ℝ c K) (hne : K.Nonempty) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) (x : E) : infDist (c + t • (x - c)) K ≤ t * infDist x K := by
  rcases eq_or_lt_of_le ht0 with rfl | htpos
  · simp [infDist_zero_of_mem (center_mem_of_starConvex hK hne)]
  · rw [← div_le_iff₀' htpos, le_infDist hne]
    intro k hk
    rw [div_le_iff₀' htpos]
    have hmem : (1 - t) • c + t • k ∈ K := hK hk (by linarith) ht0 (by ring)
    refine (infDist_le_dist_of_mem hmem).trans ?_
    rw [dist_eq_norm, dist_eq_norm,
      show c + t • (x - c) - ((1 - t) • c + t • k) = t • (x - k) by module,
      norm_smul, Real.norm_of_nonneg ht0]

/-- Scaling the rays from the centre of a star-convex set by an increasing positive function of
the distance to the set is a homeomorphism of the space. -/
theorem exists_radial_homeomorph [ProperSpace E] (hK : StarConvex ℝ c K) (hne : K.Nonempty)
    {φ : ℝ → ℝ} (hφc : Continuous φ) (hφm : Monotone φ) (hφ0 : 0 < φ 0) :
    ∃ h : E ≃ₜ E, ∀ x, h x = c + φ (infDist x K) • (x - c) := by
  set g : E → E := fun x => c + φ (infDist x K) • (x - c) with hg
  have hcont : Continuous g := by fun_prop
  have hpos : ∀ x, φ 0 ≤ φ (infDist x K) := fun x => hφm infDist_nonneg
  -- a point further out on a ray is scaled by no smaller a factor
  have key : ∀ x (t : ℝ), 1 ≤ t → φ (infDist x K) ≤ φ (infDist (c + t • (x - c)) K) := by
    intro x t ht
    refine hφm ?_
    have ht0 : 0 < t := zero_lt_one.trans_le ht
    have h1 := infDist_combo_le hK hne (inv_nonneg.2 ht0.le) (inv_le_one_of_one_le₀ ht)
      (c + t • (x - c))
    rw [show c + t⁻¹ • (c + t • (x - c) - c) = x by
      rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ ht0.ne', one_smul, add_sub_cancel]] at h1
    exact h1.trans (mul_le_of_le_one_left infDist_nonneg (inv_le_one_of_one_le₀ ht))
  have hinj : Function.Injective g := by
    intro x y hxy
    have e : φ (infDist x K) • (x - c) = φ (infDist y K) • (y - c) := add_left_cancel hxy
    wlog hle : φ (infDist y K) ≤ φ (infDist x K) generalizing x y
    · exact (this hxy.symm e.symm (le_of_not_ge hle)).symm
    have hy0 := hφ0.trans_le (hpos y)
    have hy : y = c + (φ (infDist x K) / φ (infDist y K)) • (x - c) := by
      rw [div_eq_inv_mul, ← smul_smul, e, smul_smul, inv_mul_cancel₀ hy0.ne', one_smul,
        add_sub_cancel]
    have hge := (key x _ (by rwa [le_div_iff₀ hy0, one_mul])).trans_eq
      (congrArg (fun z => φ (infDist z K)) hy.symm)
    rw [le_antisymm hge hle, div_self hy0.ne', one_smul, add_sub_cancel] at hy
    exact hy.symm
  have hsurj : Function.Surjective g := by
    intro z
    set G : ℝ → ℝ := fun t => φ (infDist (c + t • (z - c)) K) * t with hG
    have hT : (0 : ℝ) ≤ (φ 0)⁻¹ := inv_nonneg.2 hφ0.le
    have h1 : (1 : ℝ) ∈ Icc (G 0) (G (φ 0)⁻¹) := by
      refine ⟨by simp [hG], ?_⟩
      calc (1 : ℝ) = φ 0 * (φ 0)⁻¹ := (mul_inv_cancel₀ hφ0.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_right (hpos _) hT
    obtain ⟨t, -, ht⟩ := intermediate_value_Icc hT (by fun_prop) h1
    refine ⟨c + t • (z - c), ?_⟩
    simp only [hg, hG] at ht ⊢
    rw [add_sub_cancel_left, smul_smul, ht, one_smul, add_sub_cancel]
  have hproper : IsProperMap g := by
    refine isProperMap_iff_tendsto_cocompact.2 ⟨hcont, ?_⟩
    rw [← Metric.cobounded_eq_cocompact, ← comap_norm_atTop, Filter.tendsto_comap_iff]
    have hb : ∀ x, φ 0 * ‖x‖ - (φ 0 * ‖c‖ + ‖c‖) ≤ ‖g x‖ := by
      intro x
      have h1 : φ 0 * ‖x - c‖ ≤ ‖φ (infDist x K) • (x - c)‖ := by
        rw [norm_smul, Real.norm_of_nonneg (hφ0.trans_le (hpos x)).le]
        exact mul_le_mul_of_nonneg_right (hpos x) (norm_nonneg _)
      have h2 : φ 0 * (‖x‖ - ‖c‖) ≤ φ 0 * ‖x - c‖ :=
        mul_le_mul_of_nonneg_left (norm_sub_norm_le x c) hφ0.le
      have h3 : ‖φ (infDist x K) • (x - c)‖ ≤ ‖g x‖ + ‖c‖ :=
        (norm_le_add_norm_add _ c).trans_eq (by rw [add_comm (φ (infDist x K) • (x - c)) c])
      linarith
    refine tendsto_atTop_mono hb ?_
    exact tendsto_atTop_add_const_right _ _
      ((tendsto_comap (f := fun x : E => ‖x‖) (x := atTop)).const_mul_atTop hφ0)
  exact ⟨(Equiv.ofBijective g ⟨hinj, hsurj⟩).toHomeomorphOfContinuousClosed hcont
    hproper.isClosedMap, fun x => rfl⟩

end TopologicalFour
