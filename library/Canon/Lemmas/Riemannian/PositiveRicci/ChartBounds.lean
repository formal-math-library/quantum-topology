/-
Bounds on compact sets of coordinates.
-/
import Canon.Lemmas.Riemannian.Coordinate.Defs

/-!
# Bounds on compact sets of coordinates

* `Riemannian.Coord.exists_bounds_of_isMetricOn`: a metric in coordinates is comparable with the
  Euclidean product on a compact set.
* `Riemannian.Coord.norm_inv_smul_fderiv_le`: the norm of `dr/r` from its components.
-/

open scoped ContDiff Topology
open Set

namespace Riemannian

namespace Coord

variable {n : ℕ}

/-- A metric is comparable with the Euclidean product on a compact set of coordinates. -/
theorem exists_bounds_of_isMetricOn {G : Space n → Space n →L[ℝ]
      Space n →L[ℝ] ℝ} {U K : Set (Space n)} (hG : IsMetricOn G U) (hK : IsCompact K)
    (hKU : K ⊆ U) :
    ∃ c > 0, ∀ y ∈ K, ∀ v, c * ‖v‖ ^ 2 ≤ G y v v ∧ G y v v ≤ c⁻¹ * ‖v‖ ^ 2 := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, by simp⟩
  set S : Set (Space n × Space n) := K ×ˢ Metric.sphere 0 1 with hS
  have hSc : IsCompact S := hK.prod (isCompact_sphere 0 1)
  have hcont : ContinuousOn (fun p : Space n × Space n => G p.1 p.2 p.2) S :=
    (((hG.contDiffOn.continuousOn.mono hKU).comp continuous_fst.continuousOn
      fun p hp => hp.1).clm_apply continuous_snd.continuousOn).clm_apply continuous_snd.continuousOn
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨1, one_pos, fun y _ v => ?_⟩
    simp [Subsingleton.elim v 0]
  have hSne : S.Nonempty := hne.prod ⟨vec ⟨0, hn⟩, by simp⟩
  obtain ⟨p, hp, hmin⟩ := hSc.exists_isMinOn hSne hcont
  obtain ⟨q, hq, hmax⟩ := hSc.exists_isMaxOn hSne hcont
  have hp2 : p.2 ≠ 0 := fun h => by simpa [h] using hp.2
  have hmp := hG.pos _ (hKU hp.1) _ hp2
  set m := G p.1 p.2 p.2
  set m' := G q.1 q.2 q.2
  have hm' : 0 < max m' 1 := lt_max_of_lt_right one_pos
  refine ⟨min m (max m' 1)⁻¹, lt_min hmp (inv_pos.2 hm'), fun y hy v => ?_⟩
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hu : (y, ‖v‖⁻¹ • v) ∈ S := ⟨hy, by simp [norm_smul, hn.ne']⟩
  have e : G y (‖v‖⁻¹ • v) (‖v‖⁻¹ • v) = G y v v / ‖v‖ ^ 2 := by
    simp only [map_smul, smul_apply, smul_eq_mul]
    field_simp
  have h1 : m ≤ G y v v / ‖v‖ ^ 2 := e ▸ hmin hu
  have h2 : G y v v / ‖v‖ ^ 2 ≤ m' := e ▸ hmax hu
  rw [le_div_iff₀ (by positivity)] at h1
  rw [div_le_iff₀ (by positivity)] at h2
  refine ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans h1, h2.trans ?_⟩
  refine mul_le_mul_of_nonneg_right ((le_max_left m' 1).trans ?_) (sq_nonneg _)
  rw [le_inv_comm₀ hm' (lt_min hmp (inv_pos.2 hm'))]
  exact min_le_right _ _

/-- The logarithmic derivative in terms of the partial derivatives. -/
theorem norm_inv_smul_fderiv_le {r : Space n → ℝ} {y : Space n} {B : ℝ}
    (h : ∀ i, |pd i r y / r y| ≤ B) : ‖(r y)⁻¹ • fderiv ℝ r y‖ ≤ n * B := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ContinuousLinearMap.opNorm_le_bound _ (by simp) fun v => ?_
    simp [Subsingleton.elim v 0]
  have hB : 0 ≤ B := (abs_nonneg _).trans (h ⟨0, hn⟩)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [smul_apply, fderiv_apply_eq_sum, Real.norm_eq_abs, smul_eq_mul, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i, |(r y)⁻¹ * (v i * pd i r y)| ≤ ∑ _i : Fin n, ‖v‖ * B := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [show (r y)⁻¹ * (v i * pd i r y) = v i * (pd i r y / r y) by ring, abs_mul]
        exact mul_le_mul (PiLp.norm_apply_le v i) (h i) (abs_nonneg _) (norm_nonneg _)
    _ = _ := by simp; ring

end Coord

end Riemannian
