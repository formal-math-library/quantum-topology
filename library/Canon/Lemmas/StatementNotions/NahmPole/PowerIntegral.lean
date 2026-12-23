/-
Square integrability of powers of the normal coordinate.
-/
import Canon.Gauge.NahmPole.Chart
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Square integrability of powers of `y`

On a box standing on `y = 0` the power `y ^ p` is square integrable exactly for `-1/2 < p`.

## Main results

* `KapustinWitten.BoundaryPower.memLp_rpow_box_iff`: that criterion.
* `KapustinWitten.BoundaryPower.memLp_rpow_smul`: sufficiency against a continuous function with
  compact support.
* `KapustinWitten.BoundaryPower.neg_half_lt_of_memLp`: necessity at a boundary point.
-/

open Set Filter MeasureTheory
open scoped Topology ENNReal

noncomputable section

namespace KapustinWitten.BoundaryPower

/-- The box `|xᵃ - x₀ᵃ| < r`, `0 < y < r` over the boundary point with coordinates `x₀`. -/
def box (x₀ : Coord) (r : ℝ) : Set Coord :=
  univ.pi fun μ => if μ = 3 then Ioo 0 r else Ioo (x₀ μ - r) (x₀ μ + r)

theorem measurableSet_box (x₀ : Coord) (r : ℝ) : MeasurableSet (box x₀ r) :=
  MeasurableSet.univ_pi fun μ => by split_ifs <;> exact measurableSet_Ioo

theorem mem_box_iff {x₀ z : Coord} {r : ℝ} :
    z ∈ box x₀ r ↔ (0 < z 3 ∧ z 3 < r) ∧ ∀ μ, μ ≠ 3 → |z μ - x₀ μ| < r := by
  simp only [box, mem_univ_pi]
  constructor
  · refine fun h => ⟨by simpa using h 3, fun μ hμ => ?_⟩
    have := h μ
    rw [if_neg hμ, mem_Ioo] at this
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  · rintro ⟨h3, h⟩ μ
    split_ifs with hμ
    · exact hμ ▸ h3
    · obtain ⟨a, b⟩ := abs_lt.1 (h μ hμ)
      exact ⟨by linarith, by linarith⟩

/-- On a box `y ^ p` is square integrable exactly for `-1/2 < p`. -/
theorem memLp_rpow_box_iff (x₀ : Coord) {r : ℝ} (hr : 0 < r) (p : ℝ) :
    MemLp (fun z : Coord => z 3 ^ p) 2 (volume.restrict (box x₀ r)) ↔ -(1 / 2) < p := by
  have hm : AEStronglyMeasurable (fun z : Coord => z 3 ^ p) (volume.restrict (box x₀ r)) :=
    ((measurable_pi_apply 3).pow_const p).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq hm]
  have e : (fun z : Coord => (z 3 ^ p) ^ 2) =ᵐ[volume.restrict (box x₀ r)]
      fun z => z 3 ^ (2 * p) := by
    filter_upwards [ae_restrict_mem (measurableSet_box x₀ r)] with z hz
    rw [← Real.rpow_natCast, ← Real.rpow_mul (mem_box_iff.1 hz).1.1.le]
    norm_num [mul_comm]
  rw [integrable_congr e, box, volume_pi, Measure.restrict_pi_pi,
    show (fun z : Coord => z 3 ^ (2 * p)) = (fun y : ℝ => y ^ (2 * p)) ∘ Function.eval 3 from rfl,
    ← integrable_map_measure (g := fun y : ℝ => y ^ (2 * p))
      (measurable_id.pow_const (2 * p)).aestronglyMeasurable
      (measurable_pi_apply _).aemeasurable, Measure.pi_map_eval]
  have h0 : ∀ μ : Fin 4, μ ≠ 3 →
      (volume.restrict (if μ = 3 then Ioo (0 : ℝ) r else Ioo (x₀ μ - r) (x₀ μ + r))) univ =
        ENNReal.ofReal (2 * r) := fun μ hμ => by
    simp [if_neg hμ, Real.volume_Ioo, two_mul]
  rw [Finset.prod_congr rfl fun μ hμ => h0 μ (Finset.ne_of_mem_erase hμ), integrable_smul_measure
    (by simp [Finset.prod_const, hr])
    (by simp [Finset.prod_const, ENNReal.pow_eq_top_iff, ENNReal.mul_eq_top]),
    if_pos rfl, ← IntegrableOn, intervalIntegral.integrableOn_Ioo_rpow_iff hr]
  constructor <;> intro h <;> linarith

/-- If `y ^ p` is square integrable on the points with `0 < y` near a boundary point, then
`-1/2 < p`. -/
theorem neg_half_lt_of_memLp {x₀ : Coord} (hx₀ : x₀ 3 = 0) {S U : Set Coord} (hU : U ∈ 𝓝 x₀)
    (hS : U ∩ {z | 0 < z 3} ⊆ S) {p : ℝ}
    (h : MemLp (fun z : Coord => z 3 ^ p) 2 (volume.restrict S)) : -(1 / 2) < p := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hU
  have hsub : box x₀ r ⊆ S := fun z hz => by
    obtain ⟨⟨h0, h1⟩, h2⟩ := mem_box_iff.1 hz
    refine hS ⟨hball ?_, h0⟩
    rw [Metric.mem_ball, dist_pi_lt_iff hr]
    intro μ
    rw [Real.dist_eq]
    rcases eq_or_ne μ 3 with rfl | hμ
    · rw [hx₀, sub_zero, abs_of_pos h0]
      exact h1
    · exact h2 μ hμ
  exact (memLp_rpow_box_iff x₀ hr p).1 (h.mono_measure (Measure.restrict_mono hsub le_rfl))

/-- For `-1/2 < p` a continuous function with compact support times `y ^ p` is square integrable
on the points with `0 < y`. -/
theorem memLp_rpow_smul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {F : Coord → V}
    (hF : Continuous F) (hc : HasCompactSupport F) {S : Set Coord} (hS : MeasurableSet S)
    (hpos : S ⊆ {z | 0 < z 3}) {p : ℝ} (hp : -(1 / 2) < p) :
    MemLp (fun z : Coord => z 3 ^ p • F z) 2 (volume.restrict S) := by
  obtain ⟨R, hR, hRs⟩ := hc.isBounded.subset_ball_lt 0 (0 : Coord)
  obtain ⟨C, hC⟩ := hF.bounded_above_of_compact_support hc
  have hb : MemLp ((box 0 R).indicator fun z : Coord => C * z 3 ^ p) 2 volume :=
    (memLp_indicator_iff_restrict (measurableSet_box 0 R)).2
      (((memLp_rpow_box_iff 0 hR p).2 hp).const_mul C)
  refine (hb.restrict S).of_le (((measurable_pi_apply 3).pow_const p).aestronglyMeasurable.smul
    hF.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem hS] with z hz
  have hy : 0 < z 3 := hpos hz
  by_cases hzs : z ∈ tsupport F
  · have hzb : z ∈ box 0 R := by
      have hn := hRs hzs
      rw [Metric.mem_ball, dist_pi_lt_iff hR] at hn
      refine mem_box_iff.2 ⟨⟨hy, ?_⟩, fun μ _ => ?_⟩
      · simpa [Real.dist_eq, abs_of_pos hy] using hn 3
      · simpa [Real.dist_eq] using hn μ
    rw [indicator_of_mem hzb, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hy.le p), mul_comm]
    exact le_trans (mul_le_mul_of_nonneg_right (hC z) (Real.rpow_nonneg hy.le p))
      (le_abs_self _)
  · simp [image_eq_zero_of_notMem_tsupport hzs]

end KapustinWitten.BoundaryPower

end
