/-
Square integrability of powers of the distance to the axis.
-/
import Canon.Gauge.NahmPole.Chart
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Powers of the distance to the axis `x¹ = x² = y = 0`

Near a point of the axis in the half space the distance to the axis, here in the maximum norm, has
square integrable power `p` exactly for `-3/2 < p`.

## Main results

* `KapustinWitten.AxisPower.memLp_axisDistance_iff`: that criterion on a half box.
-/

open Set Filter MeasureTheory
open scoped Topology ENNReal

noncomputable section

namespace KapustinWitten.AxisPower

/-- The largest of `|x¹|`, `|x²|` and `|y|`. -/
def axisDistance (z : Coord) : ℝ := ‖(Fin.tail z : Fin 3 → ℝ)‖

/-- The half box `|x⁰ - a| < r`, distance less than `r`, `0 < y`. -/
def halfBox (a r : ℝ) : Set Coord :=
  {z | z 0 ∈ Ioo (a - r) (a + r) ∧ axisDistance z < r ∧ 0 < z 3}

theorem continuous_axisDistance : Continuous axisDistance := by
  unfold axisDistance Fin.tail
  fun_prop

theorem axisDistance_pos {z : Coord} (hz : 0 < z 3) : 0 < axisDistance z :=
  lt_of_lt_of_le hz (le_trans (le_abs_self _) (norm_le_pi_norm (Fin.tail z : Fin 3 → ℝ) 2))

theorem measurableSet_halfBox (a r : ℝ) : MeasurableSet (halfBox a r) :=
  ((measurable_pi_apply 0) measurableSet_Ioo).inter
    ((continuous_axisDistance.measurable measurableSet_Iio).inter
      ((measurable_pi_apply 3) measurableSet_Ioi))

/-- A power of the norm on the upper half of a ball of `ℝ³` is integrable exactly above `-3`. -/
theorem integrableOn_halfBall_iff {r : ℝ} (hr : 0 < r) (p : ℝ) :
    IntegrableOn (fun w : Fin 3 → ℝ => ‖w‖ ^ p) {w | ‖w‖ < r ∧ 0 < w 2} ↔ -3 < p := by
  have hball : IntegrableOn (fun w : Fin 3 → ℝ => ‖w‖ ^ p) {w | ‖w‖ < r} ↔ -3 < p := by
    rw [← integrable_indicator_iff (measurableSet_lt measurable_norm measurable_const),
      show ({w : Fin 3 → ℝ | ‖w‖ < r}.indicator fun w => ‖w‖ ^ p) =
        fun w => (Iio r).indicator (fun t : ℝ => t ^ p) ‖w‖ from funext fun w => by
          by_cases h : ‖w‖ < r <;> simp [h],
      integrable_fun_norm_addHaar]
    simp only [Module.finrank_fin_fun, Nat.add_one_sub_one, smul_eq_mul]
    have he : EqOn (fun t : ℝ => t ^ 2 * (Iio r).indicator (fun t : ℝ => t ^ p) t)
        ((Iio r).indicator fun t : ℝ => t ^ (p + 2)) (Ioi 0) := fun t ht => by
      by_cases h : t < r
      · simp only [indicator_of_mem (mem_Iio.2 h)]
        rw [Real.rpow_add ht, mul_comm, Real.rpow_two]
      · simp [h]
    rw [integrableOn_congr_fun he measurableSet_Ioi, IntegrableOn,
      integrable_indicator_iff measurableSet_Iio, IntegrableOn,
      Measure.restrict_restrict measurableSet_Iio, Iio_inter_Ioi, ← IntegrableOn,
      intervalIntegral.integrableOn_Ioo_rpow_iff hr]
    constructor <;> intro h <;> linarith
  refine ⟨fun h => hball.1 ?_, fun h => (hball.2 h).mono_set fun w hw => hw.1⟩
  have hneg : IntegrableOn (fun w : Fin 3 → ℝ => ‖w‖ ^ p) {w | ‖w‖ < r ∧ w 2 < 0} := by
    have h' :=
      ((Measure.measurePreserving_neg (volume : Measure (Fin 3 → ℝ))).integrableOn_comp_preimage
      (MeasurableEquiv.neg (Fin 3 → ℝ)).measurableEmbedding).2 h
    have hs : Neg.neg ⁻¹' {w : Fin 3 → ℝ | ‖w‖ < r ∧ 0 < w 2} = {w | ‖w‖ < r ∧ w 2 < 0} := by
      ext w; simp
    rw [hs] at h'
    simpa [Function.comp_def] using h'
  have hnull : volume {w : Fin 3 → ℝ | w 2 = 0} = 0 := by
    rw [show {w : Fin 3 → ℝ | w 2 = 0} = univ.pi fun i => if i = 2 then {0} else univ by
      ext w; simp only [mem_ofPred_eq, mem_univ_pi]
      exact ⟨fun h i => by split_ifs with hi <;> simp [hi, h], fun h => by simpa using h 2⟩,
      volume_pi, Measure.pi_pi]
    exact Finset.prod_eq_zero (Finset.mem_univ 2) (by simp)
  refine ((h.union hneg).mono_set_ae ?_)
  have hne : ∀ᵐ w : Fin 3 → ℝ, w 2 ≠ 0 := by
    rw [ae_iff]
    simpa using hnull
  filter_upwards [hne] with w hw hwr
  rcases lt_or_gt_of_ne hw with h | h
  · exact Or.inr ⟨hwr, h⟩
  · exact Or.inl ⟨hwr, h⟩

/-- Near a point of the axis `axisDistance ^ p` is square integrable exactly for `-3/2 < p`. -/
theorem memLp_axisDistance_iff (a : ℝ) {r : ℝ} (hr : 0 < r) (p : ℝ) :
    MemLp (fun z : Coord => axisDistance z ^ p) 2 (volume.restrict (halfBox a r)) ↔
      -(3 / 2) < p := by
  rw [memLp_two_iff_integrable_sq
    (continuous_axisDistance.measurable.pow_const p).aestronglyMeasurable]
  have e : (fun z : Coord => (axisDistance z ^ p) ^ 2) =ᵐ[volume.restrict (halfBox a r)]
      fun z => ‖(Fin.tail z : Fin 3 → ℝ)‖ ^ (2 * p) := Eventually.of_forall fun z => by
    show (axisDistance z ^ p) ^ 2 = axisDistance z ^ (2 * p)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by exact norm_nonneg _)]
    norm_num [mul_comm]
  rw [integrable_congr e]
  set e₀ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) 0
  have hmp : MeasurePreserving e₀ volume volume := volume_preserving_piFinSuccAbove _ 0
  have hpre : halfBox a r = e₀ ⁻¹' (Ioo (a - r) (a + r) ×ˢ
      {w : Fin 3 → ℝ | ‖w‖ < r ∧ 0 < w 2}) := by
    ext z
    simp [halfBox, axisDistance, e₀, Fin.tail, MeasurableEquiv.piFinSuccAbove,
      Fin.insertNthEquiv]
  have hfun : (fun z : Coord => ‖(Fin.tail z : Fin 3 → ℝ)‖ ^ (2 * p)) =
      ((fun w : Fin 3 → ℝ => ‖w‖ ^ (2 * p)) ∘ Prod.snd) ∘ e₀ := by
    funext z
    simp [e₀, MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv,
      Function.comp_def]
  rw [hpre, hfun, ← IntegrableOn, hmp.integrableOn_comp_preimage e₀.measurableEmbedding,
    IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict,
    ← integrable_map_measure ((measurable_norm.pow_const _).aestronglyMeasurable)
      measurable_snd.aemeasurable, Measure.map_snd_prod, integrable_smul_measure
      (by simp [Real.volume_Ioo, hr]) (by simp [Real.volume_Ioo]),
    ← IntegrableOn, integrableOn_halfBall_iff hr]
  constructor <;> intro h <;> linarith

end KapustinWitten.AxisPower

end
