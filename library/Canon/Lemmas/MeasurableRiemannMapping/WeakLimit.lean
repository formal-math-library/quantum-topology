/-
Weak limits of sequences bounded in `L²` on bounded sets of the plane.
-/
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# Weak limits in local `L²`

A sequence of functions on the plane bounded in `L²` on each compact set has a subsequence
converging weakly against square integrable functions with compact support.  A positive weight,
small far out, turns the sequence into a bounded one in `L²` of the plane, so that the sequential
theorem of Banach and Alaoglu applies once.

## Main results

* `MeasurableRiemann.exists_subseq_tendsto_inner`: weak sequential compactness in a separable
  Hilbert space.
* `MeasurableRiemann.exists_subseq_tendsto_integral_mul`: the statement above.
-/

open Complex Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal ComplexConjugate InnerProductSpace

noncomputable section

namespace MeasurableRiemann

/-- A bounded sequence in a separable Hilbert space has a weakly convergent subsequence. -/
theorem exists_subseq_tendsto_inner {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H] {v : ℕ → H} {M : ℝ}
    (hv : ∀ n, ‖v n‖ ≤ M) :
    ∃ (u : H) (σ : ℕ → ℕ), StrictMono σ ∧
      ∀ y : H, Tendsto (fun n => ⟪v (σ n), y⟫_ℂ) atTop (𝓝 ⟪u, y⟫_ℂ) := by
  set w : ℕ → WeakDual ℂ H := fun n =>
    StrongDual.toWeakDual (InnerProductSpace.toDual ℂ H (v n)) with hw
  obtain ⟨a, -, σ, hσ, hlim⟩ := WeakDual.isSeqCompact_closedBall ℂ H 0 M (x := w) fun n => by
    simpa [hw, mem_closedBall, dist_zero_right] using hv n
  refine ⟨(InnerProductSpace.toDual ℂ H).symm (WeakDual.toStrongDual a), σ, hσ, fun y => ?_⟩
  rw [InnerProductSpace.toDual_symm_apply]
  refine (((WeakDual.eval_continuous y).tendsto a).comp hlim).congr fun n => ?_
  simp [hw, InnerProductSpace.toDual_apply_apply]

/-- A positive weight, bounded below on compact sets and small far out, which makes a sequence
bounded in `L²` on compact sets bounded in `L²` of the plane. -/
theorem exists_weight {g : ℕ → ℂ → ℂ}
    (hbd : ∀ K : Set ℂ, IsCompact K →
      ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ n, ∫⁻ z in K, ‖g n z‖ₑ ^ 2 ≤ C) :
    ∃ w : ℂ → ℝ, Measurable w ∧ (∀ z, 0 < w z) ∧
      (∀ K : Set ℂ, IsCompact K → ∃ c : ℝ, 0 < c ∧ ∀ z ∈ K, c ≤ w z) ∧
      ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ n, ∫⁻ z, ‖(w z : ℂ) * g n z‖ₑ ^ 2 ≤ C := by
  choose C hC hCb using fun j : ℕ => hbd (closedBall (0 : ℂ) (j + 1)) (isCompact_closedBall _ _)
  set c : ℕ → ℝ := fun j => min 1 (((1 / 2 : ℝ) ^ j) / (1 + (C j).toReal)) with hc
  have hc0 : ∀ j, 0 < c j := fun j => lt_min one_pos (by positivity)
  have hc2 : ∀ j, c j ^ 2 * (C j).toReal ≤ (1 / 2 : ℝ) ^ j := fun j => by
    calc c j ^ 2 * (C j).toReal ≤ c j * (C j).toReal := by
          gcongr
          exact pow_le_of_le_one (hc0 j).le (min_le_left _ _) two_ne_zero
      _ ≤ (1 / 2 : ℝ) ^ j / (1 + (C j).toReal) * (1 + (C j).toReal) :=
          mul_le_mul (min_le_right _ _) (by linarith) ENNReal.toReal_nonneg (by positivity)
      _ = _ := div_mul_cancel₀ _ (by positivity)
  set idx : ℂ → ℕ := fun z => ⌊‖z‖⌋₊ with hidx
  have hidxm : Measurable idx := Measurable.nat_floor measurable_norm
  refine ⟨fun z => c (idx z), (measurable_from_top (f := c)).comp hidxm, fun z => hc0 _,
    fun K hK => ?_, 2, by simp, fun n => ?_⟩
  · obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
    obtain ⟨j, -, hj⟩ := (Finset.range (⌊R⌋₊ + 1)).exists_min_image c ⟨0, by simp⟩
    exact ⟨c j, hc0 j, fun z hz => hj _ (by
      simpa [hidx, Nat.lt_succ_iff] using Nat.floor_mono (hR z hz))⟩
  · have hm : ∀ j : ℕ, MeasurableSet (idx ⁻¹' {j}) := fun j =>
      hidxm (measurableSet_singleton j)
    have hU : (⋃ j : ℕ, idx ⁻¹' {j}) = univ := by ext z; simp
    have hd : Pairwise (Disjoint on fun j : ℕ => idx ⁻¹' {j}) := fun i j hij =>
      Disjoint.preimage _ (by simpa using hij)
    rw [← setLIntegral_univ, ← hU, lintegral_iUnion hm hd]
    calc ∑' j, ∫⁻ z in idx ⁻¹' {j}, ‖(c (idx z) : ℂ) * g n z‖ₑ ^ 2
        ≤ ∑' j, (2⁻¹ : ℝ≥0∞) ^ j := ENNReal.tsum_le_tsum fun j => ?_
      _ = 2 := by rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
    calc ∫⁻ z in idx ⁻¹' {j}, ‖(c (idx z) : ℂ) * g n z‖ₑ ^ 2
        = ∫⁻ z in idx ⁻¹' {j}, ENNReal.ofReal (c j ^ 2) * ‖g n z‖ₑ ^ 2 := by
          refine setLIntegral_congr_fun (hm j) fun z hz => ?_
          simp only [mem_preimage, mem_singleton_iff] at hz
          rw [hz, enorm_mul, mul_pow, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (hc0 j), ← ENNReal.ofReal_pow (hc0 j).le]
      _ = ENNReal.ofReal (c j ^ 2) * ∫⁻ z in idx ⁻¹' {j}, ‖g n z‖ₑ ^ 2 :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (c j ^ 2) * C j := by
          gcongr
          refine (lintegral_mono_set fun z hz => ?_).trans (hCb j n)
          simp only [mem_preimage, mem_singleton_iff, hidx] at hz
          rw [mem_closedBall, dist_zero_right]
          exact_mod_cast (hz ▸ Nat.lt_floor_add_one ‖z‖).le
      _ = ENNReal.ofReal (c j ^ 2 * (C j).toReal) := by
          rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_toReal (hC j)]
      _ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ j) := ENNReal.ofReal_le_ofReal (hc2 j)
      _ = (2⁻¹ : ℝ≥0∞) ^ j := by
          rw [ENNReal.ofReal_pow (by norm_num), one_div, ENNReal.ofReal_inv_of_pos two_pos,
            ENNReal.ofReal_ofNat]

/-- A sequence bounded in `L²` on each compact set has a subsequence converging weakly to a
function in local `L²`, tested against square integrable functions with compact support. -/
theorem exists_subseq_tendsto_integral_mul {g : ℕ → ℂ → ℂ}
    (hg : ∀ n, AEStronglyMeasurable (g n) volume)
    (hbd : ∀ K : Set ℂ, IsCompact K →
      ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ n, ∫⁻ z in K, ‖g n z‖ₑ ^ 2 ≤ C) :
    ∃ (p : ℂ → ℂ) (σ : ℕ → ℕ), StrictMono σ ∧
      (∀ K : Set ℂ, IsCompact K → MemLp p 2 (volume.restrict K)) ∧
      ∀ h : ℂ → ℂ, MemLp h 2 volume → HasCompactSupport h →
        Tendsto (fun n => ∫ z, h z * g (σ n) z) atTop (𝓝 (∫ z, h z * p z)) := by
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  obtain ⟨w, hwm, hw0, hwK, C, hC, hCb⟩ := exists_weight hbd
  have hwc : Measurable fun z => (w z : ℂ) := measurable_ofReal.comp hwm
  have hsq : ∀ f : ℂ → ℂ, eLpNorm f 2 (volume : Measure ℂ) =
      (∫⁻ z, ‖f z‖ₑ ^ 2) ^ (1 / (2 : ℝ)) := fun f => by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top,
      ENNReal.toReal_ofNat]
    simp [ENNReal.rpow_ofNat]
  have hle : ∀ n, eLpNorm (fun z => (w z : ℂ) * g n z) 2 volume ≤ C ^ (1 / (2 : ℝ)) := fun n => by
    rw [hsq]
    exact ENNReal.rpow_le_rpow (hCb n) (by norm_num)
  have hCt : C ^ (1 / (2 : ℝ)) ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hC
  have hmem : ∀ n, MemLp (fun z => (w z : ℂ) * g n z) 2 volume := fun n =>
    ⟨hwc.aestronglyMeasurable.mul (hg n), (hle n).trans_lt hCt.lt_top⟩
  obtain ⟨u, σ, hσ, hlim⟩ := exists_subseq_tendsto_inner (v := fun n => (hmem n).toLp _)
    fun n => by
      rw [Lp.norm_toLp]
      exact ENNReal.toReal_mono hCt (hle n)
  refine ⟨fun z => u z / (w z : ℂ), σ, hσ, fun K hK => ?_, fun h hh hhc => ?_⟩
  · obtain ⟨c, hc, hcK⟩ := hwK K hK
    refine ((Lp.memLp u).restrict K).of_le_mul (c := c⁻¹)
      (((Lp.aestronglyMeasurable u).mul hwc.inv.aestronglyMeasurable).restrict.congr
        (ae_of_all _ fun z => by simp [div_eq_mul_inv])) ?_
    filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hw0 z), div_eq_inv_mul]
    gcongr
    exact hcK z hz
  · obtain ⟨c, hc, hcK⟩ := hwK _ hhc
    have hy : MemLp (fun z => h z / (w z : ℂ)) 2 volume := by
      refine hh.of_le_mul (c := c⁻¹) ((hh.1.mul hwc.inv.aestronglyMeasurable).congr
        (ae_of_all _ fun z => by simp [div_eq_mul_inv])) (ae_of_all _ fun z => ?_)
      by_cases hz : z ∈ tsupport h
      · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hw0 z), div_eq_inv_mul]
        gcongr
        exact hcK z hz
      · simp [image_eq_zero_of_notMem_tsupport hz]
    have hyc : MemLp (fun z => conj (h z / (w z : ℂ))) 2 volume :=
      hy.of_le ((continuous_conj.comp_aestronglyMeasurable hy.1))
        (ae_of_all _ fun z => by rw [RCLike.norm_conj])
    set y : Lp ℂ 2 (volume : Measure ℂ) := hyc.toLp _ with hy'
    have hlim' := ((continuous_conj.tendsto _).comp (hlim y))
    have key : ∀ (v : Lp ℂ 2 (volume : Measure ℂ)) (f : ℂ → ℂ),
        (∀ᵐ z, v z = (w z : ℂ) * f z) → conj ⟪v, y⟫_ℂ = ∫ z, h z * f z := fun v f hv => by
      rw [L2.inner_def, ← integral_conj]
      refine integral_congr_ae ?_
      filter_upwards [hv, hyc.coeFn_toLp] with z hz hyz
      simp only [hy'] at hyz ⊢
      rw [RCLike.inner_apply, hz, hyz]
      have hw1 : (w z : ℂ) ≠ 0 := ofReal_ne_zero.2 (hw0 z).ne'
      simp only [map_mul, map_div₀, RingHomCompTriple.comp_apply, RingHom.id_apply, conj_ofReal]
      field_simp
    rw [← key u _ (ae_of_all _ fun z =>
      (mul_div_cancel₀ (u z) (ofReal_ne_zero.2 (hw0 z).ne')).symm)]
    exact hlim'.congr fun n => key _ _ (hmem (σ n)).coeFn_toLp

end MeasurableRiemann
