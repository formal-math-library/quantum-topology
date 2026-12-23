/-
Limits of functions of degree -1 on three coordinates.
-/
import Canon.Lemmas.StatementNotions.NahmPole.Knot.Estimates.Transfer
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable

/-!
# Limits in square mean on every annulus

A sequence of functions of degree `-1` that is Cauchy in square mean on the annulus `2 ≤ R ≤ 3`
has a limit of degree `-1` in square mean on every annulus.

## Main results

* `KapustinWitten.KnotEstimate.exists_limit`: the limit.
-/

open Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace KapustinWitten.KnotEstimate

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- The indicator of an interval as a profile is measurable. -/
theorem measurable_annulus (a b : ℝ) : Measurable ((Icc a b).indicator (1 : ℝ → ℝ≥0∞)) :=
  measurable_one.indicator measurableSet_Icc

/-- **The limit.** -/
theorem exists_limit {f : ℕ → (Fin 3 → ℝ) → F} (hc : ∀ n, ContinuousOn (f n) upperThree)
    (hhom : ∀ n, ∀ c : ℝ, 0 < c → ∀ x ∈ upperThree, f n (c • x) = c⁻¹ • f n x)
    (hcauchy : ∀ ε > (0 : ℝ), ∃ N, ∀ i, N ≤ i → ∀ j, N ≤ j →
      baseMass (f i - f j) ≤ ENNReal.ofReal ε) :
    ∃ g : (Fin 3 → ℝ) → F, AEStronglyMeasurable g (volume.restrict upperThree) ∧
      (∀ c : ℝ, 0 < c → ∀ᵐ x ∂volume.restrict upperThree, g (c • x) = c⁻¹ • g x) ∧
      ∀ a b : ℝ, 0 < a → Tendsto
        (fun n => ∫⁻ x, (Icc a b).indicator 1 (radius x) * density (f n - g) x) atTop (𝓝 0) := by
  classical
  set U := upperThree
  have hU : MeasurableSet U := isOpen_upperThree.measurableSet
  have hd : ∀ i j a b, ∫⁻ x, (Icc a b).indicator 1 (radius x) * density (f i - f j) x =
      profileRatio ((Icc a b).indicator 1) * baseMass (f i - f j) := fun i j a b =>
    lintegral_profile ((hc i).sub (hc j))
      (fun c hc' x hx => by simp [hhom i c hc' x hx, hhom j c hc' x hx, smul_sub])
      (measurable_annulus a b)
  choose M hM using fun k : ℕ => hcauchy ((1 / 4 : ℝ) ^ k) (by positivity)
  set σ : ℕ → ℕ := fun k => (Finset.range (k + 1)).sup M + k
  have hσ : ∀ k, M k ≤ σ k ∧ σ k ≤ σ (k + 1) := fun k =>
    ⟨(Finset.le_sup (Finset.self_mem_range_succ k)).trans (Nat.le_add_right _ _),
      Nat.add_le_add (Finset.sup_mono (by simp)) (Nat.le_succ k)⟩
  have hσk : ∀ k, k ≤ σ k := fun k => Nat.le_add_left _ _
  -- almost everywhere the chosen subsequence converges
  have hann : ∀ m : ℕ, ∀ᵐ x ∂volume.restrict U, radius x ∈ Icc (1 / ((m : ℝ) + 1)) (m + 1) →
      ∃ l, Tendsto (fun k => f (σ k) x) atTop (𝓝 l) := by
    intro m
    set I := Icc (1 / ((m : ℝ) + 1)) ((m : ℝ) + 1)
    set d : ℕ → (Fin 3 → ℝ) → ℝ≥0∞ := fun k x =>
      ENNReal.ofReal ((2 : ℝ) ^ k) * (I.indicator 1 (radius x) *
        density (f (σ (k + 1)) - f (σ k)) x)
    have hdm : ∀ k, Measurable (d k) := fun k => (((measurable_annulus _ _).comp
      measurable_radius).mul (measurable_density ((hc _).sub (hc _)))).const_mul _
    have hκ : profileRatio (I.indicator 1) ≠ ⊤ := ENNReal.div_ne_top
      (profileLength_ne_top (a := 1 / ((m : ℝ) + 1)) (b := m + 1) (by positivity) 1 fun s => by
        simp [I, Pi.one_def]) annulusLength_ne.1
    have hsum : ∫⁻ x, ∑' k, d k x ≤
        profileRatio (I.indicator 1) * ENNReal.ofReal 2 := by
      rw [lintegral_tsum fun k => (hdm k).aemeasurable]
      calc ∑' k, ∫⁻ x, d k x
          ≤ ∑' k : ℕ, profileRatio (I.indicator 1) * ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := by
            refine ENNReal.tsum_le_tsum fun k => ?_
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hd, mul_left_comm]
            refine mul_le_mul_right ((mul_le_mul_right (hM k _
              ((hσ k).1.trans (hσ k).2) _ (hσ k).1) _).trans_eq ?_) _
            rw [← ENNReal.ofReal_mul (by positivity), ← mul_pow]
            norm_num
        _ = _ := by
            rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
              summable_geometric_two, tsum_geometric_two]
    filter_upwards [ae_restrict_of_ae (ae_lt_top (Measurable.tsum hdm)
      (ne_top_of_le_ne_top (ENNReal.mul_ne_top hκ ENNReal.ofReal_ne_top) hsum)),
      ae_restrict_mem hU] with x hx hxU hxI
    set T := (∑' k, d k x).toReal
    have hR := radius_pos hxU
    set q := Real.sqrt (1 / 2)
    have hb : ∀ k, dist (f (σ k) x) (f (σ (k + 1)) x) ≤ Real.sqrt (radius x * T) * q ^ k := by
      intro k
      have h1 : (2 : ℝ) ^ k * ((radius x)⁻¹ * ‖f (σ (k + 1)) x - f (σ k) x‖ ^ 2) ≤ T := by
        rw [← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg,
          ENNReal.ofReal_mul (pow_nonneg zero_le_two k), ENNReal.ofReal_toReal hx.ne]
        refine le_trans (le_of_eq ?_) (ENNReal.le_tsum k)
        simp only [d, density, indicator_of_mem (show x ∈ upperThree from hxU),
          indicator_of_mem hxI, Pi.one_apply, one_mul, Pi.sub_apply]
      have h2 : ‖f (σ (k + 1)) x - f (σ k) x‖ ^ 2 ≤ radius x * T * (1 / 2 : ℝ) ^ k := by
        have e : (2 : ℝ) ^ k * ((radius x)⁻¹ * ‖f (σ (k + 1)) x - f (σ k) x‖ ^ 2) *
            (radius x * (1 / 2 : ℝ) ^ k) = ‖f (σ (k + 1)) x - f (σ k) x‖ ^ 2 := by
          rw [one_div, inv_pow]; field_simp
        rw [← e]
        refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq ?_
        ring
      rw [dist_eq_norm, norm_sub_rev, ← Real.sqrt_sq (norm_nonneg (f (σ (k + 1)) x - f (σ k) x))]
      refine (Real.sqrt_le_sqrt h2).trans_eq ?_
      rw [Real.sqrt_mul (mul_nonneg hR.le ENNReal.toReal_nonneg)]
      congr 1
      exact (Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)).2 (by
        rw [← mul_pow, Real.mul_self_sqrt (by norm_num)])
    exact cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric _ _
      ((Real.sqrt_lt' one_pos).2 (by norm_num)) hb)
  have hconv : ∀ᵐ x ∂volume.restrict U, ∃ l, Tendsto (fun k => f (σ k) x) atTop (𝓝 l) := by
    filter_upwards [ae_all_iff.2 hann, ae_restrict_mem hU] with x hx hxU
    have hR := radius_pos hxU
    obtain ⟨m, hm⟩ := exists_nat_gt (max (radius x) (radius x)⁻¹)
    refine hx m ⟨?_, ((le_max_left _ _).trans hm.le).trans (le_add_of_nonneg_right zero_le_one)⟩
    rw [one_div, inv_le_comm₀ (by positivity) hR]
    exact ((le_max_right _ _).trans hm.le).trans (le_add_of_nonneg_right zero_le_one)
  obtain ⟨g, hgm, hg⟩ := exists_stronglyMeasurable_limit_of_tendsto_ae
    (fun k => (hc (σ k)).aestronglyMeasurable hU) hconv
  refine ⟨g, hgm.aestronglyMeasurable, fun c hc' => ?_, fun a b ha => ?_⟩
  · have hq : Measure.QuasiMeasurePreserving (fun x : Fin 3 → ℝ => c • x) volume volume := by
      refine ⟨measurable_const_smul c, ?_⟩
      rw [Measure.map_addHaar_smul volume hc'.ne']
      exact Measure.smul_absolutelyContinuous
    filter_upwards [hg, ae_restrict_of_ae (hq.ae ((ae_restrict_iff' hU).1 hg)),
      ae_restrict_mem hU] with x hx hcx hxU
    refine tendsto_nhds_unique (hcx (show 0 < (c • x) 2 from mul_pos hc' hxU)) ?_
    exact (hx.const_smul c⁻¹).congr fun k => (hhom (σ k) c hc' x hxU).symm
  · set κ := profileRatio ((Icc a b).indicator 1)
    have hκ : κ ≠ ⊤ := ENNReal.div_ne_top
      (profileLength_ne_top (a := a) (b := b) ha 1 fun s => by simp [Pi.one_def]) annulusLength_ne.1
    refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
    obtain ⟨r, hr, hrε⟩ : ∃ r > (0 : ℝ), κ * ENNReal.ofReal r ≤ ε := by
      have ht : Tendsto (fun r : ℝ => κ * ENNReal.ofReal r) (𝓝[>] 0) (𝓝 0) := by
        have := ENNReal.Tendsto.const_mul ((ENNReal.continuous_ofReal.tendsto 0).mono_left
          (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))) (Or.inr hκ)
        simpa using this
      exact ((ENNReal.tendsto_nhds_zero.1 ht ε hε).and self_mem_nhdsWithin).exists.imp
        fun r hr => ⟨hr.2, hr.1⟩
    obtain ⟨N, hN⟩ := hcauchy r hr
    filter_upwards [eventually_ge_atTop N] with n hn
    set F' : ℕ → (Fin 3 → ℝ) → ℝ≥0∞ := fun k x =>
      (Icc a b).indicator 1 (radius x) * density (f n - f (σ k)) x
    calc ∫⁻ x, (Icc a b).indicator 1 (radius x) * density (f n - g) x
        = ∫⁻ x, liminf (fun k => F' k x) atTop := by
          refine lintegral_congr_ae ?_
          filter_upwards [(ae_restrict_iff' hU).1 hg] with x hx
          by_cases hxU : x ∈ U
          · refine (Tendsto.liminf_eq ?_).symm
            simp only [F', density, indicator_of_mem (show x ∈ upperThree from hxU), Pi.sub_apply]
            refine ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal
              ((((tendsto_const_nhds.sub (hx hxU)).norm).pow 2).const_mul _)) (Or.inr ?_)
            by_cases hm : radius x ∈ Icc a b <;> simp [hm]
          · simp [F', density_eq_zero _ x hxU]
      _ ≤ liminf (fun k => ∫⁻ x, F' k x) atTop := lintegral_liminf_le fun k =>
          ((measurable_annulus a b).comp measurable_radius).mul
            (measurable_density ((hc n).sub (hc _)))
      _ ≤ ε := by
          refine liminf_le_of_frequently_le' (Eventually.frequently ?_)
          filter_upwards [eventually_ge_atTop N] with k hk
          rw [hd]
          exact (mul_le_mul_right (hN n hn (σ k) (hk.trans (hσk k))) _).trans hrε

end KapustinWitten.KnotEstimate

end
