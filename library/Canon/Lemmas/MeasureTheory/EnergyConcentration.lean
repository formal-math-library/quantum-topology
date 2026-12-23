/-
Weak limits and concentration points of measures of bounded mass on a compact metric space.
-/
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Concentration of measures of bounded mass

A sequence of measures of bounded mass on a compact metric space has a weakly convergent
subsequence, and only finitely many points carry at least a given mass `ε` of the limit.  Every
other point has a closed ball that eventually carries less than `ε` along the subsequence.  This
is the first step of bubbling arguments, the measures being energy densities.

## Main results

* `MeasureTheory.FiniteMeasure.exists_tendsto_subseq`: the subsequence.
* `MeasureTheory.FiniteMeasure.exists_concentration_finset`: the finite set of points where mass
  concentrates and the small balls about all others.
-/

open Filter Metric Set
open scoped Topology ENNReal NNReal

namespace MeasureTheory.FiniteMeasure

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X]
  [BorelSpace X]

/-- A sequence of measures of bounded mass on a compact metric space has a weakly convergent
subsequence. -/
theorem exists_tendsto_subseq (μs : ℕ → FiniteMeasure X) {C : ℝ≥0} (hC : ∀ n, (μs n).mass ≤ C) :
    ∃ μ : FiniteMeasure X, μ.mass ≤ C ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (μs ∘ φ) atTop (𝓝 μ) := by
  obtain ⟨m, hm, φ, hφ, hlim⟩ :=
    isCompact_Icc.tendsto_subseq fun n => (⟨zero_le, hC n⟩ : (μs n).mass ∈ Set.Icc 0 C)
  rcases eq_or_ne m 0 with rfl | hm0
  · exact ⟨0, by simp, φ, hφ, tendsto_zero_of_tendsto_zero_mass hlim⟩
  rcases isEmpty_or_nonempty X with hX | hX
  · exact absurd (tendsto_nhds_unique hlim
      (tendsto_const_nhds.congr fun n => by
        simp [show μs (φ n) = 0 from toMeasure_injective (Measure.eq_zero_of_isEmpty _)])) hm0
  obtain ⟨ν, -, ψ, hψ, hν⟩ := isCompact_univ.tendsto_subseq
    fun n => Set.mem_univ (μs (φ n)).normalize
  have hmass : (m • ν.toFiniteMeasure).mass = m := by
    change (m • ν.toFiniteMeasure) univ = m
    rw [smul_apply, show ν.toFiniteMeasure univ = 1 from ν.mass_toFiniteMeasure, smul_eq_mul,
      mul_one]
  have hnz : m • ν.toFiniteMeasure ≠ 0 := by rw [← mass_nonzero_iff, hmass]; exact hm0
  have hnorm : (m • ν.toFiniteMeasure).normalize = ν := by
    refine ProbabilityMeasure.eq_of_forall_apply_eq _ _ fun s _ => ?_
    rw [normalize_eq_of_nonzero _ hnz, hmass, smul_apply, smul_eq_mul, inv_mul_cancel_left₀ hm0]
    rfl
  refine ⟨m • ν.toFiniteMeasure, hmass.symm ▸ hm.2, φ ∘ ψ, hφ.comp hψ, ?_⟩
  exact tendsto_of_tendsto_normalize_testAgainstNN_of_tendsto_mass (by rw [hnorm]; exact hν)
    (by rw [hmass]; exact hlim.comp hψ.tendsto_atTop)

omit [CompactSpace X] in
/-- If measures converge weakly to `μ` and the point `x` has mass less than `ε` for `μ`, then some
closed ball about `x` eventually has mass less than `ε`. -/
theorem exists_closedBall_eventually_lt {ι : Type*} {L : Filter ι} {μs : ι → FiniteMeasure X}
    {μ : FiniteMeasure X} (h : Tendsto μs L (𝓝 μ)) {x : X} {ε : ℝ≥0∞}
    (hx : (μ : Measure X) {x} < ε) :
    ∃ r > (0 : ℝ), ∀ᶠ i in L, (μs i : Measure X) (closedBall x r) < ε := by
  have hr : ∀ n : ℕ, (0 : ℝ) < 1 / (n + 1) := fun n => Nat.one_div_pos_of_nat
  have hlim : Tendsto (fun n : ℕ => (μ : Measure X) (closedBall x (1 / (n + 1)))) atTop
      (𝓝 ((μ : Measure X) {x})) := by
    have hset : ⋂ n : ℕ, closedBall x (1 / ((n : ℝ) + 1)) = {x} := by
      ext y
      simp only [Set.mem_iInter, mem_closedBall, Set.mem_singleton_iff]
      refine ⟨fun hy => ?_, fun hy n => by simpa [hy] using (hr n).le⟩
      exact dist_le_zero.1 (ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat hy)
    rw [← hset]
    exact tendsto_measure_iInter_atTop (fun n => measurableSet_closedBall.nullMeasurableSet)
      (fun a b hab => closedBall_subset_closedBall (Nat.one_div_le_one_div hab))
      ⟨0, measure_ne_top _ _⟩
  obtain ⟨n, hn⟩ := (hlim.eventually_lt_const hx).exists
  exact ⟨_, hr n, eventually_lt_of_limsup_lt
    ((limsup_measure_closed_le_of_tendsto h isClosed_closedBall).trans_lt hn)⟩

/-- For a sequence of measures of mass at most `C` and a positive `ε` there are a subsequence with
a weak limit and at most `C / ε` points off which every point has a closed ball that eventually
has mass less than `ε`. -/
theorem exists_concentration_finset (μs : ℕ → FiniteMeasure X) {C ε : ℝ≥0}
    (hC : ∀ n, (μs n).mass ≤ C) (hε : 0 < ε) :
    ∃ (μ : FiniteMeasure X) (φ : ℕ → ℕ) (S : Finset X), StrictMono φ ∧
      Tendsto (μs ∘ φ) atTop (𝓝 μ) ∧ μ.mass ≤ C ∧ (S.card : ℝ≥0) * ε ≤ C ∧
      (∀ x, x ∈ S ↔ (ε : ℝ≥0∞) ≤ (μ : Measure X) {x}) ∧
      ∀ x ∉ S, ∃ r > (0 : ℝ), ∀ᶠ n in atTop,
        (μs (φ n) : Measure X) (closedBall x r) < (ε : ℝ≥0∞) := by
  obtain ⟨μ, hμ, φ, hφ, hlim⟩ := exists_tendsto_subseq μs hC
  have hsum : ∀ T : Finset X, (∀ x ∈ T, (ε : ℝ≥0∞) ≤ (μ : Measure X) {x}) →
      (T.card : ℝ≥0) * ε ≤ C := by
    intro T hT
    have h1 : (T.card : ℝ≥0∞) * ε ≤ (μ : Measure X) T := by
      rw [← sum_measure_singleton, ← nsmul_eq_mul]
      exact Finset.card_nsmul_le_sum _ _ _ hT
    have h2 : (μ : Measure X) T ≤ (C : ℝ≥0∞) :=
      (measure_mono (Set.subset_univ _)).trans (by
        rw [← ennreal_coeFn_eq_coeFn_toMeasure]
        exact_mod_cast hμ)
    exact_mod_cast h1.trans h2
  have hfin : {x | (ε : ℝ≥0∞) ≤ (μ : Measure X) {x}}.Finite := by
    by_contra hinf
    obtain ⟨n, hn⟩ := exists_nat_gt (C / ε)
    obtain ⟨T, hT, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf n
    have h := hsum T fun x hx => hT hx
    rw [hcard, ← le_div_iff₀ hε] at h
    exact absurd h (not_le.2 hn)
  refine ⟨μ, φ, hfin.toFinset, hφ, hlim, hμ, hsum _ fun x hx => hfin.mem_toFinset.1 hx,
    fun x => hfin.mem_toFinset, fun x hx => ?_⟩
  exact exists_closedBall_eventually_lt hlim (not_le.1 fun h => hx (hfin.mem_toFinset.2 h))

end MeasureTheory.FiniteMeasure
