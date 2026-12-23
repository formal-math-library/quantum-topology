/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.Energy
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.GaugeDistance
import Canon.Lemmas.InstantonFloer.Closed.RelativeDegree

/-!
# The energy lost in a limit is a multiple of the period

Let solutions on `[a, b]` converge uniformly at both ends, in gauges `g n` at `a` and `h n` at `b`,
with bounded vector fields there.  The functional then converges at the ends up to the degrees of
the gauges, so the energies differ from `2π²` times the drop between the limits by `2π²` times
the degree of the gauge that relates `g n` and `h n`.  If the energies converge, this degree is
eventually a constant integer.  If the limits are the values of one solution on either side of a
time at which energy concentrates, this integer is positive.

## Main results

* `FarTopology.InstantonClosed.tendsto_perturbedChernSimons_add_gaugeDegree`: the values converge
  up to degrees.
* `FarTopology.InstantonClosed.exists_int_lost_energy`: the lost energy is a multiple of `2π²`.
* `FarTopology.InstantonClosed.exists_one_le_lost_energy`: it is positive at a concentration time.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter MeasureTheory

noncomputable section

namespace FarTopology.InstantonClosed

open InstantonFloer.Closed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] [T2Space M] {e : OrientedFrame o} (P : PerturbationFamily e) (π : P.Element)

/-- **The functional converges up to degrees.**  If connections converge uniformly in gauges `g n`
and their vector fields are bounded, their values plus the degrees converge to that of the
limit. -/
theorem tendsto_perturbedChernSimons_add_gaugeDegree {A : ℕ → Form M} {B : Form M} {V : ℝ}
    (hA : ∀ n, IsConnection (A n)) (hB : IsConnection B) {g : ℕ → M → ℍ[ℝ]}
    (hg : ∀ n, g n ∈ gaugeGroup M) (hV : ∀ᶠ n in atTop, ∀ i x, ‖vectorField P π (A n) i x‖ ≤ V)
    (h : ∀ i, TendstoUniformly (fun n => gaugeTransform e (g n) (A n) i) (B i) atTop) :
    Tendsto (fun n => perturbedChernSimons P π (A n) + gaugeDegree e (g n)) atTop
      (𝓝 (perturbedChernSimons P π B)) := by
  obtain ⟨K, hK0, hK⟩ := exists_abs_perturbedChernSimons_sub_le_of_vectorField P π
  set W := max V (supNorm (vectorField P π B))
  have hBW : ∀ i x, ‖vectorField P π B i x‖ ≤ W := fun i x =>
    (norm_le_supNorm (fun j => (isConnection_vectorField P π hB j).1.continuous) i x).trans
      (le_max_right _ _)
  have hW : 0 ≤ W := (supNorm_nonneg _).trans (le_max_right _ _)
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨δ, hδ, hδ1, hδε⟩ : ∃ δ > 0, δ ≤ 1 ∧ K * (2 + W) * δ < ε :=
    ⟨min 1 (ε / (K * (2 + W) + 1)), lt_min one_pos (by positivity), min_le_left _ _,
      lt_of_lt_of_le (mul_lt_mul_of_pos_right (lt_add_one _) (lt_min one_pos (by positivity)))
        ((mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_eq
          (mul_div_cancel₀ _ (by positivity)))⟩
  filter_upwards [hV, eventually_all.2 fun i => Metric.tendstoUniformly_iff.1 (h i) δ hδ]
    with n hn hd
  rw [Real.dist_eq, ← perturbedChernSimons_gaugeTransform P π (hA n) (hg n)]
  refine lt_of_le_of_lt (hK B _ W δ hB (isConnection_gaugeTransform e (hg n) (hA n)) hW hδ.le hBW
    (fun i x => (norm_vectorField_gaugeTransform P π (hA n) (hg n) i x).trans_le
      ((hn i x).trans (le_max_left _ _)))
    fun i x => ?_) (lt_of_le_of_lt ?_ hδε)
  · rw [← dist_eq_norm, dist_comm]
    exact (hd i x).le
  · refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hK0) hδ.le
    linarith [pow_le_one₀ (n := 2) hδ.le hδ1]

variable {P π} {A : ℕ → ℝ → Form M} {a b : ℝ} {Ba Bb : Form M} {g h : ℕ → M → ℍ[ℝ]} {V : ℝ}

/-- The energies differ from the drop between the limits by the degrees of the relating gauge
transformations. -/
theorem tendsto_energy_sub_gaugeDegree (hab : a ≤ b) (hA : ∀ n, IsSmoothPath (A n))
    (hA' : ∀ n t, IsConnection (A n t))
    (hflow : ∀ n, ∀ t ∈ Icc a b, formVelocity (A n) t = vectorField P π (A n t))
    (hBa : IsConnection Ba) (hBb : IsConnection Bb) (hg : ∀ n, g n ∈ gaugeGroup M)
    (hh : ∀ n, h n ∈ gaugeGroup M)
    (hVa : ∀ᶠ n in atTop, ∀ i x, ‖vectorField P π (A n a) i x‖ ≤ V)
    (hVb : ∀ᶠ n in atTop, ∀ i x, ‖vectorField P π (A n b) i x‖ ≤ V)
    (ha : ∀ i, TendstoUniformly (fun n => gaugeTransform e (g n) (A n a) i) (Ba i) atTop)
    (hb : ∀ i, TendstoUniformly (fun n => gaugeTransform e (h n) (A n b) i) (Bb i) atTop) :
    Tendsto (fun n => (∫ t in Icc a b, l2Inner e (formVelocity (A n) t) (formVelocity (A n) t)) -
        2 * Real.pi ^ 2 * gaugeDegree e (fun x => star (g n x) * h n x)) atTop
      (𝓝 (2 * Real.pi ^ 2 * (perturbedChernSimons P π Ba - perturbedChernSimons P π Bb))) := by
  refine (((tendsto_perturbedChernSimons_add_gaugeDegree P π (fun n => hA' n a) hBa hg hVa ha).sub
    (tendsto_perturbedChernSimons_add_gaugeDegree P π (fun n => hA' n b) hBb hh hVb hb)).const_mul
      (2 * Real.pi ^ 2)).congr fun n => ?_
  rw [integral_Icc_energy (hA n) (hA' n) hab (hflow n),
    gaugeDegree_star_mul (hg n) (hh n)]
  ring

/-- **The lost energy is a multiple of the period.**  If the energies converge, the degree of the
relating gauge transformations is eventually a constant integer, and the limit energy exceeds the
drop between the limits by this integer, in units of `2π²`. -/
theorem exists_int_lost_energy (hab : a ≤ b) (hA : ∀ n, IsSmoothPath (A n))
    (hA' : ∀ n t, IsConnection (A n t))
    (hflow : ∀ n, ∀ t ∈ Icc a b, formVelocity (A n) t = vectorField P π (A n t))
    (hBa : IsConnection Ba) (hBb : IsConnection Bb) (hg : ∀ n, g n ∈ gaugeGroup M)
    (hh : ∀ n, h n ∈ gaugeGroup M)
    (hVa : ∀ᶠ n in atTop, ∀ i x, ‖vectorField P π (A n a) i x‖ ≤ V)
    (hVb : ∀ᶠ n in atTop, ∀ i x, ‖vectorField P π (A n b) i x‖ ≤ V)
    (ha : ∀ i, TendstoUniformly (fun n => gaugeTransform e (g n) (A n a) i) (Ba i) atTop)
    (hb : ∀ i, TendstoUniformly (fun n => gaugeTransform e (h n) (A n b) i) (Bb i) atTop)
    {E : ℝ} (hE : Tendsto (fun n => ∫ t in Icc a b,
      l2Inner e (formVelocity (A n) t) (formVelocity (A n) t)) atTop (𝓝 E)) :
    ∃ k : ℤ, (∀ᶠ n in atTop, gaugeDegree e (fun x => star (g n x) * h n x) = k) ∧
      E = 2 * Real.pi ^ 2 * (perturbedChernSimons P π Ba - perturbedChernSimons P π Bb + k) := by
  have hlim := (hE.sub (tendsto_energy_sub_gaugeDegree hab hA hA' hflow hBa hBb hg hh hVa hVb
    ha hb)).div_const (2 * Real.pi ^ 2)
  choose d hd using fun n =>
    exists_int_gaugeDegree_eq e (mul_mem_gaugeGroup (star_mem_gaugeGroup (hg n)) (hh n))
  simp only [sub_sub_cancel] at hlim
  replace hlim := hlim.congr fun n => 
    (mul_div_cancel_left₀ _ (show (2 * Real.pi ^ 2 : ℝ) ≠ 0 by positivity)).trans (hd n)
  obtain ⟨k, hk⟩ : (E - 2 * Real.pi ^ 2 * (perturbedChernSimons P π Ba -
      perturbedChernSimons P π Bb)) / (2 * Real.pi ^ 2) ∈ range ((↑) : ℤ → ℝ) :=
    Int.isClosedEmbedding_coe_real.isClosed_range.mem_of_tendsto hlim
      (.of_forall fun n => mem_range_self (d n))
  refine ⟨k, ?_, ?_⟩
  · rw [← hk] at hlim
    filter_upwards [Metric.tendsto_nhds.1 hlim 1 one_pos] with n hn
    rw [hd n, Int.cast_inj]
    rw [Real.dist_eq] at hn
    exact sub_eq_zero.1 (Int.abs_lt_one_iff.1 (by exact_mod_cast hn))
  · rw [eq_comm, div_eq_iff (by positivity)] at hk
    linarith

/-- **Concentration costs at least one period.**  Let solutions converge to a solution `B` on either
side of a time `t₀` in gauges `g n` and `h n` that do not depend on time, and let an energy `ε`
concentrate at `t₀`.  Then the energy lost is a positive multiple of the period, with the degree of
the relating gauge transformations. -/
theorem exists_one_le_lost_energy {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo a b) (hA : ∀ n, IsSmoothPath (A n))
    (hA' : ∀ n t, IsConnection (A n t))
    (hflow : ∀ n, ∀ t ∈ Icc a b, formVelocity (A n) t = vectorField P π (A n t))
    {B : ℝ → Form M} (hB : IsSmoothPath B) (hB' : ∀ t, IsConnection (B t))
    (hBflow : ∀ t ∈ Icc a b, formVelocity B t = vectorField P π (B t))
    (hg : ∀ n, g n ∈ gaugeGroup M) (hh : ∀ n, h n ∈ gaugeGroup M)
    (hV : ∀ t ∈ Icc a b, t ≠ t₀ →
      ∃ V : ℝ, ∀ᶠ n in atTop, ∀ i x, ‖vectorField P π (A n t) i x‖ ≤ V)
    (hl : ∀ t ∈ Ico a t₀, ∀ i,
      TendstoUniformly (fun n => gaugeTransform e (g n) (A n t) i) (B t i) atTop)
    (hr : ∀ t ∈ Ioc t₀ b, ∀ i,
      TendstoUniformly (fun n => gaugeTransform e (h n) (A n t) i) (B t i) atTop)
    {ε : ℝ} (hε : 0 < ε) (hconc : ∀ δ > 0, ∀ᶠ n in atTop,
      ε ≤ ∫ t in Icc (t₀ - δ) (t₀ + δ), l2Inner e (formVelocity (A n) t) (formVelocity (A n) t))
    {E : ℝ} (hE : Tendsto (fun n => ∫ t in Icc a b,
      l2Inner e (formVelocity (A n) t) (formVelocity (A n) t)) atTop (𝓝 E)) :
    ∃ k : ℤ, 1 ≤ k ∧ (∀ᶠ n in atTop, gaugeDegree e (fun x => star (g n x) * h n x) = k) ∧
      E = (∫ t in Icc a b, l2Inner e (formVelocity B t) (formVelocity B t)) +
        2 * Real.pi ^ 2 * k := by
  have hab := (ht₀.1.trans ht₀.2).le
  -- on every interval about `t₀`
  have key : ∀ s ∈ Ico a t₀, ∀ s' ∈ Ioc t₀ b,
      Tendsto (fun n => (∫ t in Icc s s', l2Inner e (formVelocity (A n) t) (formVelocity (A n) t)) -
          2 * Real.pi ^ 2 * gaugeDegree e (fun x => star (g n x) * h n x)) atTop
        (𝓝 (∫ t in Icc s s', l2Inner e (formVelocity B t) (formVelocity B t))) := by
    intro s hs s' hs'
    have hsub : Icc s s' ⊆ Icc a b := Icc_subset_Icc hs.1 hs'.2
    have hss' : s ≤ s' := (hs.2.trans hs'.1).le
    obtain ⟨U, hU⟩ := hV s (hsub (left_mem_Icc.2 hss')) hs.2.ne
    obtain ⟨U', hU'⟩ := hV s' (hsub (right_mem_Icc.2 hss')) hs'.1.ne'
    rw [integral_Icc_energy hB hB' hss' fun t ht => hBflow t (hsub ht)]
    exact tendsto_energy_sub_gaugeDegree hss' hA hA' (fun n t ht => hflow n t (hsub ht)) (hB' s)
      (hB' s') hg hh (hU.mono fun n hn i x => (hn i x).trans (le_max_left U U'))
      (hU'.mono fun n hn i x => (hn i x).trans (le_max_right U U')) (hl s hs) (hr s' hs')
  obtain ⟨V, hVa⟩ := hV a (left_mem_Icc.2 hab) ht₀.1.ne
  obtain ⟨V', hVb⟩ := hV b (right_mem_Icc.2 hab) ht₀.2.ne'
  obtain ⟨k, hk, hEk⟩ := exists_int_lost_energy hab hA hA' hflow (hB' a) (hB' b) hg hh
    (hVa.mono fun n hn i x => (hn i x).trans (le_max_left V V'))
    (hVb.mono fun n hn i x => (hn i x).trans (le_max_right V V'))
    (hl a ⟨le_rfl, ht₀.1⟩) (hr b ⟨ht₀.2, le_rfl⟩) hE
  refine ⟨k, ?_, hk, by rw [hEk, integral_Icc_energy hB hB' hab hBflow]; ring⟩
  -- the energy of `B` near `t₀` is small
  set F := fun t => l2Inner e (formVelocity B t) (formVelocity B t)
  obtain ⟨L, hL⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    (continuous_energy e hB).continuousOn
  obtain ⟨δ, hδ, hδa, hδb, hδε⟩ : ∃ δ > 0, δ < t₀ - a ∧ δ < b - t₀ ∧ |L| * (2 * δ) < ε / 2 := by
    have := sub_pos.2 ht₀.1
    have := sub_pos.2 ht₀.2
    refine ⟨min (min ((t₀ - a) / 2) ((b - t₀) / 2)) (ε / (8 * (|L| + 1))),
      lt_min (lt_min (by linarith) (by linarith)) (by positivity), ?_, ?_, ?_⟩
    · linarith [min_le_left (min ((t₀ - a) / 2) ((b - t₀) / 2)) (ε / (8 * (|L| + 1))),
        min_le_left ((t₀ - a) / 2) ((b - t₀) / 2)]
    · linarith [min_le_left (min ((t₀ - a) / 2) ((b - t₀) / 2)) (ε / (8 * (|L| + 1))),
        min_le_right ((t₀ - a) / 2) ((b - t₀) / 2)]
    · have h1 := (le_div_iff₀ (by positivity)).1
        (min_le_right (min ((t₀ - a) / 2) ((b - t₀) / 2)) (ε / (8 * (|L| + 1))))
      nlinarith [abs_nonneg L]
  have hs : t₀ - δ ∈ Ico a t₀ := ⟨by linarith, by linarith⟩
  have hs' : t₀ + δ ∈ Ioc t₀ b := ⟨by linarith, by linarith⟩
  have hsmall : ∫ t in Icc (t₀ - δ) (t₀ + δ), F t ≤ |L| * (2 * δ) := by
    refine (le_abs_self _).trans ((norm_setIntegral_le_of_norm_le_const (C := |L|) ?_
      fun t ht => (hL t ⟨hs.1.trans ht.1, ht.2.trans hs'.2⟩).trans (le_abs_self L)).trans_eq ?_)
    · rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
    · rw [Real.volume_real_Icc_of_le (by linarith)]; ring
  have hlow : ε ≤ (∫ t in Icc (t₀ - δ) (t₀ + δ), F t) + 2 * Real.pi ^ 2 * k := by
    refine ge_of_tendsto (((key _ hs _ hs').add_const (2 * Real.pi ^ 2 * k)).congr'
      (hk.mono fun n hn => ?_)) (hconc δ hδ)
    rw [hn, sub_add_cancel]
  by_contra hk0
  have : (k : ℝ) ≤ 0 := by exact_mod_cast Int.lt_add_one_iff.1 (not_le.1 hk0 : k < 0 + 1)
  nlinarith [mul_nonneg (sq_nonneg Real.pi) (neg_nonneg.2 this)]

end FarTopology.InstantonClosed

end
