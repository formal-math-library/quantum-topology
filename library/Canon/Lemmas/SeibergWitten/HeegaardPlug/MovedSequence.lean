/-
Translations without energy of sequences of solutions on a manifold with a plug.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Subsequences
import Canon.Lemmas.SeibergWitten.LargeField.MovedPath

/-!
# Translations without energy

Far up and far down a sequence of solutions on a manifold with a plug has translations with little
energy.

## Main results

* `SeibergWitten.HeegaardPlug.IsPlugSequence.exists_shift_tendsto_energy`: translations without
  energy in the limit.
* `SeibergWitten.HeegaardPlug.IsPlugSequence.exists_tendsto_energy`: the energy near visible points.
-/

open Filter Manifold MeasureTheory Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : ℕ → Set (S × ℝ)} {T L : ℝ}
  {F : ∀ n, PlugField o ι a b c (thin n) T L} [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  {A : ℕ → Set M} {D : ℝ} {P : PathSequence o}

/-- Among translations that tend to the ends of the line there are some with little energy, for
infinitely many paths. -/
theorem IsPlugSequence.exists_frequently_energy_le (h : IsPlugSequence F A D P) {s : ℕ → ℝ}
    (hs : Tendsto (fun i => |s i|) atTop atTop) {ε m : ℝ} (hε : 0 < ε) (hm : 0 ≤ m) (i₀ : ℕ) :
    ∃ i ≥ i₀, ∃ᶠ n in atTop, P.energy n (s i - m) (s i + m) (A n)ᶜ ≤ ε := by
  by_contra! H
  obtain ⟨K, hK⟩ := exists_nat_gt (D / ε)
  -- disjoint intervals
  obtain ⟨I, hI, hI0, hId⟩ : ∃ I : Finset ℕ, I.card = K ∧ (∀ i ∈ I, i₀ ≤ i) ∧
      (I : Set ℕ).PairwiseDisjoint fun i => Ioc (s i - m) (s i + m) := by
    clear hK
    induction K with
    | zero => exact ⟨∅, by simp⟩
    | succ K hK =>
      obtain ⟨I, hI, hI0, hId⟩ := hK
      obtain ⟨i, hi0, hi⟩ := ((eventually_ge_atTop i₀).and ((eventually_all_finset I).2 fun j _ =>
        hs.eventually_gt_atTop (|s j| + 2 * m))).exists
      have hiI : i ∉ I := fun h => by linarith [hi i h]
      refine ⟨insert i I, by rw [Finset.card_insert_of_notMem hiI, hI],
        fun j hj => (Finset.mem_insert.1 hj).elim (fun h => h ▸ hi0) (hI0 j), ?_⟩
      rw [Finset.coe_insert]
      refine hId.insert_of_notMem (by simpa using hiI) fun j hj =>
        disjoint_left.2 fun t ht ht' => ?_
      have h1 := hi j hj
      have h2 := abs_sub_abs_le_abs_sub (s i) (s j)
      have h3 : |s i - s j| ≤ 2 * m := abs_le.2 ⟨by linarith [ht.1, ht.2, ht'.1, ht'.2],
        by linarith [ht.1, ht.2, ht'.1, ht'.2]⟩
      linarith
  obtain ⟨n, hn, hr⟩ := (((eventually_all_finset I).2 fun i hi => H i (hI0 i hi)).and
    (P.tendsto_strength.eventually_gt_atTop 0)).exists
  set S := ∑ i ∈ I, (|s i| + m) + 1
  have hS (i : ℕ) (hi : i ∈ I) : |s i| + m ≤ S :=
    (Finset.single_le_sum (f := fun i => |s i| + m) (fun _ _ => by positivity) hi).trans
      (le_add_of_nonneg_right zero_le_one)
  have h1 := (h.isPathOn n S).sum_integral_le hr.le (by positivity) (I := I)
    (s := fun i => s i - m) (t := fun i => s i + m)
    (fun i hi => ⟨by linarith [hS i hi, neg_abs_le (s i)], by linarith,
      by linarith [hS i hi, le_abs_self (s i)]⟩) hId
  have h2 : ∑ i ∈ I, P.energy n (s i - m) (s i + m) (A n)ᶜ ≤ D := by
    simp only [PathSequence.energy]
    rw [← Finset.sum_div, div_le_iff₀ hr]
    exact h1
  have h3 : K • ε ≤ ∑ i ∈ I, P.energy n (s i - m) (s i + m) (A n)ᶜ :=
    hI ▸ Finset.card_nsmul_le_sum I _ _ fun i hi => (hn i hi).le
  rw [div_lt_iff₀ hε] at hK
  rw [nsmul_eq_mul] at h3
  linarith

/-- **Translations without energy** in the limit: of the paths `n`, moved by the numbers `s i`, one
can choose a sequence for which the energy on each interval tends to zero. It has all properties
`Q j i n` that hold for large `i` and `n`. -/
theorem IsPlugSequence.exists_shift_tendsto_energy (h : IsPlugSequence F A D P) {s : ℕ → ℝ}
    (hs : Tendsto (fun i => |s i|) atTop atTop) {Q : ℕ → ℕ → ℕ → Prop}
    (hQ : ∀ j, ∀ᶠ i in atTop, ∀ᶠ n in atTop, Q j i n) :
    ∃ (φ : ℕ → ℕ) (hφ : StrictMono φ) (k : ℕ → ℕ),
      IsPlugSequence (fun n => F (φ n)) (fun n => A (φ n)) D ((P.comp hφ).shift fun n => s (k n)) ∧
      (∀ S, Tendsto (fun n => ((P.comp hφ).shift fun n => s (k n)).energy n (-S) S (A (φ n))ᶜ) atTop
        (𝓝 0)) ∧ ∀ j, ∀ᶠ n in atTop, Q j (k n) (φ n) := by
  have h1 (m : ℕ) : ∃ i, ∃ᶠ n in atTop, P.energy n (s i - m) (s i + m) (A n)ᶜ ≤ 1 / (m + 1) ∧
      0 < P.strength n ∧ ∀ j ∈ Finset.range (m + 1), Q j i n := by
    obtain ⟨i₀, hi₀⟩ := eventually_atTop.1 ((eventually_all_finset (Finset.range (m + 1))).2
      fun j _ => hQ j)
    obtain ⟨i, hi, h2⟩ := h.exists_frequently_energy_le hs (ε := 1 / (m + 1)) (by positivity)
      m.cast_nonneg i₀
    exact ⟨i, h2.and_eventually ((P.tendsto_strength.eventually_gt_atTop 0).and
      ((eventually_all_finset _).2 fun j hj => hi₀ i hi j hj))⟩
  choose k hk using h1
  obtain ⟨φ, hφ, h2⟩ := extraction_forall_of_frequently hk
  have h3 := (h.comp hφ).shift (fun n => (h2 n).2.1) fun n => s (k n)
  set P' := (P.comp hφ).shift fun n => s (k n)
  have h4 (S : ℝ) (hS : 0 ≤ S) : Tendsto (fun n => P'.energy n (-S) S (A (φ n))ᶜ) atTop (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun n => ?_) ?_ tendsto_one_div_add_atTop_nhds_zero_nat
    · exact div_nonneg (intervalIntegral.integral_nonneg (neg_le_self hS) fun _ _ =>
        integral_nonneg fun _ => add_nonneg (sq_nonneg _) (mul_nonneg (h2 n).2.1.le (sq_nonneg _)))
          (h2 n).2.1.le
    · filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop S] with n hn
      refine le_trans (div_le_div_of_nonneg_right ?_ (h2 n).2.1.le) (h2 n).1
      have h5 := LargeField.integral_energy_comp_add_const (e := (P.field (φ n)).frame)
        (z := P.path (φ n)) (r := P.strength (φ n)) (U := (A (φ n))ᶜ) (s (k n)) (-n) n
      rw [neg_add_eq_sub, add_comm (n : ℝ)] at h5
      refine le_trans ?_ h5.le
      obtain h6 | ⟨y, hy⟩ := (A (φ n))ᶜ.eq_empty_or_nonempty
      · simp [h6]
      · exact LargeField.integral_le_integral_of_subset (he := (P'.field n).isFrame)
          (LargeField.continuous_energyDensity
            ((h3.isPathOn n 1).isPathAt 0 (by simp) y hy).smooth)
              (fun _ => add_nonneg (sq_nonneg _) (mul_nonneg (h2 n).2.1.le (sq_nonneg _)))
                subset_rfl hn n.cast_nonneg
  refine ⟨φ, hφ, k, h3, fun S => ?_, fun j => ?_⟩
  · obtain hS | hS := le_total 0 S
    · exact h4 S hS
    · have h5 := (h4 (-S) (neg_nonneg.2 hS)).neg
      rw [neg_zero, neg_neg] at h5
      refine h5.congr fun n => ?_
      rw [PathSequence.energy, PathSequence.energy, intervalIntegral.integral_symm, neg_div,
        neg_neg]
  · filter_upwards [eventually_ge_atTop j] with n hn
    exact (h2 n).2.2 j (Finset.mem_range.2 (by lia))

/-- If there is no energy in the limit away from the handles, then there is none near each visible
point. -/
theorem IsPlugSequence.exists_tendsto_energy (h : IsPlugSequence F A D P)
    (hE : ∀ S, Tendsto (fun n => P.energy n (-S) S (A n)ᶜ) atTop (𝓝 0)) {x : M}
    (hx : x ∈ (F 0).visible) :
    ∃ U ∈ 𝓝 x, ∀ S, Tendsto (fun n => P.energy n (-S) S U) atTop (𝓝 0) := by
  obtain ⟨pa, hpa, pb, hpb, h1⟩ := eventually_prod_iff.1 (h.eventually_notMem x hx)
  have hr := P.tendsto_strength.eventually_gt_atTop 0
  have h2 (S : ℝ) (hS : 0 ≤ S) :
      Tendsto (fun n => P.energy n (-S) S {y | pb y}) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (hE S)
    · filter_upwards [hr] with n hn
      exact div_nonneg (intervalIntegral.integral_nonneg (neg_le_self hS) fun _ _ =>
        integral_nonneg fun _ => by positivity) hn.le
    · filter_upwards [hr, hpa] with n hn hn'
      exact div_le_div_of_nonneg_right (LargeField.integral_le_integral_of_subset
        (he := (P.field n).isFrame) (LargeField.continuous_energyDensity
          ((h.isPathOn n 1).isPathAt 0 (by simp) x (h1 hn' (mem_of_mem_nhds hpb))).smooth)
            (fun _ => by positivity) (fun _ hy => h1 hn' hy) le_rfl hS) hn.le
  refine ⟨_, hpb, fun S => ?_⟩
  obtain hS | hS := le_total 0 S
  · exact h2 S hS
  · have h3 := (h2 (-S) (neg_nonneg.2 hS)).neg
    rw [neg_zero, neg_neg] at h3
    refine h3.congr fun n => ?_
    rw [PathSequence.energy, PathSequence.energy, intervalIntegral.integral_symm, neg_div, neg_neg]

end SeibergWitten.HeegaardPlug
