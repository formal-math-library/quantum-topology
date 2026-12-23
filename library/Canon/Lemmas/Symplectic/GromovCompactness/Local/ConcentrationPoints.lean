/-
Points of concentration of a sequence of measures of bounded mass.
-/
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Points of concentration

Along a subsequence, measures of mass at most `A` on a metric space have only finitely many
points, in a given set, at which every closed ball eventually carries at least `q`, and every
other point of the set has a ball that eventually carries less.

## Main results

* `Symplectic.GromovCompactness.exists_subseq_concentrationPoints`: the subsequence.
* `Symplectic.GromovCompactness.exists_subseq_tendsto_mass`: masses at countably many sets.
-/

open Filter Set Metric MeasureTheory
open scoped Topology ENNReal

namespace Symplectic.GromovCompactness

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- **Points of concentration.**  A subsequence of measures of mass at most `A` has finitely many
points in `P` at which balls carry at least `q`, and all others have a ball carrying less. -/
theorem exists_subseq_concentrationPoints (μ : ℕ → Measure X) (P : Set X) {A q : ℝ} (hq : 0 < q)
    (hA : ∀ n, μ n univ ≤ ENNReal.ofReal A) :
    ∃ (φ : ℕ → ℕ) (B : Finset X), StrictMono φ ∧ ↑B ⊆ P ∧
      (∀ z ∈ B, ∀ r > 0, ∀ᶠ n in atTop, ENNReal.ofReal q ≤ μ (φ n) (closedBall z r)) ∧
      ∀ z ∈ P, z ∉ B →
        ∃ r > 0, ∀ᶠ n in atTop, μ (φ n) (closedBall z r) < ENNReal.ofReal q := by
  classical
  let State : ℕ → Prop := fun k => ∃ (φ : ℕ → ℕ) (s : Finset X), StrictMono φ ∧ s.card = k ∧
    ↑s ⊆ P ∧ ∀ z ∈ s, ∀ r > 0, ∀ᶠ n in atTop, ENNReal.ofReal q ≤ μ (φ n) (closedBall z r)
  have hbound : ∀ k, State k → k ≤ ⌈A / q⌉₊ := by
    rintro k ⟨φ, s, hφ, rfl, -, hs⟩
    rcases s.eq_empty_or_nonempty with rfl | hne
    · simp
    -- a radius for which the balls are disjoint
    obtain ⟨r, hr, hdisj⟩ : ∃ r > 0, (s : Set X).PairwiseDisjoint fun z => closedBall z r := by
      have h : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ p ∈ (s : Set X) ×ˢ (s : Set X),
          p.1 = p.2 ∨ 2 * r < dist p.1 p.2 :=
        ((s.finite_toSet.prod s.finite_toSet).eventually_all).2 fun p _ => by
          by_cases hp : p.1 = p.2
          · exact Eventually.of_forall fun _ => Or.inl hp
          · have : ∀ᶠ r in 𝓝 (0 : ℝ), 2 * r < dist p.1 p.2 :=
              (Continuous.tendsto (by fun_prop) 0).eventually_lt_const
                (by simpa using dist_pos.2 hp)
            exact (this.filter_mono nhdsWithin_le_nhds).mono fun r hr => Or.inr hr
      obtain ⟨r, hr, hr0⟩ := (h.and self_mem_nhdsWithin).exists
      refine ⟨r, hr0, fun a ha b hb hab => closedBall_disjoint_closedBall ?_⟩
      have := (hr (a, b) ⟨ha, hb⟩).resolve_left hab
      simp only at this
      linarith
    obtain ⟨n, hn⟩ := ((s.finite_toSet.eventually_all).2 fun z hz => hs z hz r hr).exists
    have h1 : ENNReal.ofReal (s.card * q) ≤ ENNReal.ofReal A := by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ← nsmul_eq_mul,
        ← Finset.sum_const]
      refine ((Finset.sum_le_sum fun z hz => hn z hz).trans ?_).trans (hA (φ n))
      rw [← measure_biUnion_finset hdisj fun z _ => measurableSet_closedBall]
      exact measure_mono (subset_univ _)
    have hpos : 0 < (s.card : ℝ) * q := mul_pos (Nat.cast_pos.2 hne.card_pos) hq
    have h2 : (s.card : ℝ) * q ≤ A := ((ENNReal.ofReal_le_ofReal_iff' ).1 h1).resolve_right
      (not_le.2 hpos)
    exact_mod_cast ((le_div_iff₀ hq).2 h2).trans (Nat.le_ceil _)
  have hm := Nat.findGreatest_spec (P := State) (Nat.zero_le ⌈A / q⌉₊)
    ⟨id, ∅, strictMono_id, rfl, by simp, by simp⟩
  have hmax : ¬ State (Nat.findGreatest State ⌈A / q⌉₊ + 1) := fun hs => by
    have h1 := Nat.le_findGreatest (hbound _ hs) hs
    omega
  obtain ⟨φ, s, hφ, hcard, hsP, hs⟩ := hm
  refine ⟨φ, s, hφ, hsP, hs, fun z hzP hzs => ?_⟩
  by_contra hno
  push Not at hno
  obtain ⟨ψ, hψ, hψ'⟩ := extraction_forall_of_frequently
    fun k : ℕ => hno (1 / ((k : ℝ) + 1)) (by positivity)
  refine hmax ⟨φ ∘ ψ, insert z s, hφ.comp hψ, ?_, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem hzs, hcard]
  · rw [Finset.coe_insert]
    exact insert_subset hzP hsP
  · intro p hp r hr
    rcases Finset.mem_insert.1 hp with rfl | hp
    · filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const hr]
        with k hk
      exact (hψ' k).trans (measure_mono (closedBall_subset_closedBall hk.le))
    · exact hψ.tendsto_atTop.eventually (hs p hp r hr)

omit [MetricSpace X] [BorelSpace X] in
/-- The masses of countably many sets converge along one subsequence. -/
theorem exists_subseq_tendsto_mass (μ : ℕ → Measure X) {ι : Type*} [Countable ι] (s : ι → Set X)
    {A : ℝ} (hA : ∀ n, μ n univ ≤ ENNReal.ofReal A) :
    ∃ (φ : ℕ → ℕ) (l : ι → ℝ), StrictMono φ ∧
      ∀ i, Tendsto (fun n => (μ (φ n)).real (s i)) atTop (𝓝 (l i)) := by
  have hmem : ∀ n, (fun i => (μ n).real (s i)) ∈
      univ.pi fun _ : ι => Icc (0 : ℝ) (ENNReal.ofReal A).toReal := fun n i _ =>
    ⟨measureReal_nonneg, ENNReal.toReal_mono ENNReal.ofReal_ne_top
      ((measure_mono (subset_univ _)).trans (hA n))⟩
  obtain ⟨l, -, φ, hφ, hl⟩ := (isCompact_univ_pi fun _ : ι => isCompact_Icc).tendsto_subseq hmem
  exact ⟨φ, l, hφ, fun i => (tendsto_pi_nhds.1 hl i)⟩

end Symplectic.GromovCompactness
