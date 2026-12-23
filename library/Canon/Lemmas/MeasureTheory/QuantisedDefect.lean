/-
Defect measures whose point masses are integral multiples of a fixed amount.
-/
import Canon.Lemmas.MeasureTheory.DefectMeasure
import Canon.Lemmas.MeasureTheory.PointMultiplicities

/-!
# Quantised defect measures

In the setting of defect measures let every point mass be positive and, as seen by some cutoff at
the point, an integral multiple of a positive amount `C`.  Then the limit against continuous
functions is the limit density plus `C` times the sum over a tuple of points, with repetitions,
whose range is the finite set.  In Uhlenbeck's compactness theorem `C = 8π²`.

## Main results

* `MeasureTheory.FiniteMeasure.exists_tuple_tendsto_integral_mul`: the tuple and the limits.
-/

open Filter Set
open scoped Topology ENNReal

namespace MeasureTheory.FiniteMeasure

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {ν : Measure X} [IsFiniteMeasure ν] {fn : ℕ → X → ℝ} {f : X → ℝ} {S : Finset X}
  {μs : ℕ → FiniteMeasure X} {μ : FiniteMeasure X}

/-- **Quantised defects.**  If the mass at each point of `S` is positive and its cutoffs only see
integral multiples of `C`, the densities tend, against continuous functions, to the limit density
plus `C` at each point of a tuple with range `S`. -/
theorem exists_tuple_tendsto_integral_mul (hfn : ∀ n, Continuous (fn n))
    (hfn₀ : ∀ n x, 0 ≤ fn n x)
    (hμs : ∀ n, (μs n : Measure X) = ν.withDensity fun x => ENNReal.ofReal (fn n x))
    (hμ : Tendsto μs atTop (𝓝 μ)) (hlim : TendstoLocallyUniformlyOn fn f atTop (S : Set X)ᶜ)
    (hS : ∀ s ∈ S, ν {s} = 0) (hpos : ∀ s ∈ S, 0 < (μ : Measure X) {s}) {C : ℝ} (hC : 0 < C)
    (hquant : ∀ s ∈ S, ∃ χ : X → ℝ, Continuous χ ∧ χ s = 1 ∧ (∀ t ∈ S, t ≠ s → χ t = 0) ∧
      ∀ L, Tendsto (fun n => ∫ x, χ x * (fn n x - f x) ∂ν) atTop (𝓝 L) → ∃ m : ℤ, L = C * m) :
    ∃ (l : ℕ) (p : Fin l → X), range p = S ∧
      ∀ g : X → ℝ, Continuous g → Tendsto (fun n => ∫ x, g x * fn n x ∂ν) atTop
        (𝓝 ((∫ x, g x * f x ∂ν) + C * ∑ i, g (p i))) := by
  classical
  have hint : Integrable f ν :=
    integrable_of_tendsto_locallyUniformlyOn hfn hfn₀ hμs hμ hlim hS
  have hnat : ∀ s ∈ S, ∃ m : ℕ, 0 < m ∧ (μ : Measure X).real {s} = C * m := by
    intro s hs
    obtain ⟨χ, hχ, hχs, hχS, hq⟩ := hquant s hs
    have h := tendsto_integral_mul_sub hfn hfn₀ hμs hμ hlim hS hχ hs hχs hχS
    obtain ⟨m, hm⟩ := hq _ (h.congr fun n => by
      obtain ⟨c, hc⟩ := isCompact_univ.exists_bound_of_continuousOn hχ.continuousOn
      have h1 : Integrable (fun x => χ x * fn n x) ν :=
        (hχ.mul (hfn n)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have h2 : Integrable (fun x => χ x * f x) ν :=
        hint.bdd_mul hχ.aestronglyMeasurable (ae_of_all _ fun x => hc x trivial)
      simp only [mul_sub]
      exact (integral_sub h1 h2).symm)
    have hp : (0 : ℝ) < m := by
      have : 0 < (μ : Measure X).real {s} := ENNReal.toReal_pos (hpos s hs).ne' (measure_ne_top _ _)
      nlinarith
    lift m to ℕ using (Int.cast_pos.1 hp).le
    exact ⟨m, by exact_mod_cast hp, by simpa using hm⟩
  choose! m hm0 hm using hnat
  obtain ⟨p, hp, hsum⟩ := S.exists_tuple_of_multiplicity m
  refine ⟨_, p, ?_, fun g hg => ?_⟩
  · refine Subset.antisymm (range_subset_iff.2 fun i => (hp i).1) fun s hs => ?_
    by_contra hne
    have h0 := hsum (N := ℕ) fun x => if x = s then 1 else 0
    rw [Finset.sum_eq_zero fun i _ => if_neg fun h => hne ⟨i, h⟩] at h0
    have h1 := Finset.sum_eq_zero_iff.1 h0.symm s hs
    simp [(hm0 s hs).ne'] at h1
  · refine (tendsto_integral_mul_of_locallyUniformlyOn hfn hfn₀ hμs hμ hlim hS hg).trans_eq ?_
    rw [hsum (N := ℝ) g, Finset.mul_sum]
    refine congrArg 𝓝 (congrArg (_ + ·) (Finset.sum_congr rfl fun s hs => ?_))
    rw [hm s hs, nsmul_eq_mul]
    ring

end MeasureTheory.FiniteMeasure
