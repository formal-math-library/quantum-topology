/-
Sets whose translates cover a space once.
-/
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# Sets whose translates cover a space once

If the translates of finitely many sets under a group cover a space, and the sets together have no
more measure than a fundamental domain, then they cover almost every point once.

## Main results

* `MeasureTheory.IsFundamentalDomain.ae_sum_ncard_eq_one`
-/

open Set MeasureTheory
open scoped ENNReal Pointwise

namespace MeasureTheory.IsFundamentalDomain

variable {G α : Type*} [Group G] [Countable G] [MulAction G α] [MeasurableSpace α] {μ : Measure α}
  [MeasurableConstSMul G α] [SMulInvariantMeasure G α μ] {F : Set α}

/-- **Sets whose translates cover once.** If the translates of finitely many sets cover a space and
the measures of the sets add up to at most the finite measure of a fundamental domain, then almost
every point has exactly one translate in one of the sets. -/
theorem ae_sum_ncard_eq_one (hF : IsFundamentalDomain G F μ) (hfin : μ F ≠ ∞) {ι : Type*}
    [Fintype ι] {T : ι → Set α} (hT : ∀ t, NullMeasurableSet (T t) μ)
    (hcov : ∀ p, ∃ t, ∃ g : G, g • p ∈ T t) (hle : ∑ t, μ (T t) ≤ μ F) :
    ∀ᵐ p ∂μ, ∑ t, {g : G | g • p ∈ T t}.ncard = 1 := by
  let N : α → ℝ≥0∞ := fun p => ∑ t, ∑' g : G, (T t).indicator 1 (g • p)
  have hN (p : α) : N p = ((∑ t, {g : G | g • p ∈ T t}.encard : ℕ∞) : ℝ≥0∞) := by
    have e (t : ι) : ∑' g : G, (T t).indicator (1 : α → ℝ≥0∞) (g • p) =
        {g : G | g • p ∈ T t}.encard := by
      rw [← ENNReal.tsum_set_one, tsum_subtype {g : G | g • p ∈ T t} fun _ => (1 : ℝ≥0∞)]
      rfl
    simp only [N, e]
    exact (map_sum ENat.toENNRealRingHom _ _).symm
  have hm (t : ι) (g : G) : AEMeasurable (fun p => (T t).indicator (1 : α → ℝ≥0∞) (g • p)) μ :=
    (aemeasurable_one.indicator₀ (hT t)).comp_quasiMeasurePreserving
      (measurePreserving_smul g μ).quasiMeasurePreserving
  have hNm : AEMeasurable N (μ.restrict F) :=
    (Finset.aemeasurable_fun_sum _ fun t _ => AEMeasurable.tsum fun g => hm t g).restrict
  have hint : ∫⁻ p in F, N p ∂μ = ∑ t, μ (T t) := by
    rw [lintegral_finsetSum' _ fun t _ => (AEMeasurable.tsum fun g => hm t g).restrict]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [lintegral_tsum fun g => (hm t g).restrict, ← hF.lintegral_eq_tsum'',
      lintegral_indicator_one₀ (hT t)]
  have h1 (p : α) : 1 ≤ N p := by
    obtain ⟨t, g, hg⟩ := hcov p
    rw [hN, ← ENat.toENNReal_one, ENat.toENNReal_le]
    exact (one_le_encard_iff_nonempty.2 ⟨g, hg⟩).trans (Finset.single_le_sum_of_canonicallyOrdered
      (f := fun t => {g : G | g • p ∈ T t}.encard) (Finset.mem_univ t))
  have hF1 : ∀ᵐ p ∂μ.restrict F, 1 = N p :=
    ae_eq_of_ae_le_of_lintegral_le (Filter.Eventually.of_forall h1) (by simpa using hfin) hNm
      (by rw [hint]; simpa using hle)
  have hsmul (g : G) (p : α) : N (g • p) = N p := Finset.sum_congr rfl fun t _ =>
    (tsum_congr fun h => by rw [smul_smul]; rfl).trans
      ((Equiv.mulRight g).tsum_eq fun h => (T t).indicator (1 : α → ℝ≥0∞) (h • p))
  have hnull : μ {p | N p ≠ 1} = 0 := by
    refine hF.measure_zero_of_invariant _ (fun g => ?_) ?_
    · ext p
      rw [mem_smul_set_iff_inv_smul_mem]
      show N (g⁻¹ • p) ≠ 1 ↔ N p ≠ 1
      rw [hsmul]
    · rw [← Measure.restrict_apply₀' hF.nullMeasurableSet]
      exact ae_iff.1 (hF1.mono fun p hp => hp.symm)
  refine (ae_iff.2 hnull).mono fun p hp => ?_
  rw [hN, ← ENat.toENNReal_one, ENat.toENNReal_inj] at hp
  have hf (t : ι) : {g : G | g • p ∈ T t}.Finite := encard_lt_top_iff.1 <|
    ((Finset.single_le_sum_of_canonicallyOrdered (f := fun t => {g : G | g • p ∈ T t}.encard)
      (Finset.mem_univ t)).trans hp.le).trans_lt ENat.one_lt_top
  simp only [← (hf _).cast_ncard_eq] at hp
  exact_mod_cast hp

end MeasureTheory.IsFundamentalDomain
