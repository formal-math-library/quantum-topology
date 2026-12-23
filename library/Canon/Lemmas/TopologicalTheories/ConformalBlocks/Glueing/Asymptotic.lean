/-
The coefficients of a series of real powers which sums to zero.
-/
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Series of powers summing to zero

If a series `∑ a i t ^ e i` with finitely many exponents below each bound sums to zero for all
small `t > 0`, then for each exponent the coefficients with that exponent sum to zero.

## Main results

* `FarTopology.ConformalBlocks.sum_coeff_eq_zero_of_hasSum`.
-/

noncomputable section

open Filter Topology

namespace FarTopology.ConformalBlocks

/-- **Coefficients of a series of powers summing to zero.**  For each exponent the coefficients
with that exponent sum to zero. -/
theorem sum_coeff_eq_zero_of_hasSum {ι : Type*} {e : ι → ℝ} {a : ι → ℂ}
    (hfin : ∀ E, {i | e i < E}.Finite)
    (h : ∀ᶠ t in 𝓝[>] (0 : ℝ), HasSum (fun i => a i * ((t ^ e i : ℝ) : ℂ)) 0) (E : ℝ)
    (s : Finset ι) (hs : ∀ i, i ∈ s ↔ e i = E) : ∑ i ∈ s, a i = 0 := by
  classical
  induction hn : (hfin E).toFinset.card using Nat.strong_induction_on generalizing E s with
  | _ n ih =>
    set L := (hfin E).toFinset with hL
    have hmem : ∀ i, i ∈ L ↔ e i < E := fun i => by simp [hL]
    have hlow : ∀ t : ℝ, ∑ i ∈ L, a i * ((t ^ e i : ℝ) : ℂ) = 0 := fun t => by
      rw [← Finset.sum_fiberwise_of_maps_to (t := L.image e)
        fun i hi => Finset.mem_image_of_mem e hi]
      refine Finset.sum_eq_zero fun r hr => ?_
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hr
      have hjE := (hmem j).1 hj
      have h0 := ih _ ?_ (e j) {i ∈ L | e i = e j}
        (fun i => by simpa [hmem] using fun hij : e i = e j => hij ▸ hjE) rfl
      · rw [Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2],
          ← Finset.sum_mul, h0, zero_mul]
      · rw [← hn]
        refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun i hi => ?_).2
          ⟨j, hj, by simp⟩)
        rw [hmem]
        exact lt_trans (by simpa using hi) hjE
    set f : ℝ → ι → ℂ := fun t i => if e i < E then 0 else a i * ((t ^ (e i - E) : ℝ) : ℂ)
      with hf
    have hzero : ∀ t : ℝ, 0 < t → HasSum (fun i => a i * ((t ^ e i : ℝ) : ℂ)) 0 →
        HasSum (f t) 0 := fun t ht hsum => by
      have h1 : HasSum (fun i => if e i < E then a i * ((t ^ e i : ℝ) : ℂ) else 0) 0 := by
        have h2 : HasSum _ _ := hasSum_sum_of_ne_finset_zero (L := .unconditional ι) (s := L)
          (f := fun i => if e i < E then a i * ((t ^ e i : ℝ) : ℂ) else 0)
          (fun i hi => if_neg fun hlt => hi ((hmem i).2 hlt))
        rwa [Finset.sum_congr rfl fun i hi => if_pos ((hmem i).1 hi), hlow] at h2
      have h3 := ((hsum.sub h1).mul_right ((t ^ (-E) : ℝ) : ℂ))
      rw [sub_zero, zero_mul] at h3
      refine h3.congr_fun fun i => ?_
      simp only [hf]
      split_ifs with hlt
      · rw [sub_self, zero_mul]
      · rw [sub_zero, mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add ht, ← sub_eq_add_neg]
    obtain ⟨t₀, ht₀, hsum₀⟩ :=
      Filter.Eventually.exists ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)).and h)
    have hbound : Summable fun i => ‖f t₀ i‖ :=
      summable_norm_iff.2 (hzero t₀ ht₀ hsum₀).summable
    set l : ι → ℂ := fun i => if e i = E then a i else 0 with hl
    have hlim : ∀ i, Tendsto (f · i) (𝓝[>] (0 : ℝ)) (𝓝 (l i)) := fun i => by
      rcases lt_trichotomy (e i) E with hlt | heq | hgt
      · simp [hf, hl, hlt, hlt.ne]
      · simp [hf, hl, heq]
      · simp only [hf, hl, if_neg hgt.not_gt, if_neg hgt.ne']
        have hc : Tendsto (fun t : ℝ => t ^ (e i - E)) (𝓝[>] 0) (𝓝 0) := by
          simpa [Real.zero_rpow (sub_pos.2 hgt).ne'] using
            ((Real.continuousAt_rpow_const 0 _ (Or.inr (sub_pos.2 hgt).le)).tendsto).mono_left
              nhdsWithin_le_nhds
        simpa using ((Complex.continuous_ofReal.tendsto 0).comp hc).const_mul (a i)
    have hdom : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i, ‖f t i‖ ≤ ‖f t₀ i‖ := by
      filter_upwards [Ioo_mem_nhdsGT ht₀] with t ht i
      simp only [hf]
      split_ifs with hlt
      · rfl
      · rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        rw [Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _),
          Real.norm_of_nonneg (Real.rpow_nonneg ht₀.le _)]
        exact Real.rpow_le_rpow ht.1.le ht.2.le (sub_nonneg.2 (le_of_not_gt hlt))
    have htend := tendsto_tsum_of_dominated_convergence hbound hlim hdom
    have hev : (fun t => ∑' i, f t i) =ᶠ[𝓝[>] (0 : ℝ)] fun _ => 0 := by
      filter_upwards [eventually_mem_nhdsWithin, h] with t ht hsum
      exact (hzero t ht hsum).tsum_eq
    have hres := tendsto_nhds_unique (tendsto_const_nhds.congr' hev.symm) htend
    rw [tsum_eq_sum (s := s) fun i hi => if_neg fun he => hi ((hs i).2 he)] at hres
    exact (Finset.sum_congr rfl fun i hi => (if_pos ((hs i).1 hi)).symm).trans hres.symm

end FarTopology.ConformalBlocks
