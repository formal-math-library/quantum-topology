/-
Asymptotic comparison of power sums at the origin.
-/
import Canon.TopologicalTheories.ConformalBlocks.Sewing
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Power sums at the origin

Sewn sections are sums of real powers of the sewing parameter `t`.  Two such expansions are
compared through their behaviour as `t` tends to zero from the right.

## Main results

* `FarTopology.ConformalBlocks.sum_eq_zero_of_isBigO`: a finite power sum which is `O(t ^ M)` has
  no coefficient at an exponent below `M`.
* `FarTopology.ConformalBlocks.eq_zero_of_hasSum_grouped`: a power sum whose coefficients cancel
  in each exponent is zero.
* `FarTopology.ConformalBlocks.isBigO_sub_sum_doubleSeries`: the truncation of a double series.
* `FarTopology.ConformalBlocks.eq_one_of_flat`: a map which commutes with injective values up to
  flat errors and factors tending to one is the identity.
* `FarTopology.ConformalBlocks.conformalWeight_nonneg`: conformal weights are not negative.
-/

open Filter Set Asymptotics
open scoped Topology

namespace FarTopology.ConformalBlocks

/-- A positive real power tends to zero at the origin, as a complex number. -/
theorem tendsto_ofReal_rpow_nhdsGT_zero {d : ℝ} (hd : 0 < d) :
    Tendsto (fun t : ℝ => ((t ^ d : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun t : ℝ => t ^ d) (𝓝[>] 0) (𝓝 0) := by
    have := (Real.continuous_rpow_const hd.le).tendsto (0 : ℝ)
    rw [Real.zero_rpow hd.ne'] at this
    exact this.mono_left nhdsWithin_le_nhds
  exact (Complex.continuous_ofReal.tendsto 0).comp h

/-- A finite power sum which is `O(t ^ M)` at the origin has no coefficient at an exponent below
`M`. -/
theorem sum_eq_zero_of_isBigO {ι : Type*} (s : Finset ι) (e : ι → ℝ) (a : ι → ℂ) {M E : ℝ}
    (hE : E < M) (h : (fun t : ℝ => ∑ i ∈ s, a i * ((t ^ e i : ℝ) : ℂ)) =O[𝓝[>] 0]
      fun t : ℝ => t ^ M) :
    ∑ i ∈ s with e i = E, a i = 0 := by
  classical
  set S : ℝ → ℂ := fun E => ∑ i ∈ s with e i = E, a i with hS
  by_contra hne
  have hmem : ∀ F, S F ≠ 0 → F ∈ s.image e := fun F hF => by
    obtain ⟨i, hi, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hF
    obtain ⟨his, rfl⟩ := Finset.mem_filter.1 hi
    exact Finset.mem_image_of_mem e his
  obtain ⟨E₀, hE₀, hmin⟩ := Finset.exists_min_image ((s.image e).filter fun F => S F ≠ 0) id
    ⟨E, Finset.mem_filter.2 ⟨hmem E hne, hne⟩⟩
  have hE₀M : E₀ < M := lt_of_le_of_lt (hmin E (Finset.mem_filter.2 ⟨hmem E hne, hne⟩)) hE
  have hsum (t : ℝ) : ∑ i ∈ s, a i * ((t ^ e i : ℝ) : ℂ) =
      ∑ F ∈ s.image e, S F * ((t ^ F : ℝ) : ℂ) := by
    rw [← Finset.sum_fiberwise_of_maps_to fun i hi => Finset.mem_image_of_mem e hi]
    refine Finset.sum_congr rfl fun F _ => ?_
    rw [hS, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2]
  have hlim : Tendsto (fun t : ℝ => ∑ F ∈ s.image e, S F * ((t ^ (F - E₀) : ℝ) : ℂ)) (𝓝[>] 0)
      (𝓝 (∑ F ∈ s.image e, if F = E₀ then S F else 0)) := by
    refine tendsto_finsetSum _ fun F hF => ?_
    rcases lt_trichotomy F E₀ with hlt | rfl | hgt
    · have h0 : S F = 0 := by
        by_contra hF0
        exact hlt.not_ge (hmin F (Finset.mem_filter.2 ⟨hF, hF0⟩))
      simp [h0]
    · simp
    · simpa [hgt.ne'] using (tendsto_ofReal_rpow_nhdsGT_zero (sub_pos.2 hgt)).const_mul (S F)
  rw [Finset.sum_ite_eq', if_pos (Finset.mem_filter.1 hE₀).1] at hlim
  have hpow : Tendsto (fun t : ℝ => t ^ (M - E₀)) (𝓝[>] 0) (𝓝 0) := by
    have := (Real.continuous_rpow_const (sub_pos.2 hE₀M).le).tendsto (0 : ℝ)
    rw [Real.zero_rpow (sub_pos.2 hE₀M).ne'] at this
    exact this.mono_left nhdsWithin_le_nhds
  obtain ⟨C, hC⟩ := h.bound
  have hzero : Tendsto (fun t : ℝ => ∑ F ∈ s.image e, S F * ((t ^ (F - E₀) : ℝ) : ℂ)) (𝓝[>] 0)
      (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using hpow.const_mul C)
    filter_upwards [hC, self_mem_nhdsWithin] with t ht (htpos : 0 < t)
    have heq : ∑ F ∈ s.image e, S F * ((t ^ (F - E₀) : ℝ) : ℂ) =
        (∑ i ∈ s, a i * ((t ^ e i : ℝ) : ℂ)) * ((t ^ (-E₀) : ℝ) : ℂ) := by
      rw [hsum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun F _ => ?_
      rw [mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add htpos, ← sub_eq_add_neg]
    rw [heq, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg htpos.le _), sub_eq_add_neg, Real.rpow_add htpos,
      ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg htpos.le _)
    rwa [Real.norm_of_nonneg (Real.rpow_nonneg htpos.le _)] at ht
  exact (Finset.mem_filter.1 hE₀).2 (tendsto_nhds_unique hlim hzero)

/-- A sum of powers whose coefficients cancel in each exponent is zero. -/
theorem eq_zero_of_hasSum_grouped {ι : Type*} {e : ι → ℝ} {a : ι → ℂ}
    (hfin : ∀ E, {i | e i < E}.Finite)
    (h0 : ∀ E (s : Finset ι), (∀ i, i ∈ s ↔ e i = E) → ∑ i ∈ s, a i = 0) {t : ℝ} {F : ℂ}
    (h : HasSum (fun i => a i * ((t ^ e i : ℝ) : ℂ)) F) : F = 0 := by
  classical
  have hfib (E : ℝ) : {i | e i = E}.Finite :=
    (hfin (E + 1)).subset fun i (hi : e i = E) => by simp [hi]
  refine (((Equiv.sigmaFiberEquiv e).hasSum_iff.2 h).sigma (g := fun _ => (0 : ℂ))
    fun E => ?_).unique hasSum_zero
  let _ : Fintype {i // e i = E} := (hfib E).fintype
  have hzero := h0 E (hfib E).toFinset fun i => (hfib E).mem_toFinset
  have key : (∑ i : {i // e i = E}, a i * ((t ^ e i.1 : ℝ) : ℂ)) = 0 := by
    rw [Finset.sum_congr rfl fun i _ => by rw [i.2], ← Finset.sum_mul]
    rw [Finset.sum_subtype (hfib E).toFinset (fun i => (hfib E).mem_toFinset) a] at hzero
    exact mul_eq_zero_of_left hzero _
  exact key ▸ hasSum_fintype _

/-- Truncation of a power series: its sum less the terms of exponent below `T` is `O(t ^ T)`. -/
theorem isBigO_sub_sum_series {J : Type*} {β : J → ℝ} {c : J → ℂ} {f : ℝ → ℂ} {R : ℝ}
    (hR : 0 < R) (hc : Summable fun j => ‖c j‖ * R ^ β j)
    (hf : ∀ᶠ t in 𝓝[>] (0 : ℝ), HasSum (fun j => c j * ((t ^ β j : ℝ) : ℂ)) (f t))
    (T : ℝ) (u : Finset J) (hu : ∀ j, j ∈ u ↔ β j < T) :
    (fun t => f t - ∑ j ∈ u, c j * ((t ^ β j : ℝ) : ℂ)) =O[𝓝[>] 0] fun t : ℝ => t ^ T := by
  classical
  refine IsBigO.of_bound ((∑' j, ‖c j‖ * R ^ β j) / R ^ T) ?_
  filter_upwards [hf, self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hR)]
    with t ht (htpos : 0 < t) (htR : t < R)
  have hsub : HasSum (fun j => if j ∈ u then 0 else c j * ((t ^ β j : ℝ) : ℂ))
      (f t - ∑ j ∈ u, c j * ((t ^ β j : ℝ) : ℂ)) := by
    have hu' : HasSum (fun j => if j ∈ u then c j * ((t ^ β j : ℝ) : ℂ) else 0)
        (∑ j ∈ u, c j * ((t ^ β j : ℝ) : ℂ)) := by
      rw [← Finset.sum_congr rfl fun j hj => if_pos hj]
      exact hasSum_sum_of_ne_finset_zero fun j hj => if_neg hj
    refine (ht.sub hu').congr_fun fun j => ?_
    by_cases hj : j ∈ u <;> simp [hj]
  rw [← hsub.tsum_eq, Real.norm_of_nonneg (Real.rpow_nonneg htpos.le _)]
  refine (tsum_of_norm_bounded (hc.hasSum.mul_left (t ^ T / R ^ T)) fun j => ?_).trans_eq (by ring)
  have hTR : 0 ≤ t ^ T / R ^ T := (div_pos (Real.rpow_pos_of_pos htpos _)
    (Real.rpow_pos_of_pos hR _)).le
  by_cases hj : j ∈ u
  · simpa [hj] using mul_nonneg hTR (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hR.le _))
  · have hle : T ≤ β j := not_lt.1 fun hlt => hj ((hu j).2 hlt)
    have hpow : t ^ β j ≤ t ^ T / R ^ T * R ^ β j := by
      have h := Real.rpow_le_rpow_of_exponent_ge (div_pos htpos hR)
        ((div_le_one hR).2 htR.le) hle
      rw [Real.div_rpow htpos.le hR.le, Real.div_rpow htpos.le hR.le,
        div_le_iff₀ (Real.rpow_pos_of_pos hR _)] at h
      exact h
    rw [if_neg hj, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg htpos.le _)]
    calc ‖c j‖ * t ^ β j ≤ ‖c j‖ * (t ^ T / R ^ T * R ^ β j) :=
          mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
      _ = t ^ T / R ^ T * (‖c j‖ * R ^ β j) := by ring

/-- A power series which is bounded near the origin has, in each exponent below a `T ≤ 0`,
cancelling coefficients: its terms of exponent below `T` sum to zero at every point. -/
theorem sum_eq_zero_of_bounded_series {J : Type*} {β : J → ℝ} {c : J → ℂ} {f : ℝ → ℂ} {R : ℝ}
    (hR : 0 < R) (hc : Summable fun j => ‖c j‖ * R ^ β j)
    (hf : ∀ᶠ t in 𝓝[>] (0 : ℝ), HasSum (fun j => c j * ((t ^ β j : ℝ) : ℂ)) (f t))
    (hbdd : f =O[𝓝[>] 0] fun _ => (1 : ℝ)) {T : ℝ} (hT : T ≤ 0) (u : Finset J)
    (hu : ∀ j, j ∈ u ↔ β j < T) (t : ℝ) : ∑ j ∈ u, c j * ((t ^ β j : ℝ) : ℂ) = 0 := by
  classical
  have hone : (fun _ => (1 : ℝ)) =O[𝓝[>] (0 : ℝ)] fun t : ℝ => t ^ T := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds one_pos)]
      with x (hx : 0 < x) (hx1 : x < 1)
    rw [norm_one, one_mul, Real.norm_of_nonneg (Real.rpow_nonneg hx.le _)]
    simpa using Real.rpow_le_rpow_of_exponent_ge hx hx1.le hT
  have h := ((hbdd.trans hone).sub (isBigO_sub_sum_series hR hc hf T u hu)).congr_left
    fun x => sub_sub_cancel _ _
  rw [← Finset.sum_fiberwise_of_maps_to fun j hj => Finset.mem_image_of_mem β hj]
  refine Finset.sum_eq_zero fun E hE => ?_
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hE
  rw [Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2], ← Finset.sum_mul,
    sum_eq_zero_of_isBigO u β c ((hu j).1 hj) h, zero_mul]

/-- Truncation of a double series summed in one order. -/
theorem isBigO_sub_sum_doubleSeries {I J : Type*} {α : I → ℝ} {β : J → ℝ}
    (hα : ∀ E, {i | α i < E}.Finite) (hβ : ∀ E, {j | β j < E}.Finite) {c : I → J → ℂ}
    {f : I → ℝ → ℂ} {F : ℝ → ℂ} {R : ℝ} (hR : 0 < R) {g : I → ℝ} (hg : Summable g)
    (hc : ∀ i, Summable fun j => ‖c i j‖ * R ^ β j)
    (hf : ∀ i, ∀ᶠ t in 𝓝[>] (0 : ℝ), HasSum (fun j => c i j * ((t ^ β j : ℝ) : ℂ)) (f i t))
    (hb : ∀ i, ∀ t ∈ Ioo 0 R, ‖f i t‖ * R ^ α i ≤ g i)
    (hF : ∀ᶠ t in 𝓝[>] (0 : ℝ), HasSum (fun i => f i t * ((t ^ α i : ℝ) : ℂ)) (F t))
    (M : ℝ) (s : Finset (I × J)) (hs : ∀ x, x ∈ s ↔ α x.1 + β x.2 < M) :
    (fun t => F t - ∑ x ∈ s, c x.1 x.2 * ((t ^ (α x.1 + β x.2) : ℝ) : ℂ)) =O[𝓝[>] 0]
      fun t : ℝ => t ^ M := by
  classical
  set A := (hα M).toFinset with hA
  set u : I → Finset J := fun i => (hβ (M - α i)).toFinset with hu
  have hmem (i : I) (j : J) : j ∈ u i ↔ β j < M - α i := (hβ (M - α i)).mem_toFinset
  have hvanish : ∀ i ∉ A, ∀ t : ℝ, ∑ j ∈ u i, c i j * ((t ^ β j : ℝ) : ℂ) = 0 := fun i hi t => by
    refine sum_eq_zero_of_bounded_series hR (hc i) (hf i) ?_ ?_ (u i) (hmem i) t
    · refine IsBigO.of_bound (g i / R ^ α i) ?_
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hR)]
        with x (hx : 0 < x) (hxR : x < R)
      rw [norm_one, mul_one, le_div_iff₀ (Real.rpow_pos_of_pos hR _)]
      exact hb i x ⟨hx, hxR⟩
    · simpa [hA] using hi
  have hsplit : ∀ t : ℝ, 0 < t → ∑ x ∈ s, c x.1 x.2 * ((t ^ (α x.1 + β x.2) : ℝ) : ℂ) =
      ∑ i ∈ A, ((t ^ α i : ℝ) : ℂ) * ∑ j ∈ u i, c i j * ((t ^ β j : ℝ) : ℂ) := fun t ht => by
    rw [Finset.sum_finset_product s (A ∪ s.image Prod.fst) u fun x => by
      rw [hs, hmem, lt_sub_iff_add_lt', Finset.mem_union]
      exact ⟨fun hx => ⟨Or.inr (Finset.mem_image_of_mem _ ((hs x).2 hx)), hx⟩, fun hx => hx.2⟩]
    refine ((Finset.sum_subset Finset.subset_union_left fun i _ hi => ?_).trans
      (Finset.sum_congr rfl fun i _ => ?_)).symm
    · rw [hvanish i hi t, mul_zero]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Real.rpow_add ht, Complex.ofReal_mul]
      ring
  have hmain : (fun t => ∑ i ∈ A, ((t ^ α i : ℝ) : ℂ) *
      (f i t - ∑ j ∈ u i, c i j * ((t ^ β j : ℝ) : ℂ))) =O[𝓝[>] 0] fun t : ℝ => t ^ M := by
    refine IsBigO.fun_sum fun i _ => ?_
    have hp : (fun t : ℝ => ((t ^ α i : ℝ) : ℂ)) =O[𝓝[>] 0] fun t : ℝ => t ^ α i :=
      IsBigO.of_bound 1 (Eventually.of_forall fun t => by simp)
    refine (hp.mul
      (isBigO_sub_sum_series hR (hc i) (hf i) _ _ (hmem i))).congr' EventuallyEq.rfl ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [← Real.rpow_add ht, add_sub_cancel]
  have htail : (fun t => F t - ∑ i ∈ A, f i t * ((t ^ α i : ℝ) : ℂ)) =O[𝓝[>] 0]
      fun t : ℝ => t ^ M := by
    have hg0 : ∀ i, 0 ≤ g i := fun i =>
      le_trans (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hR.le _))
        (hb i (R / 2) ⟨half_pos hR, half_lt_self hR⟩)
    refine IsBigO.of_bound ((∑' i, g i) / R ^ M) ?_
    filter_upwards [hF, self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hR)]
      with t ht (htpos : 0 < t) (htR : t < R)
    have hsub : HasSum (fun i => if i ∈ A then 0 else f i t * ((t ^ α i : ℝ) : ℂ))
        (F t - ∑ i ∈ A, f i t * ((t ^ α i : ℝ) : ℂ)) := by
      have hA' : HasSum (fun i => if i ∈ A then f i t * ((t ^ α i : ℝ) : ℂ) else 0)
          (∑ i ∈ A, f i t * ((t ^ α i : ℝ) : ℂ)) := by
        rw [← Finset.sum_congr rfl fun i hi => if_pos hi]
        exact hasSum_sum_of_ne_finset_zero fun i hi => if_neg hi
      refine (ht.sub hA').congr_fun fun i => ?_
      by_cases hi : i ∈ A <;> simp [hi]
    rw [← hsub.tsum_eq, Real.norm_of_nonneg (Real.rpow_nonneg htpos.le _)]
    refine (tsum_of_norm_bounded (hg.hasSum.mul_left (t ^ M / R ^ M))
      fun i => ?_).trans_eq (by ring)
    have hMR : 0 ≤ t ^ M / R ^ M := (div_pos (Real.rpow_pos_of_pos htpos _)
      (Real.rpow_pos_of_pos hR _)).le
    by_cases hi : i ∈ A
    · simpa [hi] using mul_nonneg hMR (hg0 i)
    · have hle : M ≤ α i := by simpa [hA] using hi
      have hpow : t ^ α i ≤ t ^ M / R ^ M * R ^ α i := by
        have h := Real.rpow_le_rpow_of_exponent_ge (div_pos htpos hR)
          ((div_le_one hR).2 htR.le) hle
        rw [Real.div_rpow htpos.le hR.le, Real.div_rpow htpos.le hR.le,
          div_le_iff₀ (Real.rpow_pos_of_pos hR _)] at h
        exact h
      rw [if_neg hi, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg htpos.le _)]
      calc ‖f i t‖ * t ^ α i ≤ ‖f i t‖ * (t ^ M / R ^ M * R ^ α i) :=
            mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
        _ = t ^ M / R ^ M * (‖f i t‖ * R ^ α i) := by ring
        _ ≤ t ^ M / R ^ M * g i :=
            mul_le_mul_of_nonneg_left (hb i t ⟨htpos, htR⟩) hMR
  refine (htail.add hmain).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [hsplit t ht]
  simp only [mul_sub, Finset.sum_sub_distrib, mul_comm (f _ t)]
  ring

/-- A map which commutes with injective values up to flat errors and factors tending to one is
the identity.  An eigenvector in the range of `A - 1` has eigenvalue one, hence the square of
its values is flat. -/
theorem eq_one_of_flat {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    {U : Type*} (A : Module.End ℂ W) (V : U → ℝ → W →ₗ[ℂ] ℂ) (x y : ℝ → ℂ)
    (hx : Tendsto x (𝓝[>] 0) (𝓝 1)) (hy : Tendsto y (𝓝[>] 0) (𝓝 1))
    (hbdd : ∀ u w, (fun t => V u t w) =O[𝓝[>] 0] fun _ => (1 : ℝ))
    (hflat : ∀ u w (n : ℕ),
      (fun t => x t * V u t w - y t * V u t (A w)) =O[𝓝[>] 0] fun t : ℝ => t ^ n)
    (hinj : ∀ w, (∀ u (n : ℕ), (fun t => V u t w) =O[𝓝[>] 0] fun t : ℝ => t ^ n) → w = 0) :
    A = 1 := by
  have heigen : ∀ (w : W) (lam : ℂ), A w = lam • w → lam ≠ 1 → w = 0 := by
    refine fun w lam hw hlam => hinj w fun u n => ?_
    have hd : Tendsto (fun t => x t - y t * lam) (𝓝[>] 0) (𝓝 (1 - lam)) := by
      simpa using hx.sub (hy.mul_const lam)
    have hne : (1 - lam) ≠ 0 := sub_ne_zero.2 (Ne.symm hlam)
    have h := ((hd.inv₀ hne).isBigO_one ℝ).mul (hflat u w n)
    refine h.congr' ?_ (Eventually.of_forall fun t => one_mul _)
    filter_upwards [hd.eventually_ne hne] with t ht
    rw [hw, map_smul, smul_eq_mul, ← mul_assoc, ← sub_mul, inv_mul_cancel_left₀ ht]
  have hfixed : ∀ w w₀ : W, A w₀ = w₀ + w → A w = w → w = 0 := by
    refine fun w w₀ h₀ hw => hinj w fun u n => IsBigO.of_pow two_ne_zero ?_
    have h₁ := (hflat u w₀ (2 * n)).mul (hbdd u w)
    have h₂ := (hflat u w (2 * n)).mul (hbdd u w₀)
    have h := ((hy.inv₀ one_ne_zero).isBigO_one ℝ).mul (h₂.sub h₁)
    refine (h.congr' ?_ (Eventually.of_forall fun t => ?_))
    · filter_upwards [hy.eventually_ne one_ne_zero] with t ht
      rw [h₀, hw, map_add, Pi.pow_apply]
      field_simp
      ring
    · simp only [Pi.pow_apply, ← pow_mul]
      ring
  by_contra hA
  have : Nontrivial (LinearMap.range (A - 1)) := Submodule.nontrivial_iff_ne_bot.2 fun h =>
    hA (sub_eq_zero.1 (LinearMap.range_eq_bot.1 h))
  have hmaps : ∀ v ∈ LinearMap.range (A - 1), A v ∈ LinearMap.range (A - 1) := by
    rintro v ⟨v₀, rfl⟩
    exact ⟨A v₀, by simp [map_sub]⟩
  obtain ⟨lam, hlam⟩ := Module.End.exists_eigenvalue (A.restrict hmaps)
  obtain ⟨⟨w, w₀, rfl⟩, hw⟩ := hlam.exists_hasEigenvector
  have hAw : A ((A - 1) w₀) = lam • (A - 1) w₀ := congrArg Subtype.val hw.apply_eq_smul
  refine hw.2 (Subtype.ext ?_)
  rcases eq_or_ne lam 1 with rfl | hne
  · exact hfixed _ w₀ (by simp) (by rwa [one_smul] at hAw)
  · exact heigen _ lam hAw hne

/-- The conformal weights are not negative. -/
theorem conformalWeight_nonneg {N K : ℕ} (_hN : 2 ≤ N) (w : Weight N K) :
    0 ≤ conformalWeight w := by
  refine div_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_) (by positivity)
  have hN : (0 : ℝ) < N := by exact_mod_cast i.pos.trans_le (Nat.sub_le N 1)
  have hij : (i.val + 1) * (j.val + 1) ≤ (min i.val j.val + 1) * N := by
    rcases le_total i.val j.val with h | h
    · rw [min_eq_left h]
      exact Nat.mul_le_mul_left _ (by omega)
    · rw [min_eq_right h, mul_comm (i.val + 1)]
      exact Nat.mul_le_mul_left _ (by omega)
  have hw := ((QuantumGroup.CartanDatum.mem_levelWeights_typeA_iff
    (by have := i.isLt; omega)).1 w.2).1
  have hi := hw i
  have hj := hw j
  refine mul_nonneg (mul_nonneg ?_ (by exact_mod_cast hi)) ?_
  · rw [sub_nonneg, div_le_iff₀ hN]
    exact_mod_cast hij
  · exact add_nonneg (by exact_mod_cast hj) zero_le_two

end FarTopology.ConformalBlocks
