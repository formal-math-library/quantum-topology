import Canon.Other.Proofs.Lemmas.FiniteType.KZ.NilpotentODE
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The finite Picard sum

For coefficients valued in a submodule with vanishing `n`-th power the first `n` terms of the Picard
series are all of it. The sum is carried over an interval on which the coefficients agree with
continuous ones by the transport of these, and it lies in every subalgebra that contains the
coefficients.

## Main results

* `Canon.NilpotentODE.picardSum_eq_transport_mul`: transport over an interval.
* `Canon.NilpotentODE.picardSum_mul`: the sum over a union of two intervals.
* `Canon.NilpotentODE.picardSum_mem`: the sum stays in a subalgebra.
-/

noncomputable section

open Set Filter MeasureTheory Topology

namespace Canon.NilpotentODE

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸]
  {ω : ℝ → 𝔸} {a p q c d : ℝ} {n : ℕ}

/-- The sum of the first `n` terms of the Picard series from `a` to `t`. -/
def picardSum (n : ℕ) (ω : ℝ → 𝔸) (a t : ℝ) : 𝔸 :=
  ∑ k ∈ Finset.range n, picard ω a k t

omit [CompleteSpace 𝔸] in
/-- The sum over a point is one. -/
theorem picardSum_self (n : ℕ) (ω : ℝ → 𝔸) (a : ℝ) : picardSum (n + 1) ω a a = 1 := by
  simp [picardSum, Finset.sum_range_succ', picard]

omit [CompleteSpace 𝔸] in
/-- The sum is continuous in the upper end. -/
theorem continuousOn_picardSum (hω : IntervalIntegrable ω volume a q) :
    ContinuousOn (picardSum n ω a) (uIcc a q) :=
  continuousOn_finsetSum _ fun k _ => continuousOn_picard hω k

omit [CompleteSpace 𝔸] in
/-- The norm of the sum is bounded by the sum of the powers of the integral of the norms. -/
theorem norm_picardSum_le (haq : a ≤ q) (hω : IntervalIntegrable ω volume a q) :
    ‖picardSum n ω a q‖ ≤ (∑ k ∈ Finset.range n, (∫ v in a..q, ‖ω v‖) ^ k) * ‖(1 : 𝔸)‖ := by
  rw [Finset.sum_mul]
  exact (norm_sum_le _ _).trans
    (Finset.sum_le_sum fun k _ => norm_picard_le haq hω k q ⟨haq, le_rfl⟩)

omit [CompleteSpace 𝔸] in
/-- Where the coefficients vanish the sum is constant. -/
theorem picardSum_eq_of_eqOn_zero (hap : a ≤ p) (hpq : p ≤ q)
    (hω : IntervalIntegrable ω volume a q) (h0 : ∀ t ∈ Ioo p q, ω t = 0) :
    picardSum n ω a q = picardSum n ω a p := by
  refine Finset.sum_congr rfl fun k _ => ?_
  cases k with
  | zero => rfl
  | succ k =>
    have hint := hω.mul_continuousOn (continuousOn_picard hω k)
    show (∫ u in a..q, ω u * picard ω a k u) = ∫ u in a..p, ω u * picard ω a k u
    rw [← sub_eq_zero, intervalIntegral.integral_interval_sub_left hint
      (hint.mono_set (uIcc_subset_uIcc_left (Icc_subset_uIcc ⟨hap, hpq⟩)))]
    refine intervalIntegral.integral_zero_ae ?_
    filter_upwards [Measure.ae_ne volume q] with u hu hu'
    rw [uIoc_of_le hpq] at hu'
    rw [h0 u ⟨hu'.1, lt_of_le_of_ne hu'.2 hu⟩, zero_mul]

variable {I : Submodule ℂ 𝔸}

/-- The sum solves the equation in integral form. -/
theorem picardSum_eq_add_integral (hI : I ^ n = ⊥) (hω : IntervalIntegrable ω volume a q)
    (hmem : ∀ t, ω t ∈ I) :
    picardSum n ω a q = 1 + ∫ u in a..q, ω u * picardSum n ω a u := by
  have hlast : picard ω a n q = 0 := by
    simpa using mul_picard_eq_zero hI hω (fun u _ => hmem u) n 0 (by omega) 1
      (by rw [Submodule.pow_zero]; exact Submodule.one_le.1 le_rfl)
  calc picardSum n ω a q = ∑ k ∈ Finset.range (n + 1), picard ω a k q := by
        rw [Finset.sum_range_succ, hlast, add_zero]; rfl
    _ = 1 + ∑ k ∈ Finset.range n, ∫ u in a..q, ω u * picard ω a k u := by
        rw [Finset.sum_range_succ', add_comm]; rfl
    _ = _ := by
        rw [← intervalIntegral.integral_finsetSum fun k _ =>
          hω.mul_continuousOn (continuousOn_picard hω k)]
        simp only [picardSum, Finset.mul_sum]

/-- Where the coefficients agree with continuous ones, the transport of these carries the sum. -/
theorem picardSum_eq_transport_mul (hI : I ^ n = ⊥) (hω : IntervalIntegrable ω volume a q)
    (hmem : ∀ t, ω t ∈ I) (hap : a ≤ p) (hpq : p ≤ q) {Ω : ℝ → 𝔸}
    (hp : p ∈ Ioo c d) (hq : q ∈ Ioo c d) (hΩ : ContinuousOn Ω (Ioo c d))
    (hΩI : ∀ t ∈ Ioo c d, Ω t ∈ I) (heq : ∀ t ∈ Ioo p q, ω t = Ω t) {W : 𝔸}
    (hW : ∀ Y, IsSolutionOn Ω Y (Ioo c d) → Y q = W * Y p) :
    picardSum n ω a q = W * picardSum n ω a p := by
  obtain ⟨Y, hY, hYp⟩ := exists_solution_eq_one hI hΩ hΩI hp
  have hYq : Y q = W := by rw [hW Y hY, hYp, mul_one]
  rcases hpq.eq_or_lt with rfl | hlt
  · rw [← hYq, hYp, one_mul]
  set P := picardSum n ω a
  have hPc : ContinuousOn P (Icc a q) := uIcc_of_le (hap.trans hpq) ▸ continuousOn_picardSum hω
  have hsub : ∀ {t}, t ∈ Icc p q → t ∈ Icc a q ∧ t ∈ Ioo c d := fun ht =>
    ⟨⟨hap.trans ht.1, ht.2⟩, ⟨hp.1.trans_le ht.1, ht.2.trans_lt hq.2⟩⟩
  have hP : IsSolutionOn Ω P (Ioo p q) := fun t ht => by
    have hnear : ∀ᶠ u in 𝓝 t, u ∈ Ioo p q := Ioo_mem_nhds ht.1 ht.2
    have hc : ContinuousOn (fun u => ω u * P u) (Ioo p q) :=
      ((hΩ.mono fun u hu => (hsub (Ioo_subset_Icc_self hu)).2).mul
        (hPc.mono fun u hu => (hsub (Ioo_subset_Icc_self hu)).1)).congr fun u hu => by
          simp [heq u hu]
    have hint := (hω.mono_set (uIcc_subset_uIcc_left
      (Icc_subset_uIcc (hsub (Ioo_subset_Icc_self ht)).1))).mul_continuousOn
      (continuousOn_picardSum (n := n) (hω.mono_set (uIcc_subset_uIcc_left
        (Icc_subset_uIcc (hsub (Ioo_subset_Icc_self ht)).1))))
    have hd := intervalIntegral.integral_hasDerivAt_right hint
      (hc.stronglyMeasurableAtFilter isOpen_Ioo t ht) (hc.continuousAt (Ioo_mem_nhds ht.1 ht.2))
    rw [heq t ht] at hd
    refine (hd.const_add 1).congr_of_eventuallyEq ?_
    filter_upwards [hnear] with u hu
    exact picardSum_eq_add_integral hI (hω.mono_set (uIcc_subset_uIcc_left
      (Icc_subset_uIcc (hsub (Ioo_subset_Icc_self hu)).1))) hmem
  have hZ : IsSolutionOn Ω (fun t => Y t * P p) (Ioo p q) := fun t ht =>
    (hY.mul_const (P p)) t (hsub (Ioo_subset_Icc_self ht)).2
  have hD : ContinuousOn (fun t => P t - Y t * P p) (Icc p q) :=
    (hPc.mono fun t ht => (hsub ht).1).sub
      ((hY.continuousOn.mono fun t ht => (hsub ht).2).mul continuousOn_const)
  have h0 : Tendsto (fun t => P t - Y t * P p) (𝓝[Ioo p q] p) (𝓝 0) := by
    have := (hD p (left_mem_Icc.2 hpq)).mono_left (nhdsWithin_mono p Ioo_subset_Icc_self)
    simpa [hYp] using this
  have : (𝓝[Ioo p q] p).NeBot := left_nhdsWithin_Ioo_neBot hlt
  have hz := (hP.sub hZ).eq_zero hI (fun t ht => hΩI t (hsub (Ioo_subset_Icc_self ht)).2)
    isOpen_Ioo isPreconnected_Ioo self_mem_nhdsWithin h0
  have : (𝓝[Ioo p q] q).NeBot := right_nhdsWithin_Ioo_neBot hlt
  have hend := tendsto_nhds_unique ((hD q (right_mem_Icc.2 hpq)).mono_left
    (nhdsWithin_mono q Ioo_subset_Icc_self))
    (tendsto_const_nhds.congr' (eventually_of_mem self_mem_nhdsWithin fun t ht => (hz t ht).symm))
  simpa [hYq, sub_eq_zero] using hend

/-- The sum lies in every subalgebra that contains the coefficients inside the interval. -/
theorem picardSum_mem [FiniteDimensional ℂ 𝔸] (B : Subalgebra ℂ 𝔸) (haq : a ≤ q)
    (hω : IntervalIntegrable ω volume a q) (hB : ∀ t ∈ Ioo a q, ω t ∈ B) :
    picardSum n ω a q ∈ B := by
  have key : ∀ k, ∀ t ∈ Icc a q, picard ω a k t ∈ B := fun k => by
    induction k with
    | zero => exact fun t _ => B.one_mem
    | succ k ih =>
      intro t ht
      by_contra hnot
      obtain ⟨f, hf, hfB⟩ := Submodule.exists_dual_map_eq_bot_of_notMem
        (p := Subalgebra.toSubmodule B) (x := picard ω a (k + 1) t) hnot inferInstance
      have hωt := hω.mono_set (uIcc_subset_uIcc_left (Icc_subset_uIcc ht))
      refine hf ?_
      have := (LinearMap.toContinuousLinearMap f).intervalIntegral_comp_comm
        (hωt.mul_continuousOn (continuousOn_picard hωt k))
      refine this.symm.trans (intervalIntegral.integral_zero_ae ?_)
      filter_upwards [Measure.ae_ne volume t] with u hu hu'
      rw [uIoc_of_le ht.1] at hu'
      have hm : ω u * picard ω a k u ∈ Subalgebra.toSubmodule B :=
        B.mul_mem (hB u ⟨hu'.1, (lt_of_le_of_ne hu'.2 hu).trans_le ht.2⟩)
          (ih u ⟨hu'.1.le, hu'.2.trans ht.2⟩)
      simpa [hfB] using Submodule.mem_map_of_mem (f := f) hm
  exact B.sum_mem fun k _ => key k q ⟨haq, le_rfl⟩

/-- The sum over two intervals in a row is the product of the sums, the later one on the left. -/
theorem picardSum_mul {b : ℝ} (hI : I ^ n = ⊥) (hω : IntervalIntegrable ω volume a c)
    (hmem : ∀ t, ω t ∈ I) (hab : a ≤ b) (hbc : b ≤ c) :
    picardSum n ω a c = picardSum n ω b c * picardSum n ω a b := by
  set P := picardSum n ω a
  set D := fun t => P t - picardSum n ω b t * P b
  have hsub : ∀ t ∈ Icc b c, IntervalIntegrable ω volume b t ∧ IntervalIntegrable ω volume a t :=
    fun t ht => ⟨hω.mono_set (by
      rw [uIcc_of_le ht.1, uIcc_of_le (hab.trans hbc)]; exact Icc_subset_Icc hab ht.2),
      hω.mono_set (uIcc_subset_uIcc_left (Icc_subset_uIcc ⟨hab.trans ht.1, ht.2⟩))⟩
  have hbc' : IntervalIntegrable ω volume b c := (hsub c ⟨hbc, le_rfl⟩).1
  have hDc : ContinuousOn D (Icc b c) :=
    ((continuousOn_picardSum hω).mono fun t ht => Icc_subset_uIcc ⟨hab.trans ht.1, ht.2⟩).sub
      (((continuousOn_picardSum hbc').mono (by rw [uIcc_of_le hbc])).mul continuousOn_const)
  have heq : ∀ t ∈ Icc b c, D t = ∫ u in b..t, ω u * D u := by
    intro t ht
    obtain ⟨hbt, hat⟩ := hsub t ht
    have i₁ := hat.mul_continuousOn (continuousOn_picardSum (n := n) hat)
    have i₂ := hbt.mul_continuousOn (continuousOn_picardSum (n := n) hbt)
    have i₃ : IntervalIntegrable (fun u => ω u * P u) volume a b :=
      i₁.mono_set (uIcc_subset_uIcc_left (Icc_subset_uIcc ⟨hab, ht.1⟩))
    have i₄ : IntervalIntegrable (fun u => ω u * P u) volume b t := i₁.mono_set (by
      rw [uIcc_of_le ht.1, uIcc_of_le (hab.trans ht.1)]; exact Icc_subset_Icc_left hab)
    have i₅ : IntervalIntegrable (fun u => ω u * (picardSum n ω b u * P b)) volume b t := by
      refine hbt.mul_continuousOn ?_
      exact (continuousOn_picardSum hbt).mul continuousOn_const
    calc D t = (P t - P b) - (picardSum n ω b t - 1) * P b := by
          simp only [D, sub_mul, one_mul]; abel
      _ = (∫ u in b..t, ω u * P u) - (∫ u in b..t, ω u * picardSum n ω b u) * P b := by
          simp only [P]
          rw [picardSum_eq_add_integral hI hat hmem, picardSum_eq_add_integral hI hbt hmem,
            picardSum_eq_add_integral hI (hω.mono_set (uIcc_subset_uIcc_left
              (Icc_subset_uIcc ⟨hab, hbc⟩))) hmem, add_sub_add_left_eq_sub, add_sub_cancel_left,
            ← intervalIntegral.integral_add_adjacent_intervals i₃ i₄, add_sub_cancel_left]
      _ = ∫ u in b..t, ω u * D u := by
          rw [show (∫ u in b..t, ω u * picardSum n ω b u) * P b =
              ∫ u in b..t, ω u * (picardSum n ω b u * P b) by
            simp only [← mul_assoc]
            exact (((ContinuousLinearMap.mul ℂ 𝔸).flip (P b)).intervalIntegral_comp_comm i₂).symm,
            ← intervalIntegral.integral_sub i₄ i₅]
          simp only [D, mul_sub]
  have key : ∀ k j, n ≤ j + k → ∀ x ∈ I ^ j, ∀ t ∈ Icc b c, x * D t = 0 := by
    intro k
    induction k with
    | zero =>
      intro j hj x hx t _
      have : I ^ j = ⊥ := le_bot_iff.1 fun y hy => by
        rw [show j = n + (j - n) by omega, pow_add, hI, Submodule.bot_mul] at hy
        exact hy
      simp [(Submodule.mem_bot ℂ).1 (this ▸ hx)]
    | succ k ih =>
      intro j hj x hx t ht
      have hint : IntervalIntegrable (fun u => ω u * D u) volume b t :=
        (hsub t ht).1.mul_continuousOn (hDc.mono (by
          rw [uIcc_of_le ht.1]; exact Icc_subset_Icc le_rfl ht.2))
      rw [heq t ht]
      refine ((ContinuousLinearMap.mul ℂ 𝔸 x).intervalIntegral_comp_comm hint).symm.trans
        (intervalIntegral.integral_zero_ae (Eventually.of_forall fun u hu => ?_))
      rw [uIoc_of_le ht.1] at hu
      rw [ContinuousLinearMap.mul_apply', ← mul_assoc]
      exact ih (j + 1) (by omega) _ (by rw [pow_succ]; exact Submodule.mul_mem_mul hx (hmem u))
        u ⟨hu.1.le, hu.2.trans ht.2⟩
  have := key n 0 (by omega) 1 (by rw [Submodule.pow_zero]; exact Submodule.one_le.1 le_rfl) c
    ⟨hbc, le_rfl⟩
  simpa [D, sub_eq_zero] using this

end Canon.NilpotentODE
