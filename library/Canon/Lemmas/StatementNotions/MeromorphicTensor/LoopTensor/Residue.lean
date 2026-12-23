/-
Sums of residues against a linearly recurrent sequence.
-/
import Canon.Lemmas.QuantumGroup.GTL.Tensor.ModeIntegral
import Canon.Lemmas.StatementNotions.MeromorphicTensor.LoopTensor.Shift

/-!
# Sums of residues against a linearly recurrent sequence

A two-sided sequence `c` of numbers with a recurrence is the sequence of the sums of the residues of
`z ^ k` times the rational function with expansion `c`.  If `F` is a fraction `N / p` of polynomials
near the poles, the sums of the residues with `z ^ k F z` are the only sequence with the recurrence
of `c` on which `p`, as a polynomial in the shift, gives `N` on `c`.

## Main results

* `StatementNotions.MeromorphicTensor.eventually_eq_sum_circleIntegral`
-/

noncomputable section

open Polynomial Finset Filter Topology LinearRecurrence
open QuantumGroup QuantumGroup.GTL

namespace StatementNotions.MeromorphicTensor

variable {c : ℕ → ℂ} {Q : Finset ℂ} {K : ℕ} {f : ℂ → ℂ}

variable (c Q K f) in
/-- The sum over `Q` of the Taylor coefficients of `f` times the principal parts of `c`. -/
def residueSum : ℂ :=
  ∑ p ∈ Q, ∑ n ∈ range K, jet f p n * part c Q K p n

/-- Functions with the same germs have the same sum. -/
theorem residueSum_congr {g : ℂ → ℂ} (h : ∀ p ∈ Q, f =ᶠ[𝓝 p] g) :
    residueSum c Q K f = residueSum c Q K g := by
  refine sum_congr rfl fun p hp => ?_
  simp only [jet_congr (h p hp)]

/-- The sum is linear. -/
theorem residueSum_sum {ι : Type*} (s : Finset ι) (a : ι → ℂ) {f : ι → ℂ → ℂ}
    (hf : ∀ i ∈ s, ∀ p ∈ Q, AnalyticAt ℂ (f i) p) :
    residueSum c Q K (fun z => ∑ i ∈ s, a i * f i z) = ∑ i ∈ s, a i * residueSum c Q K (f i) := by
  simp only [residueSum, mul_sum]
  rw [sum_comm (s := s)]
  refine sum_congr rfl fun p hp => ?_
  rw [sum_comm (s := s)]
  refine sum_congr rfl fun n _ => ?_
  rw [jet_sum s (fun i hi => analyticAt_const.fun_mul (hf i hi p hp)), sum_mul]
  exact sum_congr rfl fun i hi => by
    rw [← mul_assoc, show jet (fun z => a i * f i z) p n = a i * jet (f i) p n from
      jet_smul (hf i hi p hp) (a i) n]

/-- Polynomials are evaluated on the sequence. -/
theorem residueSum_eval (hc : IsAdapted c Q K) (g : ℂ[X]) :
    residueSum c Q K (fun z => g.eval z) = evalSeq c g := by
  rw [hc.evalSeq_eq_sum]
  refine sum_congr rfl fun p _ => sum_congr rfl fun n _ => ?_
  have := jet_eval_smul g (1 : ℂ) p n
  simp only [smul_eq_mul, mul_one] at this
  rw [this, smul_eq_mul]

/-- Multiples of a recurrence of the sequence have the sum zero. -/
theorem residueSum_eval_mul (hc : IsAdapted c Q K) (hf : ∀ p ∈ Q, AnalyticAt ℂ f p) {g : ℂ[X]}
    (hg : IsGeneratingPoly g c) : residueSum c Q K (fun z => g.eval z * f z) = 0 := by
  set h : ℂ[X] := ∑ p ∈ Q, ∑ l ∈ range K, jet f p l • interp Q K p l
  have hh : ∀ q ∈ Q, ∀ n < K, jet (fun z => h.eval z) q n = jet f q n := fun q hq n hn => by
    have := jet_eval_smul h (1 : ℂ) q n
    simp only [smul_eq_mul, mul_one] at this
    rw [this]
    simp only [h, map_sum, map_smul, finsetSum_coeff, coeff_smul, taylor_interp hq hn, smul_eq_mul,
      mul_ite, mul_one, mul_zero, ite_and]
    simp [Finset.sum_ite_eq, hq, hn]
  have ha : ∀ (g : ℂ[X]) p, AnalyticAt ℂ (fun z => g.eval z) p := fun g p =>
    AnalyticOnNhd.eval_polynomial g _ (Set.mem_univ p)
  rw [← isGeneratingPoly_iff.1 hg h, ← residueSum_eval hc]
  refine sum_congr rfl fun p hp => sum_congr rfl fun n hn => congrArg (· * _) ?_
  simp only [eval_mul, mul_comm (eval _ h)]
  rw [jet_mul (ha g p) (hf p hp), jet_mul (ha g p) (ha h p)]
  refine sum_congr rfl fun m hm => ?_
  rw [hh p hp]
  have := mem_range.1 hn
  omega

section TwoSided

variable {c B : ℤ → ℂ} {p e N : ℂ[X]} {F : ℂ → ℂ}

/-- A polynomial that annihilates a two-sided sequence is a generating polynomial of its terms from
one place on. -/
theorem isGeneratingPoly_of_aeval_eq_zero {M : Type*} [AddCommGroup M] [Module ℂ M] {c : ℤ → M}
    (h : aeval (seqShift M) e c = 0) (k : ℤ) : IsGeneratingPoly e fun n : ℕ => c (k + n) :=
  isGeneratingPoly_iff.2 fun g => by
    rw [← aeval_seqShift_apply, map_mul, Module.End.mul_apply, h, map_zero, Pi.zero_apply]

/-- A polynomial in the shift multiplies the function under the sum of the residues. -/
theorem aeval_residueSum (c : ℕ → ℂ) (hQ : (0 : ℂ) ∉ Q) (hF : ∀ z ∈ Q, AnalyticAt ℂ F z)
    (g : ℂ[X]) (k : ℤ) :
    aeval (seqShift ℂ) g (fun k => residueSum c Q K fun z => z ^ k * F z) k =
      residueSum c Q K fun z => g.eval z * (z ^ k * F z) := by
  have hne : ∀ z₀ ∈ Q, z₀ ≠ 0 := fun z₀ hz₀ h => hQ (h ▸ hz₀)
  simp only [aeval_seqShift_eq_sum, smul_eq_mul]
  rw [← residueSum_sum (f := fun (n : ℕ) z => z ^ (k + n) * F z) _ _ fun n _ z hz =>
    (analyticAt_id.fun_zpow (hne z hz)).fun_mul (hF z hz)]
  refine residueSum_congr fun z₀ hz₀ => ?_
  filter_upwards [isOpen_ne.mem_nhds (hne z₀ hz₀)] with z hz
  rw [eval_eq_sum_range, sum_mul]
  exact sum_congr rfl fun n _ => by rw [zpow_add₀ hz, zpow_natCast]; ring

/-- **The terms of the sequence are sums of residues.** -/
theorem residueSum_zpow (hQ : (0 : ℂ) ∉ Q) (hc : IsAdapted (fun n : ℕ => c n) Q K)
    (he : e.coeff 0 ≠ 0) (hec : aeval (seqShift ℂ) e c = 0) (k : ℤ) :
    residueSum (fun n : ℕ => c n) Q K (fun z => z ^ k) = c k := by
  set u : ℤ → ℂ := fun k => residueSum (fun n : ℕ => c n) Q K (fun z => z ^ k * 1) with hu
  have hg : IsGeneratingPoly e fun n : ℕ => c n := by
    simpa using isGeneratingPoly_of_aeval_eq_zero hec 0
  have hne : ∀ z₀ ∈ Q, z₀ ≠ 0 := fun z₀ hz₀ h => hQ (h ▸ hz₀)
  have h1 : aeval (seqShift ℂ) e (u - c) = 0 := by
    rw [map_sub, hec, sub_zero]
    funext k
    rw [aeval_residueSum _ hQ fun _ _ => analyticAt_const]
    exact residueSum_eval_mul hc (fun z hz =>
      (analyticAt_id.fun_zpow (hne z hz)).fun_mul analyticAt_const) hg
  have h0 : ∀ n : ℕ, (u - c) n = 0 := fun n => by
    have := residueSum_eval hc (X ^ n)
    rw [evalSeq_X_pow] at this
    simp only [eval_pow, eval_X] at this
    simp [hu, this]
  have hall : ∀ n : ℕ, ∀ k : ℤ, -n ≤ k → (u - c) k = 0 := fun n => by
    induction n with
    | zero => exact fun k hk => by obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (by simpa using hk)
                                   exact h0 m
    | succ n ih =>
      intro k hk
      have := congrFun h1 k
      rw [aeval_seqShift_eq_sum, sum_range_succ', sum_eq_zero fun m _ => by
        rw [ih _ (by push_cast at hk ⊢; omega), smul_zero], zero_add] at this
      simpa [he] using this
  have := hall k.natAbs k (by omega)
  simpa [hu, sub_eq_zero] using this

/-- **A sequence with the recurrences of the sums of residues.** If `F` is `N / p` near the points
of `Q`, the sums of the residues of `z ^ k F z` against `c` are the only sequence `B` with the
recurrence `e` on which `p` gives `N` on `c`. -/
theorem eq_residueSum (hQ : (0 : ℂ) ∉ Q) (hc : IsAdapted (fun n : ℕ => c n) Q K)
    (he : e.coeff 0 ≠ 0) (hpe : IsCoprime p e) (hec : aeval (seqShift ℂ) e c = 0)
    (hF : ∀ z ∈ Q, AnalyticAt ℂ F z)
    (hpF : ∀ z₀ ∈ Q, ∀ᶠ z in 𝓝 z₀, p.eval z * F z = N.eval z)
    (hB : aeval (seqShift ℂ) e B = 0) (hB' : aeval (seqShift ℂ) p B = aeval (seqShift ℂ) N c)
    (k : ℤ) : B k = residueSum (fun n : ℕ => c n) Q K fun z => z ^ k * F z := by
  have hne : ∀ z₀ ∈ Q, z₀ ≠ 0 := fun z₀ hz₀ h => hQ (h ▸ hz₀)
  have hg : IsGeneratingPoly e fun n : ℕ => c n := by
    simpa using isGeneratingPoly_of_aeval_eq_zero hec 0
  refine congrFun (eq_of_isCoprime hpe (c := B)
    (d := fun k => residueSum (fun n : ℕ => c n) Q K fun z => z ^ k * F z) ?_ ?_) k
  · rw [hB']
    funext k
    have : c = fun k => residueSum (fun n : ℕ => c n) Q K fun z => z ^ k * 1 := by
      funext k
      simp [residueSum_zpow hQ hc he hec]
    rw [aeval_residueSum _ hQ hF]
    conv_lhs => rw [this]
    rw [aeval_residueSum _ hQ fun _ _ => analyticAt_const]
    refine residueSum_congr fun z₀ hz₀ => ?_
    filter_upwards [hpF z₀ hz₀] with z hz
    rw [← hz]
    ring
  · rw [hB]
    funext k
    rw [aeval_residueSum _ hQ hF]
    exact (residueSum_eval_mul hc (fun z hz =>
      (analyticAt_id.fun_zpow (hne z hz)).fun_mul (hF z hz)) hg).symm

/-- **The contour integrals are determined by recurrences.** Here `y` is the rational function with
expansion `c`. -/
theorem eventually_eq_sum_circleIntegral {ζ : ℂ} (hζ : ζ ≠ 0) (hQ : (0 : ℂ) ∉ Q)
    (hc : IsAdapted (fun n : ℕ => c n) Q K) {y : ℂ → ℂ}
    (hy : ∀ z ∉ Q, y z = RationalSeries.value (fun n : ℕ => c n) z)
    (he : e.coeff 0 ≠ 0) (hpe : IsCoprime p e)
    (hec : aeval (seqShift ℂ) e (fun k => ζ ^ k * c k) = 0)
    (hF : ∀ z₀ ∈ Q, AnalyticAt ℂ F (ζ * z₀))
    (hpF : ∀ z₀ ∈ Q, ∀ᶠ z in 𝓝 (ζ * z₀), p.eval z * F z = N.eval z)
    (hB : aeval (seqShift ℂ) e B = 0)
    (hB' : aeval (seqShift ℂ) p B = aeval (seqShift ℂ) N fun k => ζ ^ k * c k) (k : ℤ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), B k = ∑ z₀ ∈ Q, (2 * Real.pi * Complex.I)⁻¹ *
      ∮ z in C(ζ * z₀, ε), z ^ k * ζ⁻¹ * F z * y (z / ζ) := by
  have hne : ∀ z₀ ∈ Q, z₀ ≠ 0 := fun z₀ hz₀ h => hQ (h ▸ hz₀)
  have hmul : ∀ k : ℤ, ζ ^ k * ζ ^ (-k) = 1 := fun k => by rw [← zpow_add₀ hζ, add_neg_cancel,
    zpow_zero]
  have hcomp : ∀ (g : ℂ[X]) (z : ℂ), (g.comp (C ζ * X)).eval z = g.eval (ζ * z) := fun g z => by
    simp [eval_comp]
  have hBs : (fun k => ζ ^ k * (ζ ^ (-k) * B k)) = B := funext fun k => by
    rw [← mul_assoc, hmul, one_mul]
  have hFz : ∀ z₀ ∈ Q, AnalyticAt ℂ (fun z => F (ζ * z)) z₀ := fun z₀ hz₀ =>
    (hF z₀ hz₀).fun_comp (by fun_prop)
  have key := eq_residueSum (c := c) (B := fun k => ζ ^ (-k) * B k) (p := p.comp (C ζ * X))
    (e := e.comp (C ζ * X)) (N := N.comp (C ζ * X)) (F := fun z => F (ζ * z)) hQ hc
    (by simpa using he) (hpe.map (compRingHom (C ζ * X)))
    (funext fun k => by rw [aeval_seqShift_comp hζ]; simp only [smul_eq_mul]; rw [hec]; simp) hFz
    (fun z₀ hz₀ => by
      filter_upwards [(continuous_const_mul ζ).tendsto z₀ |>.eventually (hpF z₀ hz₀)] with z hz
      rw [hcomp, hcomp, hz])
    (funext fun k => by rw [aeval_seqShift_comp hζ]; simp only [smul_eq_mul]; rw [hBs, hB]; simp)
    (funext fun k => by
      rw [aeval_seqShift_comp hζ, aeval_seqShift_comp hζ]; simp only [smul_eq_mul]
      rw [hBs, hB']) k
  have hf : ∀ z₀ ∈ Q, AnalyticAt ℂ (fun z => z ^ k * ζ⁻¹ * F z) (ζ * z₀) := fun z₀ hz₀ =>
    ((analyticAt_id.fun_zpow (mul_ne_zero hζ (hne z₀ hz₀))).fun_mul analyticAt_const).fun_mul
      (hF z₀ hz₀)
  have hoff : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ z₀ ∈ Q, ∀ z₁ ∈ Q, ∀ z ∈ Metric.sphere (ζ * z₀) ε,
      z ≠ ζ * z₁ := by
    refine (Q.eventually_all).2 fun z₀ _ => (Q.eventually_all).2 fun z₁ _ => ?_
    rcases eq_or_ne z₁ z₀ with rfl | h
    · filter_upwards [self_mem_nhdsWithin] with ε hε z hz
      exact Metric.ne_of_mem_sphere hz (ne_of_gt hε)
    · filter_upwards [Ioo_mem_nhdsGT (dist_pos.2 fun h' => h (mul_left_cancel₀ hζ h'))]
        with ε hε z hz h'
      rw [Metric.mem_sphere, h'] at hz
      exact hε.2.ne hz.symm
  filter_upwards [(Q.eventually_all).2 fun z₀ hz₀ => hc.eventually_circleIntegral_value
    (ContinuousLinearMap.mul ℂ ℂ) hζ hz₀ (hf z₀ hz₀), hoff, self_mem_nhdsWithin] with ε hε hoff hε0
  simp only [ContinuousLinearMap.mul_apply', smul_eq_mul] at hε
  rw [sum_congr rfl fun z₀ hz₀ => (congrArg _ (circleIntegral.integral_congr (le_of_lt hε0)
    fun z hz => by
      rw [hy (z / ζ) fun h => hoff z₀ hz₀ _ h z hz (mul_div_cancel₀ z hζ).symm])).trans (hε z₀ hz₀),
    ← mul_sum]
  have hj : ∀ z₀ ∈ Q, ∀ n, jet (fun z => (ζ * z) ^ k * ζ⁻¹ * F (ζ * z)) z₀ n =
      ζ ^ k * ζ⁻¹ * jet (fun z => z ^ k * F (ζ * z)) z₀ n := fun z₀ hz₀ n => by
    rw [← smul_eq_mul (ζ ^ k * ζ⁻¹), ← jet_smul (f := fun z => z ^ k * F (ζ * z))
      ((analyticAt_id.fun_zpow (hne z₀ hz₀)).fun_mul (hFz z₀ hz₀))]
    congr 1
    funext z
    rw [mul_zpow, smul_eq_mul]
    ring
  rw [sum_congr rfl fun z₀ hz₀ => sum_congr rfl fun n _ => by rw [hj z₀ hz₀, mul_assoc]]
  simp only [← mul_sum]
  rw [← mul_assoc, show ζ * (ζ ^ k * ζ⁻¹) = ζ ^ k by field_simp]
  refine Eq.trans ?_ (congrArg (ζ ^ k * ·) key)
  rw [← mul_assoc, hmul, one_mul]

end TwoSided

end StatementNotions.MeromorphicTensor

end
