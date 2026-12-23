/-
The interior bound across a time for a diagonal operator perturbed by small terms of first order.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.CrossingGlue

/-!
# Smoothing across a time

Let the coefficients `c` of a path in the completion be continuous across a time and satisfy
`c' = λ c + q + g` off it, where `q` is a term `E t` of first order, small relative to the diagonal
operator `T` in each order and symmetric.  With `ρ = (1 + ε² λ²)⁻¹` the coefficients `ρ λ ^ n c`
satisfy such an equation whose part from `E` is small relative to `ρ λ ^ (n + 1) c`, which has a
finite square integral for each `ε`: the difference `ε² T² ρ` of `ρ` from one is bounded, and for
`n ≤ 1` the symmetry of `E` moves `T²` off the argument.  So it is absorbed, and `λ ^ (n + 1) c`
is square integrable across the time, without any bound assumed in that order.  The smoothed
forcing may itself grow like `J √N √Z` in the smoothed squares `N` and `Z` of the orders `n` and
`n + 1`, with `J` square integrable: a cut-off solution has `|λ|` times its square bounded by the
same identity, which interpolates `N` between the orders `n - 1` and `n + 1 / 2`.

## Main results

* `FarTopology.InstantonClosed.sum_smoothed_term_sq_le`: the smoothed term is relatively small.
* `FarTopology.InstantonClosed.abs_mul_cutoff_sq_le`: the supremum of a cut-off coefficient.
* `FarTopology.InstantonClosed.integral_cutoff_sum_le_of_absorbed`: the absorption.
* `FarTopology.InstantonClosed.exists_energy_bound_of_relative`: the bound in the next order.
-/

open Set MeasureTheory Filter Module UniformSpace
open scoped Topology RealInnerProductSpace

noncomputable section

namespace FarTopology.InstantonClosed

variable {ι S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  {T : End ℝ S} {b : HilbertBasis ι ℝ (Completion S)} {ek : ι → S} {lam : ι → ℝ}

/-- With `c' = l c + f` and `η` vanishing at the ends, `|l| (η c)²` is at every time at most the
square integral of `η f + η' c`. -/
theorem abs_mul_cutoff_sq_le {l a₀ b₀ : ℝ} {c f η : ℝ → ℝ} {S : Set ℝ}
    (hS : S.Countable) (hc : ContinuousOn c (Icc a₀ b₀))
    (hd : ∀ t ∈ Ioo a₀ b₀ \ S, HasDerivAt c (l * c t + f t) t)
    (hf : ContinuousOn f (Ioo a₀ b₀ \ S))
    (hf2 : IntervalIntegrable (fun x => f x ^ 2) volume a₀ b₀) (hη : ContDiff ℝ 1 η)
    (ha : η a₀ = 0) (hb : η b₀ = 0) {t : ℝ} (ht : t ∈ Icc a₀ b₀) :
    |l| * (η t * c t) ^ 2 ≤ ∫ x in a₀..b₀, (η x * f x + deriv η x * c x) ^ 2 := by
  have hab : a₀ ≤ b₀ := ht.1.trans ht.2
  have hfi := intervalIntegrable_of_sq hS hab hf hf2
  have hη' : ContinuousOn (deriv η) (uIcc a₀ b₀) := (hη.continuous_deriv le_rfl).continuousOn
  have hηc : ContinuousOn η (uIcc a₀ b₀) := hη.continuous.continuousOn
  have hcu : ContinuousOn c (uIcc a₀ b₀) := by rwa [uIcc_of_le hab]
  set q : ℝ → ℝ := fun t => deriv η t * c t + η t * (l * c t + f t)
  set q' : ℝ → ℝ := fun t => 2 * (η t * c t) * q t
  have hqi : IntervalIntegrable q' volume a₀ b₀ :=
    ((((hη'.mul hcu).intervalIntegrable).add (IntervalIntegrable.continuousOn_mul
      ((((continuousOn_const.mul hcu).intervalIntegrable).add hfi)) hηc))).continuousOn_mul
        (continuousOn_const.mul (hηc.mul hcu))
  have hL : IntervalIntegrable (fun t => q t ^ 2 + (l * (η t * c t)) ^ 2) volume a₀ b₀ := by
    have hly : ContinuousOn (fun t => l * (η t * c t)) (uIcc a₀ b₀) :=
      continuousOn_const.mul (hηc.mul hcu)
    have hp : ContinuousOn (fun t => deriv η t * c t + η t * (l * c t)) (uIcc a₀ b₀) :=
      (hη'.mul hcu).add (hηc.mul (continuousOn_const.mul hcu))
    refine ((((hp.pow 2).intervalIntegrable).add (hfi.continuousOn_mul
      ((continuousOn_const (c := (2 : ℝ))).mul (hp.mul hηc)))).add
        ((hf2.continuousOn_mul (hηc.pow 2)).add (hly.pow 2).intervalIntegrable)).congr
      fun t _ => by simp only [Pi.pow_apply, Pi.mul_apply, q]; ring
  have hsub : Ioo a₀ t \ S ⊆ Ioo a₀ b₀ \ S := fun x hx => ⟨⟨hx.1.1, hx.1.2.trans_le ht.2⟩, hx.2⟩
  have hqt : IntervalIntegrable q' volume a₀ t :=
    hqi.mono_set (by rw [uIcc_of_le ht.1, uIcc_of_le hab]; exact Icc_subset_Icc le_rfl ht.2)
  have hsq : (η t * c t) ^ 2 = ∫ x in a₀..t, q' x := by
    rw [integral_eq_of_hasDerivAt_off_countable_of_le (fun t => (η t * c t) ^ 2) q' ht.1 hS
      (((hη.continuous.continuousOn).mul (hc.mono (Icc_subset_Icc le_rfl ht.2))).pow 2)
      (fun x hx => ?_) hqt]
    · simp [ha]
    · convert (((hη.differentiable (by simp)).differentiableAt.hasDerivAt).mul
        (hd x (hsub hx))).pow 2 using 1
      any_goals rfl
      show 2 * (η x * c x) * _ = _
      simp [q]
  rw [← integral_cutoff_sq_eq hab hS hc hd hf hf2 hη ha hb, hsq,
    ← intervalIntegral.integral_const_mul]
  refine (intervalIntegral.integral_mono_on ht.1 (hqt.const_mul _) (hL.mono_set
    (by rw [uIcc_of_le ht.1, uIcc_of_le hab]; exact Icc_subset_Icc le_rfl ht.2))
      fun x _ => ?_).trans (intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
        (ae_of_all _ fun x => add_nonneg (sq_nonneg _) (sq_nonneg _)) hL)
  have h1 := sq_nonneg (|l| * (η x * c x) - q x)
  have h2 : (|l| * (η x * c x)) ^ 2 = (l * (η x * c x)) ^ 2 := by
    rw [mul_pow, sq_abs, ← mul_pow]
  simp only [q'] at *
  nlinarith

/-- A square in an order is interpolated between one order below and half an order above, also
after a smoothing. -/
theorem smoothed_sq_le_interpolation {s r v : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) (hv : |v| ≤ 1) (l c : ℝ) (n : ℕ) :
    (v * (r * (l ^ n * c))) ^ 2 ≤
      s * (|l| * (v * (r * (l ^ n * c))) ^ 2) + (s⁻¹) ^ 2 * (l ^ (n - 1) * c) ^ 2 := by
  have hA : 0 ≤ s * (|l| * (v * (r * (l ^ n * c))) ^ 2) := by positivity
  have hB : 0 ≤ (s⁻¹) ^ 2 * (l ^ (n - 1) * c) ^ 2 := by positivity
  have hvr : (v * r) ^ 2 ≤ 1 := by
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _)
      (by rw [abs_mul, abs_of_nonneg hr0]; exact mul_le_one₀ hv hr0 hr1)
  rcases le_or_gt 1 (s * |l|) with h | h
  · nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg (v * (r * (l ^ n * c))))]
  · have hl : |l| ≤ s⁻¹ := by rw [← one_div, le_div_iff₀ hs]; linarith
    have hsinv : 1 ≤ s⁻¹ := one_le_inv₀ hs |>.2 hs1
    refine le_add_of_nonneg_of_le hA ?_
    rw [show v * (r * (l ^ n * c)) = (v * r) * (l ^ n * c) by ring, mul_pow (v * r)]
    refine (mul_le_of_le_one_left (sq_nonneg _) hvr).trans ?_
    cases n with
    | zero => exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hsinv)
    | succ m =>
      rw [Nat.add_sub_cancel, show l ^ (m + 1) * c = l * (l ^ m * c) by ring, mul_pow]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [← sq_abs l]
      exact pow_le_pow_left₀ (abs_nonneg _) hl 2

/-- The smoothed square of the right hand side of a cut-off coefficient is absorbed by a half of
the smoothed next order, up to the lower orders. -/
theorem cutoff_forcing_le_absorbed {f y v w K U V J N Z A c : ℝ}
    (hf : f ≤ 1 / 4 * (c * U + Z) + 2 * (V + J * (1 + Real.sqrt N) * Real.sqrt Z + A * Z))
    (hy : y ≤ U) (hy0 : 0 ≤ y) (hv : v ≤ 1) (hv0 : 0 ≤ v) (hw : w ≤ K) (hw0 : 0 ≤ w)
    (hV : 0 ≤ V) (hN : 0 ≤ N) (hZ : 0 ≤ Z) (hA : 48 * A ≤ 1) (hc : 0 ≤ c) :
    3 / 2 * v * f + 3 * (w * y) ≤
      1 / 2 * (v * Z) + 2 * max (3 / 16 * c + 3 * K) 3 * (U + V) +
        72 * (v * (J ^ 2 + J ^ 2 * N)) := by
  have hU : 0 ≤ U := hy0.trans hy
  have hK : 0 ≤ K := hw0.trans hw
  have h : ∀ u a b : ℝ, 3 * (u * (1 + a) * b) ≤ b ^ 2 / 16 + 72 * (u ^ 2 + u ^ 2 * a ^ 2) :=
    fun u a b => by linarith [sq_nonneg (b / 4 - 6 * (u * (1 + a))), sq_nonneg (u * (1 - a))]
  have hst := h J (Real.sqrt N) (Real.sqrt Z)
  rw [Real.sq_sqrt hZ, Real.sq_sqrt hN] at hst
  linarith [mul_le_mul_of_nonneg_left hf (show 0 ≤ 3 / 2 * v by positivity),
    mul_le_mul hw hy hy0 hK, mul_le_mul_of_nonneg_left hst hv0,
    mul_le_mul_of_nonneg_right hA (mul_nonneg hv0 hZ), mul_le_mul_of_nonneg_right hv hV,
    mul_le_mul_of_nonneg_right hv (mul_nonneg hc hU), mul_nonneg hK hU,
    mul_le_mul_of_nonneg_right (le_max_left (3 / 16 * c + 3 * K) 3) hU,
    mul_le_mul_of_nonneg_right (le_max_right (3 / 16 * c + 3 * K) 3) hV]

/-- A bound that exceeds the data by a half and a small multiple of itself. -/
theorem le_of_half_absorbed {R B a c q j s : ℝ} (hB : B = 1 / 2 * R + a + 72 * q)
    (hR : R ≤ B) (hq : q ≤ (c + s * B) * j) (hs : 72 * s * j ≤ 1 / 4) (hB0 : 0 ≤ B) :
    B ≤ 4 * (a + 72 * c * j) := by
  linarith [mul_le_mul_of_nonneg_right hs hB0]

/-- **Absorption for a family of cut-off coefficients.**  Forcings bounded by a small multiple of
the next order, by `J (1 + √N) √Z` and by data are absorbed, as `N` times the cut-off is itself
bounded by a small multiple of the square integral of the forcings. -/
theorem integral_cutoff_sum_le_of_absorbed {κ : Type*} [Countable κ] {lam : κ → ℝ}
    {y f : κ → ℝ → ℝ} {U V J η : ℝ → ℝ} {A L M M' cc K s a₀ b₀ t₀ : ℝ} (hab : a₀ ≤ b₀)
    (hη : ContDiff ℝ 1 η) (ηa : η a₀ = 0) (ηb : η b₀ = 0) (ηle : ∀ t, |η t| ≤ 1)
    (hK : ∀ t ∈ Icc a₀ b₀, ‖deriv η t‖ ≤ K) (hyc : ∀ k, ContinuousOn (y k) (Icc a₀ b₀))
    (hfc : ∀ k, ContinuousOn (f k) (Ioo a₀ b₀ \ {t₀}))
    (hyd : ∀ k, ∀ t ∈ Ioo a₀ b₀ \ {t₀}, HasDerivAt (y k) (lam k * y k t + f k t) t)
    (hU : IntervalIntegrable U volume a₀ b₀) (hV : IntervalIntegrable V volume a₀ b₀)
    (hJ : IntervalIntegrable (fun t => J t ^ 2) volume a₀ b₀) (hV0 : ∀ t, 0 ≤ V t)
    (hA : 48 * A ≤ 1) (hcc : 0 ≤ cc) (hs0 : 0 ≤ s)
    (hsJ : 72 * s * (∫ t in a₀..b₀, J t ^ 2) ≤ 1 / 4)
    (hZU : ∀ F : Finset κ, ∀ t ∈ Ioo a₀ b₀, t ≠ t₀ → ∑ k ∈ F, (lam k * y k t) ^ 2 ≤ L * U t)
    (hyU : ∀ F : Finset κ, ∀ t ∈ Ioo a₀ b₀, t ≠ t₀ → ∑ k ∈ F, y k t ^ 2 ≤ U t)
    (hNM : ∀ t ∈ Ioo a₀ b₀, t ≠ t₀ → J t ≠ 0 → ∀ F : Finset κ,
      ∑ k ∈ F, y k t ^ 2 ≤ L * M ∧
        ∑ k ∈ F, (η t * y k t) ^ 2 ≤ s * ∑ k ∈ F, |lam k| * (η t * y k t) ^ 2 + M')
    (hfF : ∀ F : Finset κ, ∀ t ∈ Ioo a₀ b₀, t ≠ t₀ → ∑ k ∈ F, f k t ^ 2 ≤
      1 / 4 * (cc * U t + ∑' k, (lam k * y k t) ^ 2) + 2 * (V t + J t *
        (1 + Real.sqrt (∑' k, y k t ^ 2)) * Real.sqrt (∑' k, (lam k * y k t) ^ 2) +
          A * ∑' k, (lam k * y k t) ^ 2))
    (F₀ : Finset κ) :
    ∫ t in a₀..b₀, ∑ k ∈ F₀, (lam k * (η t * y k t)) ^ 2 ≤
      4 * (2 * max (3 / 16 * cc + 3 * K ^ 2) 3 *
        ((∫ t in a₀..b₀, U t) + ∫ t in a₀..b₀, V t) +
          72 * (1 + M') * ∫ t in a₀..b₀, J t ^ 2) := by
  set K' := max (3 / 16 * cc + 3 * K ^ 2) 3
  set jJ := ∫ t in a₀..b₀, J t ^ 2
  set Z : ℝ → ℝ := fun t => ∑' k, (lam k * y k t) ^ 2
  set N : ℝ → ℝ := fun t => ∑' k, y k t ^ 2
  have hZs : ∀ t ∈ Ioo a₀ b₀, t ≠ t₀ → Summable fun k => (lam k * y k t) ^ 2 := fun t ht hne =>
    summable_of_sum_le (fun k => sq_nonneg _) fun F => hZU F t ht hne
  have hNs : ∀ t ∈ Ioo a₀ b₀, t ≠ t₀ → Summable fun k => y k t ^ 2 := fun t ht hne =>
    summable_of_sum_le (fun k => sq_nonneg _) fun F => hyU F t ht hne
  have hN0 : ∀ t, 0 ≤ N t := fun t => tsum_nonneg fun k => sq_nonneg _
  have hm : MeasurableSet (Ioo a₀ b₀ \ {t₀}) := measurableSet_Ioo.diff (measurableSet_singleton _)
  have hres : volume.restrict (Ioo a₀ b₀ \ {t₀}) = volume.restrict (Ioc a₀ b₀) :=
    Measure.restrict_congr_set
      ((sdiff_null_ae_eq_self (measure_singleton t₀)).trans Ioo_ae_eq_Ioc)
  have hae : ∀ᵐ t ∂volume.restrict (Ioc a₀ b₀), t ∈ Ioo a₀ b₀ ∧ t ≠ t₀ := by
    rw [← hres]
    filter_upwards [ae_restrict_mem hm] with t ht using ⟨ht.1, ht.2⟩
  have hUi : IntegrableOn U (Ioc a₀ b₀) := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 hU
  have hVi : IntegrableOn V (Ioc a₀ b₀) := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 hV
  have hZlim : ∀ t ∈ Ioo a₀ b₀, t ≠ t₀ →
      Tendsto (fun F : Finset κ => ∑ k ∈ F, (lam k * y k t) ^ 2) atTop (𝓝 (Z t)) :=
    fun t ht hne => (hZs t ht hne).hasSum
  have hZm : AEStronglyMeasurable Z (volume.restrict (Ioc a₀ b₀)) :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun F : Finset κ =>
      ((continuousOn_finsetSum F fun k _ => (continuousOn_const.mul (hyc k)).pow 2).mono
        Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
      (hae.mono fun t ht => hZlim t ht.1 ht.2)
  have hZi : IntervalIntegrable Z volume a₀ b₀ := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    refine (hUi.const_mul L).mono' hZm (hae.mono fun t ht => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (tsum_nonneg fun k => sq_nonneg _)]
    exact le_of_tendsto (hZlim t ht.1 ht.2) (Eventually.of_forall fun F => hZU F t ht.1 ht.2)
  have hNlim : ∀ t ∈ Ioo a₀ b₀, t ≠ t₀ →
      Tendsto (fun F : Finset κ => ∑ k ∈ F, y k t ^ 2) atTop (𝓝 (N t)) :=
    fun t ht hne => (hNs t ht hne).hasSum
  have hNm : AEStronglyMeasurable N (volume.restrict (Ioc a₀ b₀)) :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun F : Finset κ =>
      ((continuousOn_finsetSum F fun k _ => (hyc k).pow 2).mono
        Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
      (hae.mono fun t ht => hNlim t ht.1 ht.2)
  have hJi : IntegrableOn (fun t => J t ^ 2) (Ioc a₀ b₀) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 hJ
  have hJN : ∀ t ∈ Ioo a₀ b₀, t ≠ t₀ → J t ^ 2 * N t ≤ L * M * J t ^ 2 :=
    fun t ht hne => by
      rcases eq_or_ne (J t) 0 with h | h
      · simp [h]
      · rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (le_of_tendsto (hNlim t ht hne)
          (Eventually.of_forall fun F => (hNM t ht hne h F).1)) (sq_nonneg _)
  set W : ℝ → ℝ := fun t => 1 / 4 * (cc * U t + Z t) + 2 * (V t +
    (J t ^ 2 + L * M * J t ^ 2 + Z t) + A * Z t)
  have hf2 : ∀ k, IntervalIntegrable (fun t => f k t ^ 2) volume a₀ b₀ := fun k => by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    have hZi' := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 hZi
    refine Integrable.mono' (g := W) ((((hUi.const_mul _).add hZi').const_mul _).add
      ((((hVi.add ((hJi.add (hJi.const_mul _)).add hZi')).add (hZi'.const_mul _))).const_mul _))
      ?_ (hae.mono fun t ht => ?_)
    · rw [← hres]
      exact ((hfc k).pow 2).aestronglyMeasurable hm
    · have hZ0 : 0 ≤ Z t := tsum_nonneg fun k => sq_nonneg _
      have h := hfF {k} t ht.1 ht.2
      have hst : J t * (1 + Real.sqrt (N t)) * Real.sqrt (Z t) ≤
          J t ^ 2 + J t ^ 2 * N t + Z t := by
        nlinarith [sq_nonneg (J t * (1 + Real.sqrt (N t)) - Real.sqrt (Z t)),
          sq_nonneg (J t * (1 - Real.sqrt (N t))), Real.sq_sqrt hZ0, Real.sq_sqrt (hN0 t)]
      have hJ' := hJN t ht.1 ht.2
      simp only [Finset.sum_singleton] at h
      simp only [W, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (f k t))]
      linarith
  have hηc : ContinuousOn η (uIcc a₀ b₀) := hη.continuous.continuousOn
  have hη'c : ContinuousOn (deriv η) (uIcc a₀ b₀) := (hη.continuous_deriv le_rfl).continuousOn
  have hycu : ∀ k, ContinuousOn (y k) (uIcc a₀ b₀) := fun k => by
    rw [uIcc_of_le hab]; exact hyc k
  have hmode : ∀ k, IntervalIntegrable
      (fun t => (η t * f k t + deriv η t * y k t) ^ 2) volume a₀ b₀ ∧
      ∫ t in a₀..b₀, (lam k * (η t * y k t)) ^ 2 ≤
        ∫ t in a₀..b₀, (η t * f k t + deriv η t * y k t) ^ 2 := fun k => by
    have hfi := intervalIntegrable_of_sq (countable_singleton t₀) hab (hfc k) (hf2 k)
    have hR : IntervalIntegrable (fun t => (η t * f k t + deriv η t * y k t) ^ 2) volume a₀ b₀ :=
      ((((hf2 k).continuousOn_mul (hηc.pow 2)).add (hfi.continuousOn_mul
        ((continuousOn_const (c := (2 : ℝ))).mul (hηc.mul (hη'c.mul (hycu k)))))).add
          ((hη'c.mul (hycu k)).pow 2).intervalIntegrable).congr fun t _ => by
        simp only [Pi.pow_apply, Pi.mul_apply]; ring
    set p : ℝ → ℝ := fun t => deriv η t * y k t + η t * (lam k * y k t)
    have hpc : ContinuousOn p (uIcc a₀ b₀) :=
      (hη'c.mul (hycu k)).add (hηc.mul (continuousOn_const.mul (hycu k)))
    have hly : ContinuousOn (fun t => lam k * (η t * y k t)) (uIcc a₀ b₀) :=
      continuousOn_const.mul (hηc.mul (hycu k))
    have hL : IntervalIntegrable (fun t =>
        (deriv η t * y k t + η t * (lam k * y k t + f k t)) ^ 2 + (lam k * (η t * y k t)) ^ 2)
        volume a₀ b₀ :=
      ((((hpc.pow 2).intervalIntegrable).add (hfi.continuousOn_mul
        ((continuousOn_const (c := (2 : ℝ))).mul (hpc.mul hηc)))).add
          (((hf2 k).continuousOn_mul (hηc.pow 2)).add (hly.pow 2).intervalIntegrable)).congr
        fun t _ => by simp only [Pi.pow_apply, Pi.mul_apply, p]; ring
    refine ⟨hR, ?_⟩
    rw [← integral_cutoff_sq_eq hab (countable_singleton t₀) (hyc k) (hyd k) (hfc k) (hf2 k) hη
      ηa ηb]
    exact intervalIntegral.integral_mono_on hab (hly.pow 2).intervalIntegrable hL
      fun t _ => le_add_of_nonneg_left (sq_nonneg _)
  -- absorption
  set I : Finset κ → ℝ := fun F => ∫ t in a₀..b₀, ∑ k ∈ F, (lam k * (η t * y k t)) ^ 2
  set R : ℝ → ℝ := fun t => η t ^ 2 * Z t
  have hRi : IntervalIntegrable R volume a₀ b₀ := hZi.continuousOn_mul (hηc.pow 2)
  have hIlim : Tendsto I atTop (𝓝 (∫ t in a₀..b₀, R t)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence R
      (Eventually.of_forall fun F => ?_) (Eventually.of_forall fun F => ?_) hRi ?_
    · rw [uIoc_of_le hab]
      exact ((continuousOn_finsetSum F fun k _ => (continuousOn_const.mul
        (hη.continuous.continuousOn.mul (hyc k))).pow 2).mono
          Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    · rw [uIoc_of_le hab, ← ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [hae] with t ht
      rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun k _ => sq_nonneg _)]
      simp only [R, mul_left_comm (lam _), mul_pow, ← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      simpa only [Z, mul_pow] using (hZs t ht.1 ht.2).sum_le_tsum F fun k _ => sq_nonneg _
    · rw [uIoc_of_le hab, ← ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [hae] with t ht
      simp only [R, mul_left_comm (lam _), mul_pow (η t), ← Finset.mul_sum]
      exact (hZlim t ht.1 ht.2).const_mul _
  set D := (∫ t in a₀..b₀, U t) + ∫ t in a₀..b₀, V t
  have hD0 : 0 ≤ D := add_nonneg (intervalIntegral.integral_nonneg_of_ae_restrict hab (by
    rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
    exact hae.mono fun t ht => le_trans (by simp) (hyU ∅ t ht.1 ht.2)))
    (intervalIntegral.integral_nonneg hab fun t _ => hV0 t)
  set Q : ℝ → ℝ := fun t => η t ^ 2 * (J t ^ 2 + J t ^ 2 * N t)
  have hQ : IntervalIntegrable Q volume a₀ b₀ := by
    refine (IntervalIntegrable.continuousOn_mul ?_ (hηc.pow 2))
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    refine hJi.add (Integrable.mono' (hJi.const_mul (L * M))
      (hJi.aestronglyMeasurable.mul hNm) (hae.mono fun t ht => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hN0 t))]
    exact hJN t ht.1 ht.2
  set B := 1 / 2 * (∫ t in a₀..b₀, R t) + 2 * K' * D + 72 * ∫ t in a₀..b₀, Q t
  have hB : ∀ F : Finset κ,
      ∑ k ∈ F, ∫ t in a₀..b₀, (η t * f k t + deriv η t * y k t) ^ 2 ≤ B := fun F => by
    simp only [B, D]
    rw [← intervalIntegral.integral_finsetSum fun k _ => (hmode k).1,
      ← intervalIntegral.integral_add hU hV,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hRi.const_mul _) ((hU.add hV).const_mul _),
      ← intervalIntegral.integral_add ((hRi.const_mul _).add ((hU.add hV).const_mul _))
        (hQ.const_mul _)]
    refine intervalIntegral.integral_mono_ae_restrict hab
      ((IntervalIntegrable.sum F fun k _ => (hmode k).1).congr fun t _ => by simp)
      (((hRi.const_mul _).add ((hU.add hV).const_mul _)).add (hQ.const_mul _)) ?_
    rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
    filter_upwards [hae] with t ht
    have hU0 : 0 ≤ U t := le_trans (by simp) (hyU ∅ t ht.1 ht.2)
    have hV0 : 0 ≤ V t := hV0 t
    have hη2 : η t ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (ηle t)
    have hK2 : deriv η t ^ 2 ≤ K ^ 2 := by
      rw [← sq_abs, ← Real.norm_eq_abs]
      exact pow_le_pow_left₀ (norm_nonneg _) (hK t (Ioo_subset_Icc_self ht.1)) 2
    have hy2 : ∑ k ∈ F, y k t ^ 2 ≤ U t := hyU F t ht.1 ht.2
    have hterm : ∀ k, (η t * f k t + deriv η t * y k t) ^ 2 ≤
        3 / 2 * η t ^ 2 * f k t ^ 2 + 3 * (deriv η t ^ 2 * y k t ^ 2) := fun k => by
      nlinarith [sq_nonneg (η t * f k t - 2 * deriv η t * y k t)]
    refine (Finset.sum_le_sum fun k _ => hterm k).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    exact cutoff_forcing_le_absorbed (A := A) (hfF F t ht.1 ht.2) hy2
      (Finset.sum_nonneg fun k _ => sq_nonneg _) hη2 (sq_nonneg _) hK2 (sq_nonneg _) hV0
      (hN0 t) (tsum_nonneg fun k => sq_nonneg _) hA hcc
  have hB0 : 0 ≤ B := le_trans (by simp) (hB ∅)
  -- the supremum of the cut-off coefficients interpolates the order `n`
  have hsup : ∀ t ∈ Ioo a₀ b₀, t ≠ t₀ →
      Q t ≤ (1 + M' + s * B) * J t ^ 2 := fun t ht hne => by
    have hη2 : η t ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (ηle t)
    simp only [Q]
    rcases eq_or_ne (J t) 0 with h | h
    · simp [h]
    have hN : η t ^ 2 * N t ≤ M' + s * B := by
      refine le_of_tendsto ((hNlim t ht hne).const_mul _) (Eventually.of_forall fun F => ?_)
      rw [Finset.mul_sum]
      simp only [← mul_pow]
      refine ((hNM t ht hne h F).2).trans ?_
      rw [add_comm]
      refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hs0)
      refine (Finset.sum_le_sum fun k _ => ?_).trans (hB F)
      exact abs_mul_cutoff_sq_le (countable_singleton t₀) (hyc k) (hyd k) (hfc k) (hf2 k) hη
        ηa ηb (Ioo_subset_Icc_self ht)
    nlinarith [mul_le_mul_of_nonneg_right hN (sq_nonneg (J t)),
      mul_le_mul_of_nonneg_right hη2 (sq_nonneg (J t))]
  have hQle : ∫ t in a₀..b₀, Q t ≤ (1 + M' + s * B) * jJ := by
    simp only [jJ]
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_ae_restrict hab hQ (hJ.const_mul _) ?_
    rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
    exact hae.mono fun t ht => hsup t ht.1 ht.2
  have hI : ∀ F, I F ≤ B := fun F => by
    have hsplit : ∀ k, IntervalIntegrable (fun t => (lam k * (η t * y k t)) ^ 2) volume a₀ b₀ :=
      fun k => ((continuousOn_const.mul (hηc.mul (hycu k))).pow 2).intervalIntegrable
    simp only [I]
    rw [intervalIntegral.integral_finsetSum fun k _ => hsplit k]
    exact (Finset.sum_le_sum fun k _ => (hmode k).2).trans (hB F)
  have hlimR := le_of_tendsto hIlim (Eventually.of_forall hI)
  have hlim : B ≤ 4 * (2 * K' * D + 72 * (1 + M') * jJ) :=
    le_of_half_absorbed rfl hlimR hQle hsJ hB0
  exact (hI F₀).trans hlim

/-- The weights `(1 + ε² λ²)⁻¹` are positive, at most one, and so are their products with
`ε² |λ|` (for `ε ≤ 1`) and with `ε² λ²`. -/
theorem smoothingWeight_bounds {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) (l : ℝ) :
    0 < (1 + ε ^ 2 * l ^ 2)⁻¹ ∧ (1 + ε ^ 2 * l ^ 2)⁻¹ ≤ 1 ∧
      |ε ^ 2 * l * (1 + ε ^ 2 * l ^ 2)⁻¹| ≤ 1 ∧
      |ε ^ 2 * l ^ 2 * (1 + ε ^ 2 * l ^ 2)⁻¹| ≤ 1 := by
  have hp : 0 < 1 + ε ^ 2 * l ^ 2 := by positivity
  refine ⟨inv_pos.2 hp, inv_le_one_of_one_le₀ (by nlinarith), ?_, ?_⟩
  · rw [abs_mul, abs_of_pos (inv_pos.2 hp), ← div_eq_mul_inv, div_le_one hp, abs_le]
    have h2 : ε ^ 2 ≤ 1 := pow_le_one₀ h0.le h1
    constructor <;> nlinarith [sq_nonneg (ε * (l - 1)), sq_nonneg (ε * (l + 1))]
  · rw [abs_of_nonneg (by positivity), ← div_eq_mul_inv, div_le_one hp]
    linarith

/-- A power of the operator on a combination of eigenvectors. -/
theorem pow_sum_eigen_smul (heig : ∀ k, T (ek k) = lam k • ek k) (F : Finset ι) (a : ι → ℝ)
    (i : ℕ) : (T ^ i) (∑ k ∈ F, a k • ek k) = ∑ k ∈ F, (lam k ^ i * a k) • ek k := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', Module.End.mul_apply, ih, map_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [map_smul, heig, smul_smul, pow_succ]; ring_nf

variable (hsymm : T.IsSymmetric) (hek : ∀ k, (ek k : Completion S) = b k)
  (heig : ∀ k, T (ek k) = lam k • ek k)

include hek heig

/-- Its norm is that of the coefficients. -/
theorem norm_sq_pow_sum_eigen (F : Finset ι) (a : ι → ℝ) (i : ℕ) :
    ‖(T ^ i) (∑ k ∈ F, a k • ek k)‖ ^ 2 = ∑ k ∈ F, (lam k ^ i * a k) ^ 2 := by
  have h : Orthonormal ℝ ek := by
    classical
    exact orthonormal_iff_ite.2 fun j k => by
      rw [← Completion.inner_coe, hek, hek]
      exact orthonormal_iff_ite.1 b.orthonormal j k
  rw [pow_sum_eigen_smul heig, ← real_inner_self_eq_norm_sq, h.inner_sum]
  simp [sq]

include hsymm

/-- **The smoothed term is small relative to the smoothed next order.**  If `E` is symmetric and
small in the orders up to `max n 1`, the coefficients `ρ λ ^ n ⟪E eₖ, x⟫` are small relative to
`ρ λ ^ (n + 1)` times those of `x`, up to the orders up to `n` of `x`. -/
theorem sum_smoothed_term_sq_le {E : End ℝ S} (hE : E.IsSymmetric) {n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hEb : ∀ j ≤ max n 1, ∀ y, ‖(T ^ j) (E y)‖ ≤ δ * ∑ i ∈ Finset.range (j + 2), ‖(T ^ i) y‖)
    {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) (x : Completion S) {U Z : ℝ}
    (hU : ∀ i ≤ n, ∀ F : Finset ι, ∑ k ∈ F, (lam k ^ i * ⟪b k, x⟫) ^ 2 ≤ U)
    (hZ : ∀ F : Finset ι,
      ∑ k ∈ F, (lam k ^ (n + 1) * ((1 + ε ^ 2 * lam k ^ 2)⁻¹ * ⟪b k, x⟫)) ^ 2 ≤ Z)
    (F : Finset ι) :
    ∑ k ∈ F, ((1 + ε ^ 2 * lam k ^ 2)⁻¹ * (lam k ^ n * ⟪(E (ek k) : Completion S), x⟫)) ^ 2 ≤
      32 * δ ^ 2 * ((n + 1) ^ 2 * U + Z) := by
  set ρ : ι → ℝ := fun k => (1 + ε ^ 2 * lam k ^ 2)⁻¹
  have hρ := fun k => smoothingWeight_bounds h0 h1 (lam k)
  have hU0 : 0 ≤ U := le_trans (by simp) (hU 0 n.zero_le ∅)
  have hZ0 : 0 ≤ Z := le_trans (by simp) (hZ ∅)
  have hinner : ∀ j k, ⟪ek j, ek k⟫ = ⟪b j, b k⟫ := fun j k => by
    rw [← hek, ← hek, Completion.inner_coe]
  suffices hfin : ∀ G : Finset ι, ∑ k ∈ F, (ρ k * (lam k ^ n *
      ⟪(E (ek k) : Completion S), ((∑ l ∈ G, ⟪b l, x⟫ • ek l : S) : Completion S)⟫)) ^ 2 ≤
        32 * δ ^ 2 * ((n + 1) ^ 2 * U + Z) by
    refine le_of_tendsto (x := (atTop : Filter (Finset ι))) ?_ (Eventually.of_forall hfin)
    refine tendsto_finsetSum F fun k _ => (((Tendsto.inner tendsto_const_nhds ?_).const_mul
      _).const_mul _).pow 2
    have h : ∀ G : Finset ι, ((∑ l ∈ G, ⟪b l, x⟫ • ek l : S) : Completion S) =
        ∑ l ∈ G, b.repr x l • b l := fun G => by
      rw [← Completion.coe_toComplL (𝕜 := ℝ), map_sum]
      simp [hek, b.repr_apply_apply]
    simp only [h]
    exact b.hasSum_repr x
  intro G
  set a : ι → ℝ := fun l => ρ l * ⟪b l, x⟫
  set y := ∑ l ∈ G, a l • ek l with hy
  set xG := ∑ l ∈ G, ⟪b l, x⟫ • ek l
  set q : ι → ℝ := fun k => ρ k * (lam k ^ n * ⟪(E (ek k) : Completion S), (xG : Completion S)⟫)
  set w := ∑ k ∈ F, (q k * ρ k) • ek k with hw
  have hxy : xG = y + ε ^ 2 • (T ^ 2) y := by
    rw [hy, pow_sum_eigen_smul heig, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [smul_smul, ← add_smul]
    congr 1
    simp only [a, ρ]
    field_simp
  -- the pairing that gives the squares
  have hpair : ∑ k ∈ F, q k ^ 2 = ⟪(T ^ n) (E xG), w⟫ := by
    rw [hw, inner_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [real_inner_smul_right]
    have hT : ⟪(T ^ n) (E xG), ek k⟫ = lam k ^ n * ⟪E (ek k), xG⟫ := by
      rw [← Completion.inner_coe, hek, real_inner_comm, inner_pow_coe hsymm hek heig, ← hek,
        Completion.inner_coe, ← hE]
    rw [hT, sq]
    simp only [q, Completion.inner_coe]
    ring
  set Sy := ∑ i ∈ Finset.range (n + 2), ‖(T ^ i) y‖
  have hw' : ∀ (i : ℕ) (s : ℝ), (∀ k, |s * lam k ^ i * ρ k| ≤ 1) →
      |s| * ‖(T ^ i) w‖ ≤ Real.sqrt (∑ k ∈ F, q k ^ 2) := fun i s hs => by
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, sq_abs, hw, norm_sq_pow_sum_eigen hek heig, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    calc s ^ 2 * (lam k ^ i * (q k * ρ k)) ^ 2 = (s * lam k ^ i * ρ k) ^ 2 * q k ^ 2 := by ring
      _ ≤ 1 * q k ^ 2 := mul_le_mul_of_nonneg_right
          (by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (hs k)) (sq_nonneg _)
      _ = _ := one_mul _
  have hw0 : ‖w‖ ≤ Real.sqrt (∑ k ∈ F, q k ^ 2) := by
    simpa using hw' 0 1 fun k => by simpa [ρ, abs_of_pos (hρ k).1] using (hρ k).2.1
  have hw1 : ε ^ 2 * ‖T w‖ ≤ Real.sqrt (∑ k ∈ F, q k ^ 2) := by
    have h := hw' 1 (ε ^ 2) fun k => by rw [pow_one]; exact (hρ k).2.2.1
    rwa [abs_of_nonneg (sq_nonneg ε), pow_one] at h
  have hw2 : ε ^ 2 * ‖(T ^ 2) w‖ ≤ Real.sqrt (∑ k ∈ F, q k ^ 2) := by
    have h := hw' 2 (ε ^ 2) fun k => (hρ k).2.2.2
    rwa [abs_of_nonneg (sq_nonneg ε)] at h
  set Q := Real.sqrt (∑ k ∈ F, q k ^ 2)
  have hQ0 : 0 ≤ Q := Real.sqrt_nonneg _
  have hε2 : 0 ≤ ε ^ 2 := sq_nonneg ε
  have hS : 0 ≤ Sy := Finset.sum_nonneg fun i _ => norm_nonneg _
  have hmem : ∀ i < n + 2, ‖(T ^ i) y‖ ≤ Sy := fun i hi =>
    Finset.single_le_sum (f := fun i => ‖(T ^ i) y‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_range.2 hi)
  have hA : |⟪(T ^ n) (E y), w⟫| ≤ δ * Sy * Q :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul (hEb n (le_max_left _ _) y) hw0 (norm_nonneg _)
      (mul_nonneg hδ hS))
  have hεε : ε ^ 2 ≤ 1 := pow_le_one₀ h0.le h1
  have hB : ε ^ 2 * |⟪(T ^ n) (E ((T ^ 2) y)), w⟫| ≤ 3 * δ * Sy * Q := by
    have hδSQ : 0 ≤ δ * Sy * Q := by positivity
    rcases Nat.lt_or_ge n 2 with hn | hn
    · interval_cases n
      · rw [pow_zero, Module.End.one_apply, hE, show (T ^ 2) y = T (T y) by
          rw [pow_two, Module.End.mul_apply], hsymm]
        have h := hEb 1 (le_max_right _ _) w
        rw [pow_one, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_zero, zero_add, pow_zero, Module.End.one_apply, pow_one] at h
        have hTy : ‖T y‖ ≤ Sy := by simpa using hmem 1 (by omega)
        have h' : ε ^ 2 * ‖T (E w)‖ ≤ 3 * δ * Q := by
          nlinarith [mul_le_mul_of_nonneg_left h hε2, mul_le_mul_of_nonneg_left hw1 hδ,
            mul_le_mul_of_nonneg_left hw2 hδ, mul_le_mul_of_nonneg_left hw0 hδ,
            mul_le_of_le_one_left (mul_nonneg hδ (norm_nonneg w)) hεε]
        nlinarith [mul_le_mul_of_nonneg_left (abs_real_inner_le_norm (T y) (T (E w))) hε2,
          mul_le_mul hTy h' (mul_nonneg hε2 (norm_nonneg _)) hS]
      · rw [pow_one, hsymm, hE]
        have h := hEb 0 (Nat.zero_le _) (T w)
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
          pow_zero, Module.End.one_apply, Module.End.one_apply, pow_one,
          show T (T w) = (T ^ 2) w by rw [pow_two, Module.End.mul_apply]] at h
        have hTy : ‖(T ^ 2) y‖ ≤ Sy := hmem 2 (by omega)
        have h' : ε ^ 2 * ‖E (T w)‖ ≤ 2 * δ * Q := by
          nlinarith [mul_le_mul_of_nonneg_left h hε2, mul_le_mul_of_nonneg_left hw1 hδ,
            mul_le_mul_of_nonneg_left hw2 hδ]
        nlinarith [mul_le_mul_of_nonneg_left (abs_real_inner_le_norm ((T ^ 2) y) (E (T w))) hε2,
          mul_le_mul hTy h' (mul_nonneg hε2 (norm_nonneg _)) hS]
    · obtain ⟨m, rfl⟩ : ∃ m, n = 2 + m := ⟨n - 2, by omega⟩
      have hT2 : ∀ z, (T ^ 2) z = T (T z) := fun z => by rw [pow_two, Module.End.mul_apply]
      rw [pow_add, Module.End.mul_apply, hT2 ((T ^ m) _), hsymm, hsymm, ← hT2 w]
      have h : ‖(T ^ m) (E ((T ^ 2) y))‖ ≤ δ * Sy := by
        refine (hEb m (le_max_of_le_left (by omega)) _).trans (mul_le_mul_of_nonneg_left ?_ hδ)
        simp only [Sy, ← Module.End.mul_apply, ← pow_add]
        rw [show 2 + m + 2 = m + 2 + 2 by omega, Finset.sum_range_succ' _ (m + 2 + 1),
          Finset.sum_range_succ' _ (m + 2)]
        nlinarith [norm_nonneg ((T ^ 0) y), norm_nonneg ((T ^ (0 + 1)) y)]
      nlinarith [mul_le_mul_of_nonneg_left
          (abs_real_inner_le_norm ((T ^ m) (E ((T ^ 2) y))) ((T ^ 2) w)) hε2,
        mul_le_mul h hw2 (mul_nonneg hε2 (norm_nonneg _)) (mul_nonneg hδ hS)]
  have hQS : Q ≤ 4 * δ * Sy := by
    have hsq : Q ^ 2 ≤ 4 * δ * Sy * Q := by
      rw [Real.sq_sqrt (Finset.sum_nonneg fun k _ => sq_nonneg _), hpair, hxy, map_add, map_add,
        map_smul, map_smul, inner_add_left, real_inner_smul_left]
      nlinarith [le_abs_self ⟪(T ^ n) (E y), w⟫,
        mul_le_mul_of_nonneg_left (le_abs_self ⟪(T ^ n) (E ((T ^ 2) y)), w⟫) hε2]
    rcases hQ0.eq_or_lt with h | h
    · rw [← h]; positivity
    · exact le_of_mul_le_mul_right (by linarith [hsq]) h
  have hSle : Sy ≤ (n + 1) * Real.sqrt U + Real.sqrt Z := by
    simp only [Sy]
    rw [Finset.sum_range_succ]
    refine add_le_add ((Finset.sum_le_sum (g := fun _ => Real.sqrt U) fun i hi => ?_).trans_eq
      (by simp)) (Real.le_sqrt_of_sq_le ?_)
    · refine Real.le_sqrt_of_sq_le ((norm_sq_pow_sum_eigen hek heig G a i).trans_le
        ((Finset.sum_le_sum fun l _ => ?_).trans
          (hU i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)) G)))
      rw [show lam l ^ i * a l = ρ l * (lam l ^ i * ⟪b l, x⟫) by simp only [a]; ring, mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (hρ l).1.le (hρ l).2.1)
    · rw [norm_sq_pow_sum_eigen hek heig]
      exact hZ G
  calc ∑ k ∈ F, q k ^ 2 = Q ^ 2 := (Real.sq_sqrt (Finset.sum_nonneg fun k _ => sq_nonneg _)).symm
    _ ≤ (4 * δ * ((n + 1) * Real.sqrt U + Real.sqrt Z)) ^ 2 :=
        pow_le_pow_left₀ hQ0 (hQS.trans (mul_le_mul_of_nonneg_left hSle (by positivity))) 2
    _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_left (add_sq_le (a := ((n : ℝ) + 1) * Real.sqrt U)
          (b := Real.sqrt Z)) (show 0 ≤ 16 * δ ^ 2 by positivity)
        rw [mul_pow ((n : ℝ) + 1), Real.sq_sqrt hU0, Real.sq_sqrt hZ0] at h
        linarith

/-- **The bound in the next order.**  Continuous coefficients that solve `c' = λ c + q + g` off a
time, with `q` a small symmetric term of first order, have `λ ^ (n + 1) c` square integrable inside,
as soon as the orders up to `n` of `c` are dominated and the smoothed order `n` of `g` is, up to a
small multiple of the smoothed order `n + 1` of `c` and a term `J √N √Z`. -/
theorem exists_energy_bound_of_relative [Countable ι] {n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hδ' : δ ≤ 1 / 16) {E : ℝ → End ℝ S} {x : ℝ → Completion S} {c g : ι → ℝ → ℝ}
    {U V J : ℝ → ℝ} {A M : ℝ} {a₀ a₁ b₁ b₀ t₀ : ℝ} (ha : a₀ < a₁) (h₁ : a₁ ≤ b₁) (hb : b₁ < b₀)
    (hE : ∀ t ∈ Ioo a₀ b₀, t ≠ t₀ → (E t).IsSymmetric)
    (hEb : ∀ t ∈ Ioo a₀ b₀, t ≠ t₀ → ∀ j ≤ max n 1, ∀ y,
      ‖(T ^ j) (E t y)‖ ≤ δ * ∑ i ∈ Finset.range (j + 2), ‖(T ^ i) y‖)
    (hx : ∀ k, ∀ t ∈ Ioo a₀ b₀, t ≠ t₀ → ⟪b k, x t⟫ = c k t)
    (hc : ∀ k, ContinuousOn (c k) (Icc a₀ b₀))
    (hd : ∀ k, ∀ t ∈ Ioo a₀ b₀, t ≠ t₀ → HasDerivAt (c k)
      (lam k * c k t + ⟪(E t (ek k) : Completion S), x t⟫ + g k t) t)
    (hq : ∀ k, ContinuousOn (fun t => ⟪(E t (ek k) : Completion S), x t⟫) (Ioo a₀ b₀ \ {t₀}))
    (hg : ∀ k, ContinuousOn (g k) (Ioo a₀ b₀ \ {t₀}))
    (hU : IntervalIntegrable U volume a₀ b₀) (hV : IntervalIntegrable V volume a₀ b₀)
    (hUc : ∀ i ≤ n, ∀ F : Finset ι, ∀ t ∈ Ioo a₀ b₀, t ≠ t₀ →
      ∑ k ∈ F, (lam k ^ i * c k t) ^ 2 ≤ U t)
    (hA : 0 ≤ A) (hV0 : ∀ t, 0 ≤ V t)
    (hJ : IntervalIntegrable (fun t => J t ^ 2) volume a₀ b₀)
    (hM : ∀ t ∈ Ioo a₀ b₀, t ≠ t₀ → J t ≠ 0 →
      ∀ F : Finset ι, ∑ k ∈ F, (lam k ^ (n - 1) * c k t) ^ 2 ≤ M)
    (hVg : ∀ ε, 0 < ε → ε ≤ 1 → ∀ t ∈ Ioo a₀ b₀, t ≠ t₀ → ∀ N Z : ℝ,
      (∀ F : Finset ι, ∑ k ∈ F, ((1 + ε ^ 2 * lam k ^ 2)⁻¹ * (lam k ^ n * c k t)) ^ 2 ≤ N) →
      (∀ F : Finset ι,
        ∑ k ∈ F, (lam k * ((1 + ε ^ 2 * lam k ^ 2)⁻¹ * (lam k ^ n * c k t))) ^ 2 ≤ Z) →
      ∀ F : Finset ι, ∑ k ∈ F, ((1 + ε ^ 2 * lam k ^ 2)⁻¹ * (lam k ^ n * g k t)) ^ 2 ≤
        V t + J t * (1 + Real.sqrt N) * Real.sqrt Z + A * ε ^ 2 * Z) :
    ∃ C, ∀ F : Finset ι, ∫ t in a₁..b₁, ∑ k ∈ F, (lam k ^ (n + 1) * c k t) ^ 2 ≤ C := by
  obtain ⟨η, hη, ηa, ηb, η1, ηle⟩ := exists_cutoff_Icc ha hb
  have hη' := hη.continuous_deriv le_rfl
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc a₀ b₀) hη'.continuousOn
  have hab : a₀ ≤ b₀ := by linarith
  set K' := max (3 / 16 * ((n : ℝ) + 1) ^ 2 + 3 * K ^ 2) 3
  set jJ := ∫ t in a₀..b₀, J t ^ 2
  have hjJ : 0 ≤ jJ := intervalIntegral.integral_nonneg (by linarith) fun t _ => sq_nonneg _
  set s : ℝ := (288 * jJ + 1)⁻¹ with hsd
  have hs0 : 0 < s := inv_pos.2 (by linarith)
  have hs1 : s ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  refine ⟨4 * (4 * (2 * K' * ((∫ t in a₀..b₀, U t) + ∫ t in a₀..b₀, V t) +
    72 * (1 + s⁻¹ ^ 2 * max M 0) * jJ)), fun F₀ => ?_⟩
  -- a parameter for which the weights are at least one half on the given coefficients
  set ε : ℝ := (1 + 48 * A + ∑ k ∈ F₀, |lam k|)⁻¹ with hεd
  have hsum : 0 ≤ ∑ k ∈ F₀, |lam k| := Finset.sum_nonneg fun k _ => abs_nonneg _
  have hden : 0 < 1 + 48 * A + ∑ k ∈ F₀, |lam k| := by linarith
  have h0 : 0 < ε := inv_pos.2 hden
  have h1 : ε ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hAε : 48 * (A * ε ^ 2) ≤ 1 := by
    have h : 48 * A * ε ≤ 1 := by
      rw [hεd, ← div_eq_mul_inv, div_le_one hden]
      linarith
    nlinarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg hA h0.le)]
  set ρ : ι → ℝ := fun k => (1 + ε ^ 2 * lam k ^ 2)⁻¹
  have hρ := fun k => smoothingWeight_bounds h0 h1 (lam k)
  set y : ι → ℝ → ℝ := fun k t => ρ k * (lam k ^ n * c k t)
  set f : ι → ℝ → ℝ := fun k t => ρ k * (lam k ^ n * ⟪(E t (ek k) : Completion S), x t⟫) +
    ρ k * (lam k ^ n * g k t)
  set Z : ℝ → ℝ := fun t => ∑' k, (lam k * y k t) ^ 2
  set N : ℝ → ℝ := fun t => ∑' k, y k t ^ 2
  have hyk : ∀ k t, (lam k * y k t) ^ 2 ≤ (ε ^ 2)⁻¹ * (lam k ^ n * c k t) ^ 2 := fun k t => by
    rw [show lam k * y k t = (lam k * ρ k) * (lam k ^ n * c k t) by simp only [y]; ring, mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [← one_div, le_div_iff₀ (by positivity)]
    calc (lam k * ρ k) ^ 2 * ε ^ 2 = ε ^ 2 * lam k ^ 2 * ρ k * ρ k := by ring
      _ ≤ 1 * 1 := mul_le_mul ((le_abs_self _).trans (hρ k).2.2.2) (hρ k).2.1 (hρ k).1.le
          zero_le_one
      _ = 1 := one_mul 1
  have hyF : ∀ F : Finset ι, ∀ t ∈ Ioo a₀ b₀, t ≠ t₀ →
      ∑ k ∈ F, (lam k * y k t) ^ 2 ≤ (ε ^ 2)⁻¹ * U t := fun F t ht hne => by
    refine (Finset.sum_le_sum fun k _ => hyk k t).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hUc n le_rfl F t ht hne) (by positivity)
  have hZs : ∀ t ∈ Ioo a₀ b₀, t ≠ t₀ → Summable fun k => (lam k * y k t) ^ 2 := fun t ht hne =>
    summable_of_sum_le (fun k => sq_nonneg _) fun F => hyF F t ht hne
  have hyN : ∀ F : Finset ι, ∀ t ∈ Ioo a₀ b₀, t ≠ t₀ → ∑ k ∈ F, y k t ^ 2 ≤ U t :=
    fun F t ht hne => (Finset.sum_le_sum fun k _ => by
      simp only [y]
      rw [mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (hρ k).1.le (hρ k).2.1)).trans
        (hUc n le_rfl F t ht hne)
  have hNs : ∀ t ∈ Ioo a₀ b₀, t ≠ t₀ → Summable fun k => y k t ^ 2 := fun t ht hne =>
    summable_of_sum_le (fun k => sq_nonneg _) fun F => hyN F t ht hne
  have hfF : ∀ F : Finset ι, ∀ t ∈ Ioo a₀ b₀, t ≠ t₀ →
      ∑ k ∈ F, f k t ^ 2 ≤ 1 / 4 * ((n + 1) ^ 2 * U t + Z t) +
        2 * (V t + J t * (1 + Real.sqrt (N t)) * Real.sqrt (Z t) + A * ε ^ 2 * Z t) :=
      fun F t ht hne => by
    have hq' := sum_smoothed_term_sq_le hsymm hek heig (hE t ht hne) hδ (hEb t ht hne) h0 h1 (x t)
      (U := U t) (Z := Z t) (fun i hi F => by simpa only [hx _ t ht hne] using hUc i hi F t ht hne)
      (fun F => ?_) F
    · have hδ2 : δ ^ 2 ≤ (1 / 16) ^ 2 := pow_le_pow_left₀ hδ hδ' 2
      have h0' : 0 ≤ ((n : ℝ) + 1) ^ 2 * U t + Z t := by
        have : 0 ≤ U t := le_trans (by simp) (hUc 0 n.zero_le ∅ t ht hne)
        exact add_nonneg (by positivity) (tsum_nonneg fun k => sq_nonneg _)
      have hg' := hVg ε h0 h1 t ht hne (N t) (Z t)
        (fun G => (hNs t ht hne).sum_le_tsum G fun k _ => sq_nonneg _)
        (fun G => (hZs t ht hne).sum_le_tsum G fun k _ => sq_nonneg _) F
      refine (Finset.sum_le_sum fun k _ => add_sq_le).trans ?_
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
      simp only [ρ] at hg' ⊢
      nlinarith [mul_le_mul_of_nonneg_right hδ2 h0']
    · refine le_of_eq_of_le (Finset.sum_congr rfl fun k _ => ?_) ((hZs t ht hne).sum_le_tsum F
        fun k _ => sq_nonneg _)
      simp only [y, ρ, hx k t ht hne, pow_succ]
      ring
  have hsJ : 72 * s * jJ ≤ 1 / 4 := by
    rw [hsd, mul_assoc, inv_mul_eq_div, ← mul_div_assoc, div_le_iff₀ (by linarith)]
    linarith
  have hηc : ContinuousOn η (uIcc a₀ b₀) := hη.continuous.continuousOn
  have hyc : ∀ k, ContinuousOn (y k) (Icc a₀ b₀) := fun k =>
    continuousOn_const.mul (continuousOn_const.mul (hc k))
  have hycu : ∀ k, ContinuousOn (y k) (uIcc a₀ b₀) := fun k => by
    rw [uIcc_of_le hab]; exact hyc k
  -- the absorbed bound
  have hI : ∀ F, ∫ t in a₀..b₀, ∑ k ∈ F, (lam k * (η t * y k t)) ^ 2 ≤
      4 * (2 * K' * ((∫ t in a₀..b₀, U t) + ∫ t in a₀..b₀, V t) +
        72 * (1 + s⁻¹ ^ 2 * max M 0) * jJ) := fun F =>
    integral_cutoff_sum_le_of_absorbed (y := y) (f := f) (A := A * ε ^ 2) (L := (ε ^ 2)⁻¹)
      (M := max M 0) hab hη ηa ηb ηle hK hyc
      (fun k => (continuousOn_const.mul (continuousOn_const.mul (hq k))).add
        (continuousOn_const.mul (continuousOn_const.mul (hg k))))
      (fun k t ht => (((hd k t ht.1 ht.2).const_mul (lam k ^ n)).const_mul (ρ k)).congr_deriv (by
        simp only [y, f]
        ring))
      hU hV hJ hV0 hAε (sq_nonneg _) hs0.le hsJ hyF hyN (fun t ht hne hJt F => ⟨by
        refine (Finset.sum_le_sum (g := fun k => (ε ^ 2)⁻¹ * (lam k ^ (n - 1) * c k t) ^ 2)
          fun k _ => ?_).trans ?_
        · simp only [y]
          cases n with
          | zero =>
            rw [mul_pow]
            exact mul_le_mul_of_nonneg_right ((pow_le_one₀ (hρ k).1.le (hρ k).2.1).trans
              ((one_le_inv₀ (by positivity)).2 (pow_le_one₀ h0.le h1))) (sq_nonneg _)
          | succ m =>
            rw [Nat.add_sub_cancel, show ρ k * (lam k ^ (m + 1) * c k t) =
              ρ k * lam k * (lam k ^ m * c k t) by ring, mul_pow]
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            rw [← one_div, le_div_iff₀ (by positivity)]
            calc (ρ k * lam k) ^ 2 * ε ^ 2 = ε ^ 2 * lam k ^ 2 * ρ k * ρ k := by ring
              _ ≤ 1 * 1 := mul_le_mul ((le_abs_self _).trans (hρ k).2.2.2) (hρ k).2.1 (hρ k).1.le
                  zero_le_one
              _ = 1 := one_mul 1
        · rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left ((hM t ht hne hJt F).trans (le_max_left _ _))
            (by positivity), by
        refine (Finset.sum_le_sum (g := fun k => s * (|lam k| * (η t * y k t) ^ 2) +
          s⁻¹ ^ 2 * (lam k ^ (n - 1) * c k t) ^ 2) fun k _ =>
          smoothed_sq_le_interpolation hs0 hs1 (hρ k).1.le (hρ k).2.1 (ηle t) _ _ n).trans ?_
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
          ((hM t ht hne hJt F).trans (le_max_left _ _)) (by positivity))⟩) hfF F
  -- the given coefficients
  have hsub : uIcc a₁ b₁ ⊆ uIcc a₀ b₀ := by
    rw [uIcc_of_le h₁, uIcc_of_le hab]; exact Icc_subset_Icc ha.le hb.le
  have hcu : ∀ k, ContinuousOn (c k) (uIcc a₀ b₀) := fun k => by rw [uIcc_of_le hab]; exact hc k
  have hAi : IntervalIntegrable (fun t => ∑ k ∈ F₀, (lam k * (η t * y k t)) ^ 2) volume a₀ b₀ :=
    (continuousOn_finsetSum F₀ fun k _ =>
      (continuousOn_const.mul (hηc.mul (hycu k))).pow 2).intervalIntegrable
  calc ∫ t in a₁..b₁, ∑ k ∈ F₀, (lam k ^ (n + 1) * c k t) ^ 2
      ≤ ∫ t in a₁..b₁, 4 * ∑ k ∈ F₀, (lam k * (η t * y k t)) ^ 2 := by
        refine intervalIntegral.integral_mono_on h₁
          ((continuousOn_finsetSum F₀ fun k _ =>
            (continuousOn_const.mul ((hcu k).mono hsub)).pow 2).intervalIntegrable)
          ((hAi.mono_set hsub).const_mul 4) fun t ht => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun k hk => ?_
        have hρ2 : 1 / 2 ≤ ρ k := by
          have hk' : |ε * lam k| ≤ 1 := by
            rw [abs_mul, abs_of_pos h0, hεd, inv_mul_le_iff₀ (by linarith), mul_one]
            linarith [hA, Finset.single_le_sum (f := fun k => |lam k|)
              (fun k _ => abs_nonneg (lam k)) hk]
          simp only [ρ]
          rw [one_div, inv_le_inv₀ two_pos (by positivity)]
          nlinarith [sq_le_sq.2 (show |ε * lam k| ≤ |(1 : ℝ)| by rwa [abs_one])]
        rw [η1 t ht, one_mul]
        simp only [y, pow_succ, show lam k * (ρ k * (lam k ^ n * c k t)) =
          ρ k * (lam k ^ n * lam k * c k t) by ring, mul_pow (ρ k)]
        nlinarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hρ2 2)
          (sq_nonneg (lam k ^ n * lam k * c k t))]
    _ ≤ 4 * ∫ t in a₀..b₀, ∑ k ∈ F₀, (lam k * (η t * y k t)) ^ 2 := by
        rw [intervalIntegral.integral_const_mul]
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        exact intervalIntegral.integral_mono_interval ha.le h₁ hb.le
          (ae_of_all _ fun t => Finset.sum_nonneg fun k _ => sq_nonneg _) hAi
    _ ≤ _ := mul_le_mul_of_nonneg_left (hI F₀) (by norm_num)

end FarTopology.InstantonClosed
