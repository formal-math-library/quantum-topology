/-
The interior bound across a time with dominated coefficients, and increments of a right hand side
given on the two sides.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.CrossingRegularity

/-!
# Crossing solutions in every order

In each order of the scale of a diagonal operator a solution that is continuous across a time in
every coefficient obeys the interior bound as soon as the squares of the coefficients and of the
right hand side are dominated by integrable functions: no vector in that order is needed.  In the
order zero the solution is then Hölder of order one half, so a right hand side that is Lipschitz
in the solution on each side, and continuous across in the coefficients, has increments bounded
by those of the solution.

## Main results

* `FarTopology.InstantonClosed.exists_energy_bound_of_dominated`: the bound in one order.
* `FarTopology.InstantonClosed.IsCrossingSolution.exists_increment_rhs_bound`: the increments.
* `FarTopology.InstantonClosed.intervalIntegral_le_of_le_add`: Grönwall's inequality for an
  integral.
-/

open Set MeasureTheory Filter Function
open scoped Topology RealInnerProductSpace

noncomputable section

namespace FarTopology.InstantonClosed

/-- **The interior bound with dominated coefficients.** -/
theorem exists_energy_bound_of_dominated {ι : Type*} (lam : ι → ℝ) {c g : ι → ℝ → ℝ} {U G : ℝ → ℝ}
    {a₀ a₁ b₁ b₀ t₀ : ℝ} (ha : a₀ < a₁) (h₁ : a₁ ≤ b₁) (hb : b₁ < b₀)
    (hc : ∀ k, ContinuousOn (c k) (Icc a₀ b₀))
    (hd : ∀ k, ∀ t ∈ Ioo a₀ b₀, t ≠ t₀ → HasDerivAt (c k) (lam k * c k t + g k t) t)
    (hg : ∀ k, ContinuousOn (g k) (Ioo a₀ b₀ \ {t₀}))
    (hU : IntervalIntegrable U volume a₀ b₀) (hG : IntervalIntegrable G volume a₀ b₀)
    (hUc : ∀ F : Finset ι, ∀ t ∈ Ioo a₀ b₀, t ≠ t₀ → ∑ k ∈ F, c k t ^ 2 ≤ U t)
    (hGg : ∀ F : Finset ι, ∀ t ∈ Ioo a₀ b₀, t ≠ t₀ → ∑ k ∈ F, g k t ^ 2 ≤ G t) :
    ∃ C, ∀ F : Finset ι,
      (∀ k, IntervalIntegrable (fun t => (lam k * c k t + g k t) ^ 2 + (lam k * c k t) ^ 2)
        volume a₁ b₁) ∧
      ∫ t in a₁..b₁, ∑ k ∈ F, ((lam k * c k t + g k t) ^ 2 + (lam k * c k t) ^ 2) ≤ C := by
  obtain ⟨C, hC, hbd⟩ := exists_interior_sq_bound ha h₁ hb
  have h00 : a₀ ≤ b₀ := by linarith
  have hnull := sdiff_null_ae_eq_self (μ := volume) (s := Ioo a₀ b₀) (measure_singleton t₀)
  have hg2 : ∀ k, IntervalIntegrable (fun t => g k t ^ 2) volume a₀ b₀ := fun k => by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le h00] at hG ⊢
    rw [IntegrableOn, ← Measure.restrict_congr_set hnull] at hG ⊢
    refine hG.mono' (((hg k).pow 2).aestronglyMeasurable
      (measurableSet_Ioo.diff (measurableSet_singleton _))) ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.diff (measurableSet_singleton t₀))]
      with t ht
    simpa using hGg {k} t ht.1 ht.2
  have hmode := fun k => hbd (lam k) (c k) (g k) {t₀} (countable_singleton _) (hc k)
    (fun t ht => hd k t ht.1 ht.2) (hg k) (hg2 k)
  have hsub : uIcc a₁ b₁ ⊆ uIcc a₀ b₀ := by
    rw [uIcc_of_le h₁, uIcc_of_le h00]; exact Icc_subset_Icc ha.le hb.le
  refine ⟨C * ((∫ t in a₀..b₀, G t) + ∫ t in a₀..b₀, U t), fun F =>
    ⟨fun k => (hmode k).1.mono_set hsub, ?_⟩⟩
  have hsq : ∀ k, IntervalIntegrable (fun t => g k t ^ 2 + c k t ^ 2) volume a₀ b₀ := fun k =>
    (hg2 k).add (((hc k).pow 2).intervalIntegrable_of_Icc h00)
  rw [intervalIntegral.integral_finsetSum fun k _ => (hmode k).1.mono_set hsub,
    ← intervalIntegral.integral_add hG hU]
  refine (Finset.sum_le_sum fun k _ => (hmode k).2).trans ?_
  rw [← Finset.mul_sum, ← intervalIntegral.integral_finsetSum fun k _ => hsq k]
  refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_ae_restrict h00
    ((IntervalIntegrable.sum F fun k _ => hsq k).congr fun t _ => by simp) (hG.add hU) ?_) hC
  have hae : (Ioo a₀ b₀ \ {t₀} : Set ℝ) =ᵐ[volume] Icc a₀ b₀ := hnull.trans Ioo_ae_eq_Icc
  rw [← Measure.restrict_congr_set hae]
  filter_upwards [ae_restrict_mem (measurableSet_Ioo.diff (measurableSet_singleton t₀))] with t ht
  rw [Finset.sum_add_distrib]
  exact add_le_add (hGg F t ht.1 ht.2) (hUc F t ht.1 ht.2)

/-- **Grönwall's inequality for an integral**: a continuous `f ≥ 0` bounded by `p + L ∫ f` has an
integral bounded by that of `p`. -/
theorem intervalIntegral_le_of_le_add {f p : ℝ → ℝ} {s t L : ℝ} (hst : s ≤ t) (hL : 0 ≤ L)
    (hf : ContinuousOn f (Icc s t)) (hp : IntervalIntegrable p volume s t)
    (hp0 : ∀ x ∈ Ioo s t, 0 ≤ p x)
    (h : ∀ x ∈ Ioo s t, f x ≤ p x + L * ∫ y in s..x, f y) :
    ∫ y in s..t, f y ≤ Real.exp (L * (t - s)) * ∫ y in s..t, p y := by
  set E : ℝ → ℝ := fun x => Real.exp (-(L * (x - s)))
  set Q : ℝ → ℝ := fun x => ∫ y in s..x, f y
  have hE : ∀ x, HasDerivAt E (-L * E x) x := fun x =>
    ((((hasDerivAt_id' x).sub_const s).const_mul L).fun_neg.exp).congr_deriv (by simp only [E]; ring)
  have hEc : Continuous E := by fun_prop
  have hfu : ContinuousOn f (uIcc s t) := by rwa [uIcc_of_le hst]
  have hQc : ContinuousOn Q (Icc s t) := by
    have := intervalIntegral.continuousOn_primitive_interval' (μ := volume) hfu.intervalIntegrable left_mem_uIcc
    rwa [uIcc_of_le hst] at this
  have hQ : ∀ x ∈ Ioo s t, HasDerivAt Q (f x) x := fun x hx =>
    intervalIntegral.integral_hasDerivAt_right
      ((hf.mono (Icc_subset_Icc le_rfl hx.2.le)).intervalIntegrable_of_Icc hx.1.le)
      ((hf.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo _ hx)
      (hf.continuousAt (Icc_mem_nhds hx.1 hx.2))
  have hd : IntervalIntegrable (fun x => E x * (f x - L * Q x)) volume s t :=
    (hEc.continuousOn.mul (hf.sub (continuousOn_const.mul hQc))).intervalIntegrable_of_Icc hst
  have hEQ : E t * Q t = ∫ x in s..t, E x * (f x - L * Q x) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hst (f := fun x => E x * Q x)
      (hEc.continuousOn.mul hQc)
      (fun x hx => ((hE x).fun_mul (hQ x hx)).congr_deriv (by ring)) hd]
    simp [Q]
  have hle : E t * Q t ≤ ∫ x in s..t, p x := by
    rw [hEQ]
    refine intervalIntegral.integral_mono_on_of_le_Ioo hst hd hp fun x hx => ?_
    calc E x * (f x - L * Q x) ≤ E x * p x :=
          mul_le_mul_of_nonneg_left (by linarith [h x hx]) (Real.exp_pos _).le
      _ ≤ p x := mul_le_of_le_one_left (hp0 x hx) (Real.exp_le_one_iff.2
          (neg_nonpos.2 (mul_nonneg hL (by linarith [hx.1]))))
  calc Q t = Real.exp (L * (t - s)) * (E t * Q t) := by
        rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le

namespace IsCrossingSolution

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {b : HilbertBasis ι ℝ H} {lam : ι → ℝ} {u g : ℝ → H} {a c t₀ : ℝ}

/-- A bound of all finite partial sums of squared coefficients bounds the norm. -/
theorem norm_sq_le_of_sum (x : H) {C : ℝ} (h : ∀ F : Finset ι, ∑ k ∈ F, ⟪b k, x⟫ ^ 2 ≤ C) :
    ‖x‖ ^ 2 ≤ C := by
  have hs := b.hasSum_inner_mul_inner x x
  simp only [real_inner_comm (b _) x, ← sq, real_inner_self_eq_norm_sq] at hs
  exact le_of_tendsto hs (Eventually.of_forall h)

variable (hs : IsCrossingSolution b lam u g a c t₀)

include hs in
/-- The path is Hölder of order one half off the time. -/
theorem exists_holder {a₁ b₁ : ℝ} (ha : a < a₁) (h₁ : a₁ ≤ b₁) (hb : b₁ < c) :
    ∃ C, 0 ≤ C ∧ ∀ s ∈ Icc a₁ b₁, ∀ t ∈ Icc a₁ b₁, ‖u t - u s‖ ^ 2 ≤ C * |t - s| := by
  obtain ⟨C, hC⟩ := hs.exists_energy_bound ha h₁ hb
  have hC0 : 0 ≤ C := le_trans (by simp) (hC ∅).2
  refine ⟨C, hC0, ?_⟩
  suffices hwlog : ∀ s ∈ Icc a₁ b₁, ∀ t ∈ Icc a₁ b₁, s ≤ t → ‖u t - u s‖ ^ 2 ≤ C * (t - s) by
    intro s hs' t ht
    rcases le_total s t with h | h
    · rw [abs_of_nonneg (sub_nonneg.2 h)]; exact hwlog s hs' t ht h
    · rw [abs_of_nonpos (sub_nonpos.2 h), neg_sub, norm_sub_rev]; exact hwlog t ht s hs' h
  intro s hs' t ht hst
  refine norm_sq_le_of_sum (b := b) _ fun F => ?_
  have hI : Icc a₁ b₁ ⊆ Ioo a c := fun x hx => ⟨ha.trans_le hx.1, hx.2.trans_lt hb⟩
  have hst' : uIcc s t ⊆ uIcc a₁ b₁ := by
    rw [uIcc_of_le hst, uIcc_of_le h₁]; exact Icc_subset_Icc hs'.1 ht.2
  set e : ι → ℝ → ℝ := fun k x =>
    (lam k * ⟪b k, u x⟫ + ⟪b k, g x⟫) ^ 2 + (lam k * ⟪b k, u x⟫) ^ 2
  have hei : ∀ k, IntervalIntegrable (e k) volume a₁ b₁ := (hC ∅).1
  have htot : ∫ x in s..t, ∑ k ∈ F, e k x ≤ C := by
    refine le_trans ?_ (hC F).2
    exact intervalIntegral.integral_mono_interval hs'.1 hst ht.2
      (ae_of_all _ fun x => Finset.sum_nonneg fun k _ => by positivity)
      ((IntervalIntegrable.sum F fun k _ => hei k).congr fun x _ => by simp [e])
  calc ∑ k ∈ F, ⟪b k, u t - u s⟫ ^ 2 ≤ ∑ k ∈ F, (t - s) * ∫ x in s..t, e k x := by
        refine Finset.sum_le_sum fun k _ => ?_
        have hlin : ContinuousOn (fun x => lam k * ⟪b k, u x⟫) (uIcc s t) := by
          rw [uIcc_of_le hst]
          exact (continuousOn_const.mul (hs.continuousOn_coeff k)).mono
            ((Icc_subset_Icc hs'.1 ht.2).trans hI)
        have hgi : IntervalIntegrable (fun x => ⟪b k, g x⟫) volume s t :=
          intervalIntegrable_of_sq (countable_singleton t₀) hst
            (((innerSL ℝ (b k)).continuous.comp_continuousOn hs.continuousOn_rhs).mono fun x hx =>
              ⟨hI ⟨hs'.1.trans hx.1.1.le, hx.1.2.le.trans ht.2⟩, hx.2⟩)
            ((hs.intervalIntegrable_coeff_sq k ha h₁ hb).mono_set hst')
        have hp : IntervalIntegrable (fun x => lam k * ⟪b k, u x⟫ + ⟪b k, g x⟫) volume s t :=
          hlin.intervalIntegrable.add hgi
        have hp2 : IntervalIntegrable (fun x => (lam k * ⟪b k, u x⟫ + ⟪b k, g x⟫) ^ 2)
            volume s t :=
          (((hei k).mono_set hst').sub (hlin.pow 2).intervalIntegrable).congr fun x _ => by
            simp [e]
        rw [inner_sub_right, ← integral_eq_of_hasDerivAt_off_countable_of_le
          (fun x => ⟪b k, u x⟫) _ hst (countable_singleton t₀)
          ((hs.continuousOn_coeff k).mono ((Icc_subset_Icc hs'.1 ht.2).trans hI))
          (fun x hx => hs.hasDerivAt_coeff k x
            (hI ⟨hs'.1.trans hx.1.1.le, hx.1.2.le.trans ht.2⟩) hx.2) hp]
        refine (sq_intervalIntegral_le hst hp hp2).trans
          (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.2 hst))
        exact intervalIntegral.integral_mono_on hst hp2 ((hei k).mono_set hst') fun x _ =>
          le_add_of_nonneg_right (sq_nonneg _)
    _ ≤ C * (t - s) := by
        rw [← Finset.mul_sum, mul_comm C,
          ← intervalIntegral.integral_finsetSum fun k _ => (hei k).mono_set hst']
        exact mul_le_mul_of_nonneg_left htot (sub_nonneg.2 hst)

include hs in
/-- **The increments of a right hand side given on the two sides.**  If on each side it is
Lipschitz in the time and the path and its coefficients are continuous across the time, its
increments are bounded by those of the path. -/
theorem exists_increment_rhs_bound {a₁ b₁ L : ℝ} (ha : a < a₁) (hat : a₁ < t₀) (htb : t₀ < b₁)
    (hb : b₁ < c)
    (hside : ∀ s ∈ Ioo a c, ∀ t ∈ Ioo a c, 0 < (s - t₀) * (t - t₀) →
      ‖g t - g s‖ ≤ L * (|t - s| + ‖u t - u s‖))
    (hmode : ∀ k, ∃ l, Tendsto (fun t => ⟪b k, g t⟫) (𝓝[≠] t₀) (𝓝 l)) :
    ∃ C M δ, 0 < δ ∧ ∀ h, |h| < δ → ∫ t in a₁..b₁, ‖g (t + h) - g t‖ ^ 2 ≤
      C * (∫ t in a₁..b₁, ‖u (t + h) - u t‖ ^ 2) + M * h ^ 2 := by
  set a₀ := (a + a₁) / 2 with ha₀
  set b₀ := (b₁ + c) / 2 with hb₀
  have hA : a < a₀ ∧ a₀ < a₁ := ⟨by linarith, by linarith⟩
  have hB : b₁ < b₀ ∧ b₀ < c := ⟨by linarith, by linarith⟩
  obtain ⟨K, hK, hhol⟩ := hs.exists_holder hA.1 (by linarith : a₀ ≤ b₀) hB.2
  set R := |L| * (√(b₀ - a₀) + √K)
  have hIoo : Icc a₀ b₀ ⊆ Ioo a c := fun x hx => ⟨hA.1.trans_le hx.1, hx.2.trans_lt hB.2⟩
  -- on one side the right hand side is Hölder of order one half
  have hsideh : ∀ s ∈ Icc a₀ b₀, ∀ t ∈ Icc a₀ b₀, 0 < (s - t₀) * (t - t₀) →
      ‖g t - g s‖ ≤ R * √|t - s| := fun s hs' t ht hp => by
    refine (hside s (hIoo hs') t (hIoo ht) hp).trans
      ((mul_le_mul_of_nonneg_right (le_abs_self L) (by positivity)).trans ?_)
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg L)
    rw [add_mul, ← Real.sqrt_mul (by linarith [hs'.1, hs'.2]), ← Real.sqrt_mul hK]
    refine add_le_add (Real.le_sqrt_of_sq_le ?_) (Real.le_sqrt_of_sq_le (hhol s hs' t ht))
    rw [sq]
    exact mul_le_mul_of_nonneg_right (abs_le.2 ⟨by linarith [ht.1, hs'.2],
      by linarith [ht.2, hs'.1]⟩) (abs_nonneg _)
  -- so it is across the time
  have hcross : ∀ s ∈ Ico a₀ t₀, ∀ t ∈ Ioc t₀ b₀, ‖g t - g s‖ ≤ 2 * R * √(t - s) := by
    intro s hs' t ht
    have hR : 0 ≤ 2 * R * √(t - s) := by positivity
    refine le_of_pow_le_pow_left₀ two_ne_zero hR (norm_sq_le_of_sum (b := b) _ fun F => ?_)
    set x := g t - g s with hx
    set z := ∑ k ∈ F, ⟪b k, x⟫ • b k with hz
    set S := ∑ k ∈ F, ⟪b k, x⟫ ^ 2
    have hzy : ∀ y, ⟪z, y⟫ = ∑ k ∈ F, ⟪b k, x⟫ * ⟪b k, y⟫ := fun y => by
      simp [hz, sum_inner, real_inner_smul_left]
    have hzn : ‖z‖ ^ 2 = S := by
      rw [← real_inner_self_eq_norm_sq, hzy]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [hz, inner_sum, sq]
      congr 1
      classical
      simp [real_inner_smul_right, orthonormal_iff_ite.1 b.orthonormal, hk]
    choose l hl using hmode
    set D : ℝ → ℝ → ℝ := fun p q => ⟪z, (g t - g q) + (g p - g s)⟫
    have hlim : Tendsto (fun p : ℝ × ℝ => D p.1 p.2) (𝓝[<] t₀ ×ˢ 𝓝[>] t₀) (𝓝 S) := by
      have h1 : Tendsto (fun p : ℝ × ℝ => ∑ k ∈ F, ⟪b k, x⟫ * (⟪b k, x⟫ +
          (⟪b k, g p.1⟫ - ⟪b k, g p.2⟫))) (𝓝[<] t₀ ×ˢ 𝓝[>] t₀)
          (𝓝 (∑ k ∈ F, ⟪b k, x⟫ * (⟪b k, x⟫ + (l k - l k)))) :=
        tendsto_finsetSum F fun k _ => (((((hl k).mono_left
          (nhdsWithin_mono _ fun y (hy : y < t₀) => hy.ne)).comp tendsto_fst).sub
          (((hl k).mono_left (nhdsWithin_mono _ fun y (hy : t₀ < y) => hy.ne')).comp
            tendsto_snd)).const_add _).const_mul _
      simp only [sub_self, add_zero, ← sq] at h1
      refine h1.congr fun p => ?_
      simp only [D, hx, hzy, inner_add_right, inner_sub_right]
      exact Finset.sum_congr rfl fun k _ => by ring
    have hev : ∀ᶠ p : ℝ × ℝ in 𝓝[<] t₀ ×ˢ 𝓝[>] t₀, D p.1 p.2 ≤ ‖z‖ * (2 * R * √(t - s)) := by
      filter_upwards [prod_mem_prod (Ioo_mem_nhdsLT (show max s a₁ < t₀ from max_lt hs'.2 hat))
        (Ioo_mem_nhdsGT (show t₀ < t from ht.1))] with p hp
      refine (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg z))
      have hp1 : max s a₁ < p.1 := hp.1.1
      have hp1' := max_lt_iff.1 hp1
      have h1 := hsideh p.2 ⟨by linarith [hp.2.1, hA.2], hp.2.2.le.trans ht.2⟩ t
        ⟨by linarith [ht.1, hA.2], ht.2⟩ (mul_pos (sub_pos.2 hp.2.1) (sub_pos.2 ht.1))
      have h2 := hsideh s ⟨hs'.1, by linarith [hs'.2, hB.1]⟩ p.1
        ⟨by linarith [hp1'.2, hA.2], by linarith [hp.1.2, hB.1]⟩
        (mul_pos_of_neg_of_neg (sub_neg.2 hs'.2) (sub_neg.2 hp.1.2))
      have hR0 : 0 ≤ R := by positivity
      refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
      have e1 : √|t - p.2| ≤ √(t - s) := Real.sqrt_le_sqrt (by
        rw [abs_of_nonneg (sub_nonneg.2 hp.2.2.le)]; linarith [hp.2.1, hs'.2])
      have e2 : √|p.1 - s| ≤ √(t - s) := Real.sqrt_le_sqrt (by
        rw [abs_of_nonneg (by linarith [hp1'.1])]; linarith [hp.1.2, ht.1])
      nlinarith [mul_le_mul_of_nonneg_left e1 hR0, mul_le_mul_of_nonneg_left e2 hR0]
    have hle : S ≤ ‖z‖ * (2 * R * √(t - s)) := le_of_tendsto hlim hev
    nlinarith [norm_nonneg z, sq_nonneg (‖z‖ - 2 * R * √(t - s))]
  -- the increments
  have h11 : a₁ ≤ b₁ := by linarith
  refine ⟨2 * L ^ 2, 2 * L ^ 2 * (b₁ - a₁) + 8 * R ^ 2, min (a₁ - a₀) (b₀ - b₁),
    lt_min (by linarith) (by linarith), fun h hh => ?_⟩
  have hh' := lt_min_iff.1 hh
  have hmem : ∀ t ∈ Icc a₁ b₁, t ∈ Icc a₀ b₀ ∧ t + h ∈ Icc a₀ b₀ := fun t ht =>
    ⟨⟨by linarith [ht.1, hA.2], by linarith [ht.2, hB.1]⟩,
      ⟨by linarith [ht.1, neg_abs_le h, hh'.1], by linarith [ht.2, le_abs_self h, hh'.2]⟩⟩
  have hg2 := intervalIntegrable_norm_sub_sq hs.continuousOn_rhs hs.integrable_rhs ha h11 hb
    fun t ht => hIoo (hmem t ht).2
  have hu2 := intervalIntegrable_norm_sub_sq hs.continuousOn hs.integrable ha h11 hb
    fun t ht => hIoo (hmem t ht).2
  set I := Icc (t₀ - |h|) (t₀ + |h|)
  set χ : ℝ → ℝ := I.indicator fun _ => 4 * R ^ 2 * |h|
  have hχ : Integrable χ :=
    (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (by simp))
  have hpt : ∀ t ∈ Icc a₁ b₁, t ≠ t₀ ∧ t + h ≠ t₀ → ‖g (t + h) - g t‖ ^ 2 ≤
      2 * L ^ 2 * ‖u (t + h) - u t‖ ^ 2 + 2 * L ^ 2 * h ^ 2 + χ t := by
    intro t ht hne
    have hχ0 : 0 ≤ χ t := indicator_nonneg (fun _ _ => by positivity) t
    rcases lt_or_gt_of_ne (mul_ne_zero (sub_ne_zero.2 hne.1) (sub_ne_zero.2 hne.2)) with hp | hp
    · -- across the time
      have hcase : (t < t₀ ∧ t₀ < t + h) ∨ (t + h < t₀ ∧ t₀ < t) := by
        rcases mul_neg_iff.1 hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact .inr ⟨sub_neg.1 h2, sub_pos.1 h1⟩
        · exact .inl ⟨sub_neg.1 h1, sub_pos.1 h2⟩
      have hχt : χ t = 4 * R ^ 2 * |h| := indicator_of_mem (show t ∈ I from by
        rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          exact ⟨by linarith [le_abs_self h, neg_abs_le h], by
            linarith [le_abs_self h, neg_abs_le h]⟩) _
      have hb' : ‖g (t + h) - g t‖ ≤ 2 * R * √|h| := by
        rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have := hcross t ⟨(hmem t ht).1.1, h1⟩ (t + h) ⟨h2, (hmem t ht).2.2⟩
          rw [abs_of_pos (show 0 < h by linarith)]
          rwa [add_sub_cancel_left] at this
        · have := hcross (t + h) ⟨(hmem t ht).2.1, h1⟩ t ⟨h2, (hmem t ht).1.2⟩
          rw [abs_of_neg (show h < 0 by linarith), norm_sub_rev]
          rwa [sub_add_cancel_left] at this
      have := pow_le_pow_left₀ (norm_nonneg _) hb' 2
      rw [mul_pow, Real.sq_sqrt (abs_nonneg h)] at this
      nlinarith [sq_nonneg (L * ‖u (t + h) - u t‖), sq_nonneg (L * h)]
    · have h1 := pow_le_pow_left₀ (norm_nonneg _)
        (hside t (hIoo (hmem t ht).1) (t + h) (hIoo (hmem t ht).2) hp) 2
      rw [add_sub_cancel_left] at h1
      nlinarith [sq_nonneg (L * (|h| - ‖u (t + h) - u t‖)), sq_abs h]
  calc ∫ t in a₁..b₁, ‖g (t + h) - g t‖ ^ 2
      ≤ ∫ t in a₁..b₁, (2 * L ^ 2 * ‖u (t + h) - u t‖ ^ 2 + 2 * L ^ 2 * h ^ 2 + χ t) := by
        refine intervalIntegral.integral_mono_ae_restrict h11 hg2
          (((hu2.const_mul _).add intervalIntegrable_const).add hχ.intervalIntegrable) ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc,
          ae_restrict_of_ae (Measure.ae_ne volume t₀),
          ae_restrict_of_ae (Measure.ae_ne volume (t₀ - h))] with t ht h1 h2
        exact hpt t ht ⟨h1, fun e => h2 (eq_sub_of_add_eq e)⟩
    _ = 2 * L ^ 2 * (∫ t in a₁..b₁, ‖u (t + h) - u t‖ ^ 2) + 2 * L ^ 2 * h ^ 2 * (b₁ - a₁) +
          ∫ t in a₁..b₁, χ t := by
        rw [intervalIntegral.integral_add ((hu2.const_mul _).add intervalIntegrable_const)
          hχ.intervalIntegrable, intervalIntegral.integral_add (hu2.const_mul _)
          intervalIntegrable_const, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const, smul_eq_mul]
        ring
    _ ≤ _ := by
        have hχi : ∫ t in a₁..b₁, χ t ≤ ∫ t, χ t := by
          rw [intervalIntegral.integral_of_le h11]
          exact setIntegral_le_integral hχ (ae_of_all _ fun t =>
            indicator_nonneg (fun _ _ => by positivity) t)
        have hχI : ∫ t, χ t = 8 * R ^ 2 * h ^ 2 := by
          rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul]
          simp [Real.volume_real_Icc]
          rw [← sq_abs h]
          ring
        linarith

end IsCrossingSolution

end FarTopology.InstantonClosed
