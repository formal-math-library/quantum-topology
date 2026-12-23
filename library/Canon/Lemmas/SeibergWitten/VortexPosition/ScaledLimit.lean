/-
Sections near a simple sheet, in lengths in which the vortices have size one.
-/
import Canon.Lemmas.SeibergWitten.PlaneVortex.Uniqueness
import Canon.Lemmas.SeibergWitten.VortexLine.Profile
import Canon.Lemmas.SeibergWitten.VortexPosition.FibreMoment
import Canon.Lemmas.SeibergWitten.VortexPosition.Moments
import Canon.Lemmas.SeibergWitten.VortexPosition.Pullback
import Canon.Lemmas.SeibergWitten.VortexPosition.Scaled

/-!
# Sections near a simple sheet

Solutions near a simple sheet of a curve tend in lengths `ρ⁻¹` to pullbacks of a vortex. The moments
of the zeros show that this vortex is radial, and that its zero is the first moment. Hence the zeros
of the section in each fibre tend to the first moment faster than `ρ⁻¹`.

## Main results

* `SeibergWitten.VortexPosition.exists_subseq_tendsto_profile`: the length of the section.
* `SeibergWitten.VortexPosition.eventually_norm_sub_zeroMoment_le`: **the zeros.**
-/

open Complex EmbeddedContact Filter MeasureTheory Metric Polynomial Set
open SeibergWitten.PlaneVortex SeibergWitten.VortexLine
open scoped ContDiff Topology

noncomputable section

namespace SeibergWitten.VortexPosition

/-- The vector over the unit vector of the second factor and the lengths of the vectors over the
others. -/
theorem exists_map_eq_zero_one {K : ℝ} {L : ℂ × ℂ →L[ℝ] ℂ × ℂ}
    (hL : ∀ x, ‖x‖ ≤ K * ‖L x‖ ∧ ‖L x‖ ≤ K * ‖x‖) {M : ℂ × ℂ →L[ℂ] ℂ × ℂ} (hM0 : (M (1, 0)).2 = 0)
    (hM : ∀ x, ∃ y, L y = M x ∧ ‖y.1‖ ^ 2 + ‖y.2‖ ^ 2 = ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2) :
    ∃ v : ℂ × ℂ, M v = (0, 1) ∧ ‖v‖ ≤ 2 * K ∧ 1 ≤ K * ‖v.2‖ ∧ ∀ z,
      IsLeast {t | ∃ x : ℂ × ℂ, (L x).2 = z ∧ t = ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2} (‖z * v.2‖ ^ 2) := by
  have h1 (x : ℂ × ℂ) : ‖x‖ ^ 2 ≤ ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2 := by
    rcases max_choice ‖x.1‖ ‖x.2‖ with h | h <;> rw [Prod.norm_def, h] <;>
      linarith [sq_nonneg ‖x.1‖, sq_nonneg ‖x.2‖]
  have hinj (x : ℂ × ℂ) (hx : M x = 0) : x = 0 := by
    obtain ⟨y, hy, hyx⟩ := hM x
    have h2 := (hL y).1
    rw [hy, hx, norm_zero, mul_zero] at h2
    have h3 : y = 0 := norm_le_zero_iff.1 h2
    have h4 := h1 x
    rw [← hyx, h3] at h4
    simpa using h4
  set l := (M (1, 0)).1
  set m := (M (0, 1)).1
  set c := (M (0, 1)).2
  have hMx (x : ℂ × ℂ) : M x = (l * x.1 + m * x.2, c * x.2) := by
    have h2 : x = x.1 • ((1 : ℂ), (0 : ℂ)) + x.2 • ((0 : ℂ), (1 : ℂ)) := by ext <;> simp
    conv_lhs => rw [h2, map_add, map_smul, map_smul]
    ext
    · simp [l, m, mul_comm]
    · simp [c, hM0, mul_comm]
  have hl : l ≠ 0 := fun h2 => by
    have := hinj (1, 0) (by rw [hMx, h2]; simp)
    simp at this
  have hc : c ≠ 0 := fun h2 => by
    have := hinj (-m / l, 1) (by rw [hMx, h2]; simp; field_simp; ring)
    simp at this
  have hsurj (y : ℂ × ℂ) : ∃ x, M x = y := ⟨((y.1 - m * y.2 / c) / l, y.2 / c), by
    rw [hMx]
    ext
    · simp
      field_simp
      ring
    · simp
      field_simp⟩
  have hK : 0 ≤ K := by
    have h2 := (hL (1, 0)).1.trans' (norm_nonneg _)
    have h3 := (hL (1, 0)).2.trans' (norm_nonneg _)
    simpa using h3
  obtain ⟨v, hv⟩ := hsurj (0, 1)
  have hv2 : v.2 = c⁻¹ := by
    have h2 := congrArg Prod.snd ((hMx v).symm.trans hv)
    exact eq_inv_of_mul_eq_one_right h2
  refine ⟨v, hv, ?_, ?_, fun z => ⟨?_, ?_⟩⟩
  · obtain ⟨y, hy, hyx⟩ := hM v
    have h2 := (hL y).1
    rw [hy, hv] at h2
    have h3 : ‖y‖ ≤ K := by simpa using h2
    have h4 := h1 v
    have h5 := _root_.norm_fst_le y
    have h6 := _root_.norm_snd_le y
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    nlinarith [norm_nonneg y.1, norm_nonneg y.2]
  · obtain ⟨y, hy, hyx⟩ := hM (0, 1)
    have h2 := (hL y).2
    have h3 : ‖y‖ ≤ 1 := by
      have := h1 y
      rw [hyx] at this
      simp at this
      nlinarith [norm_nonneg y]
    have h4 : ‖c‖ ≤ K := by
      have h5 : ‖c‖ ≤ ‖L y‖ := hy ▸ _root_.norm_snd_le (M (0, 1))
      nlinarith
    rw [hv2, norm_inv, ← div_eq_mul_inv, le_div_iff₀ (norm_pos_iff.2 hc), one_mul]
    exact h4
  · obtain ⟨y, hy, hyx⟩ := hM (0, z * v.2)
    refine ⟨y, ?_, by simpa using hyx.symm⟩
    rw [hy, hMx, hv2]
    field_simp
  · rintro t ⟨y, hy, rfl⟩
    obtain ⟨x, hx⟩ := hsurj (L y)
    obtain ⟨y', hy', hyx⟩ := hM x
    have h2 : y' = y := by
      have h3 := (hL (y' - y)).1
      rw [map_sub, hy', hx, sub_self, norm_zero, mul_zero] at h3
      exact sub_eq_zero.1 (norm_le_zero_iff.1 h3)
    rw [← h2, hyx]
    have h3 : z * v.2 = x.2 := by
      rw [← hy, ← hx, hMx, hv2]
      field_simp
    rw [h3]
    linarith [sq_nonneg ‖x.1‖]

/-- The bounds may be weakened. -/
theorem IsNearPullback.of_le {κ K K' δ R : ℝ} {w : ℂ × ℂ → ℂ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ}
    (h : IsNearPullback κ K δ R w A) (hR : 0 < R) (hK : K ≤ K') : IsNearPullback κ K' δ R w A := by
  have hK0 : 0 ≤ K := by
    simpa using (norm_nonneg _).trans (h.norm_covariantDeriv_le 0 (mem_ball_self hR) (1, 0))
  refine { h with
    norm_covariantDeriv_le p hp x := (h.norm_covariantDeriv_le p hp x).trans (by gcongr)
    one_sub_le p hp := (h.one_sub_le p hp).trans ?_ }
  rcases hK0.eq_or_lt with rfl | hK0
  · rw [zero_mul]
    gcongr
    positivity
  · have := hK0.trans_le hK
    gcongr

section Sheet

variable {K κ : ℝ} {J : ℕ → ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {L : ℕ → ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ}
  {ρ δ : ℕ → ℝ} {w : ℕ → ℂ × ℂ → ℂ} {A : ℕ → ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} (hκ : 0 < κ)
  (hρ : Tendsto ρ atTop atTop) (hJ : ∀ n, IsAlongAxis (J n) K)
  (hL : ∀ n ζ x, ‖ζ‖ < 2 → L n (ζ, 0) (I • x) = I • L n (ζ, 0) x)
  (h : ∀ n, IsNearAxis (J n) K (2 * κ * ρ n ^ 2) (δ n) (w n) (A n))
  (ht : ∀ n, HasVortexTrace (L n) K (2 * κ * ρ n ^ 2) (ball 0 2) (w n) (A n))
  (hδ : Tendsto δ atTop (𝓝 0)) (hδρ : ∀ n, 1 ≤ K * δ n * ρ n)

include hκ hρ hJ hL h ht hδ hδρ

/-- **Over the points** `ζ n` the length of the section near its zeros tends to that of the radial
vortex, for a subsequence. -/
theorem exists_subseq_tendsto_profile {f : ℂ → ℝ} (hf : IsProfile κ f) {s : ℝ} (hs : s < 1)
    {ζ : ℕ → ℂ} (hζ : ∀ n, ‖ζ n‖ ≤ s) : ∃ (m : ℕ → ℕ) (b : ℕ → ℂ) (c : ℂ), StrictMono m ∧ c ≠ 0 ∧
      Tendsto b atTop (𝓝 c) ∧ (∀ n z, IsLeast {t | ∃ x : ℂ × ℂ, (L (m n) (ζ (m n), 0) x).2 = z ∧
        t = ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2} (‖z / b n‖ ^ 2)) ∧
      ∀ B, TendstoUniformlyOn (fun n y => ‖w (m n) (ζ (m n),
        zeroMoment (w (m n)) (A (m n)) (ζ (m n)) + y / ρ (m n))‖)
          (fun y => ‖profileSection f (y / c)‖) atTop (closedBall 0 B) := by
  obtain ⟨K', δ', R, M, hδ', hR, hM, hpull⟩ :=
    exists_isNearPullback hκ hρ hJ hL h ht hδ hδρ hs hζ
  have hζ2 (n : ℕ) : ((ζ n, 0) : ℂ × ℂ) ∈ ball 0 2 := mem_ball_zero_iff.2 (max_lt
    ((hζ n).trans_lt (hs.trans one_lt_two)) (by simp))
  choose v hv hvK hv1 hvL using fun n =>
    exists_map_eq_zero_one (ht n _ (hζ2 n)).1 (hM n).1 (hM n).2
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hpull.and (hR.eventually_gt_atTop 0))
  have hadd : Tendsto (fun n => n + n₀) atTop atTop := tendsto_add_atTop_nat n₀
  set N : ℕ → ℂ × ℂ →L[ℝ] ℂ × ℂ := fun n => (ρ n)⁻¹ • (M n).restrictScalars ℝ with hN
  set p₀ : ℕ → ℂ × ℂ := fun n => (ζ n, zeroMoment (w n) (A n) (ζ n)) with hp₀
  have hnear (n : ℕ) : IsNearPullback κ (max K' 1) (δ' (n + n₀)) (R (n + n₀))
      (fun p => w (n + n₀) (p₀ (n + n₀) + N (n + n₀) p))
      fun p => (A (n + n₀) (p₀ (n + n₀) + N (n + n₀) p)).comp (N (n + n₀)) :=
    (hn₀ (n + n₀) (Nat.le_add_left _ _)).1.2.of_le (hn₀ (n + n₀) (Nat.le_add_left _ _)).2
      (le_max_left K' 1)
  obtain ⟨s₀, q, α, θ, hs₀, hα, -, hlim⟩ := exists_subseq_tendsto_vortex hκ
    (lt_max_of_lt_right one_pos) (hδ'.comp hadd) (hR.comp hadd) hnear
  obtain ⟨v₀, -, s₁, hs₁, hv₀⟩ := (isCompact_closedBall (0 : ℂ × ℂ) (2 * K)).tendsto_subseq
    fun n => mem_closedBall_zero_iff.2 (hvK (s₀ n + n₀))
  set m : ℕ → ℕ := fun n => s₀ (s₁ n) + n₀ with hm
  have hm' : StrictMono m := fun i j hij => Nat.add_lt_add_right (hs₀ (hs₁ hij)) _
  replace hv₀ : Tendsto (fun n => (v (m n)).2) atTop (𝓝 v₀.2) :=
    (continuous_snd.tendsto v₀).comp hv₀
  have hv₀K : 1 ≤ K * ‖v₀.2‖ := ge_of_tendsto' (hv₀.norm.const_mul K) fun n => hv1 (m n)
  have hv₀0 : v₀.2 ≠ 0 := fun h0 => by
    rw [h0, norm_zero, mul_zero] at hv₀K
    linarith
  have hK0 : 0 < K := by nlinarith [norm_nonneg v₀.2]
  have hv0 (n : ℕ) : (v n).2 ≠ 0 := fun h0 => by
    have := hv1 n
    rw [h0, norm_zero, mul_zero] at this
    linarith
  have hNv (n : ℕ) (y : ℂ) : N n (y • v n) = (0, y / ρ n) := by
    have h1 : N n (y • v n) = (ρ n)⁻¹ • M n (y • v n) := rfl
    rw [h1, map_smul, hv]
    ext <;> simp [div_eq_inv_mul]
  -- the limit is radial
  obtain ⟨P, u, hP, hu, hPα, -⟩ := hα.exists_eq_mul_exp hκ
  obtain rfl : α = fun z => P.eval z * exp (u z) := funext hPα
  have hPX : P = X := by
    obtain ⟨C, hC, hfib⟩ := exists_setIntegral_windingForm_eq K
    set k₀ : ℕ → ℕ := fun n => s₀ n + n₀ with hk₀
    have hk₀' : Tendsto k₀ atTop atTop := hadd.comp hs₀.tendsto_atTop
    have hl (n : ℕ) : ‖(v n).1 / (v n).2‖ ≤ 2 * K * K := by
      rw [norm_div, div_le_iff₀ (norm_pos_iff.2 (hv0 n)), mul_assoc]
      exact ((_root_.norm_fst_le _).trans (hvK n)).trans (le_mul_of_one_le_right (by positivity)
        (hv1 n))
    obtain ⟨B₀, hB₀⟩ := exists_tendsto_moment hκ ((hδ'.comp hadd).comp hs₀.tendsto_atTop)
      ((hR.comp hadd).comp hs₀.tendsto_atTop) (fun n => hnear (s₀ n)) (fun n => hl (k₀ n))
      hP.ne_zero hu hα fun B => (hlim B).1
    set B := max B₀ (2 * K * (C / √(2 * κ)) + 1)
    have key : ∀ᶠ n in atTop, ∀ k : ℕ, k < 2 → ∫ z in ball (0 : ℂ) B,
        (windingForm (fun p => w n (p₀ n + N n p)) (fun p => (A n (p₀ n + N n p)).comp (N n))
          ((v n).1 / (v n).2 * z, z) ![((v n).1 / (v n).2, 1), ((v n).1 / (v n).2 * I, I)] : ℂ) *
            z ^ k = if k = 0 then 1 else 0 := by
      have h1 : ∀ᶠ n in atTop, C * δ n ≤ 1 := by
        have h2 := hδ.const_mul C
        rw [mul_zero] at h2
        exact (h2.eventually_lt_const one_pos).mono fun n hn => hn.le
      filter_upwards [hρ.eventually_ge_atTop (max 1 (max (K * B) (C / (2 * κ)))), h1]
        with n hn hδn k hk
      have hρ1 : 1 ≤ ρ n := (le_max_left _ _).trans hn
      have hρB : K * B ≤ ρ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
      have hρC : C / (2 * κ) ≤ ρ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
      have hρ0 : 0 < ρ n := one_pos.trans_le hρ1
      have hv2 := hv0 n
      have hv2' : 0 < ‖(v n).2‖ := norm_pos_iff.2 hv2
      have hκ2 : 0 < √(2 * κ) := by positivity
      have hB0 : 2 * K * (C / √(2 * κ)) < B := (lt_add_one _).trans_le (le_max_right _ _)
      have hB1 : 0 < B := lt_of_le_of_lt (by positivity) hB0
      set c : ℂ := 1 / ((v n).2 * ρ n) with hc
      have hc0 : c ≠ 0 := one_div_ne_zero (mul_ne_zero hv2 (ofReal_ne_zero.2 hρ0.ne'))
      have hcn : ‖c‖ = 1 / (‖(v n).2‖ * ρ n) := by simp [hc, abs_of_pos hρ0]
      have hNl (t : ℂ) : N n ((v n).1 / (v n).2 * t, t) = (0, c * t) := by
        have h2 : ((v n).1 / (v n).2 * t, t) = (t / (v n).2) • v n := by
          ext
          · simp
            ring
          · simp [hv2]
        rw [h2, hNv, hc]
        congr 1
        field_simp
      have hsqrt : √(2 * κ * ρ n ^ 2) = √(2 * κ) * ρ n := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hρ0.le]
      have hcB : ‖c‖ * B ≤ 1 := by
        rw [hcn, one_div_mul_eq_div, div_le_one (by positivity)]
        have h2 := mul_le_mul_of_nonneg_left hρB hv2'.le
        have h3 := mul_le_mul_of_nonneg_right (hv1 n) hB1.le
        linarith
      obtain ⟨h2, -, h3⟩ := hfib _ _ _ _ _ (by
        rw [div_le_iff₀ (by positivity)] at hρC
        nlinarith) hδn (hJ n) (h n) (ζ n) (mem_ball_zero_iff.2 ((hζ n).trans_lt hs))
      obtain ⟨h4, h5⟩ := h3 (‖c‖ * B) (by
        have h4 : ‖(v n).2‖ ≤ 2 * K := (_root_.norm_snd_le _).trans (hvK n)
        rw [← mul_div_assoc, div_lt_iff₀ hκ2] at hB0
        rw [hsqrt, hcn, one_div_mul_eq_div, div_lt_div_iff₀ (by positivity) (by positivity)]
        have h5 := mul_le_mul_of_nonneg_left h4 hC.le
        have h6 : C * ‖(v n).2‖ < B * √(2 * κ) := by linarith
        linarith [mul_lt_mul_of_pos_right h6 hρ0]) hcB
      rw [setIntegral_windingForm_line isOpen_ball (h n).isVortexSection.contDiffOn
        (h n).isVortexSection.contDiffOn_form hc0 hNl fun z hz => ?_]
      · interval_cases k
        · simpa using h4
        · simp only [pow_one, ← mul_div_assoc]
          rw [integral_div, h5]
          simp
      · rw [mem_ball_iff_norm] at hz
        refine mem_ball_zero_iff.2 (max_lt ((hζ n).trans_lt (hs.trans one_lt_two)) ?_)
        have h6 := norm_sub_norm_le z (p₀ n).2
        change ‖(p₀ n).2‖ ≤ 1 / 4 at h2
        change ‖z‖ < 2
        linarith
    have h0 := tendsto_nhds_unique (hB₀ B (le_max_left _ _) 0) (tendsto_const_nhds.congr'
      ((hk₀'.eventually key).mono fun n hn => (hn 0 two_pos).symm))
    have h1 := tendsto_nhds_unique (hB₀ B (le_max_left _ _) 1) (tendsto_const_nhds.congr'
      ((hk₀'.eventually key).mono fun n hn => (hn 1 one_lt_two).symm))
    have hsplit : P.Splits := IsAlgClosed.splits P
    obtain ⟨a, ha⟩ : ∃ a, P.roots = {a} := Multiset.card_eq_one.1 (by simpa using h0)
    have ha0 : a = 0 := by simpa [ha] using h1
    rw [hsplit.eq_prod_roots_of_monic hP, ha, ha0]
    simp
  obtain ⟨g, -, hg, -⟩ := hf.isVortex.exists_gauge hκ hα hP.ne_zero (u := fun z => f z)
    (ofRealCLM.contDiff.comp hf.contDiff) hu (fun z => by simp [profileSection, hPX]) fun z => rfl
  set α : ℂ → ℂ := fun z => P.eval z * exp (u z) with hαdef
  have hαc : Continuous α := P.continuous.mul hu.continuous.cexp
  have hαf (z : ℂ) : ‖α z‖ = ‖profileSection f z‖ := by
    have h1 := congrArg norm (hg z)
    rwa [norm_mul (exp _), mul_comm I, norm_exp_ofReal_mul_I, one_mul] at h1
  refine ⟨m, fun n => (v (m n)).2⁻¹, v₀.2⁻¹, hm', inv_ne_zero hv₀0, hv₀.inv₀ hv₀0,
    fun n z => by simpa using hvL (m n) z, fun B => ?_⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have h1 : ∀ᶠ t in 𝓝 v₀.2, ∀ y ∈ closedBall (0 : ℂ) B,
      dist (α (y * v₀.2)) (α (y * t)) < ε / 2 := by
    refine (isCompact_closedBall (0 : ℂ) B).eventually_forall_of_forall_eventually fun y _ => ?_
    have h2 : Continuous fun x : ℂ × ℂ => dist (α (x.2 * v₀.2)) (α (x.2 * x.1)) :=
      (hαc.comp (by fun_prop)).dist (hαc.comp (by fun_prop))
    refine (h2.tendsto (v₀.2, y)).eventually_lt_const ?_
    simpa using half_pos hε
  filter_upwards [hv₀.eventually h1, hs₁.tendsto_atTop.eventually (Metric.tendstoUniformlyOn_iff.1
    (hlim (B * (2 * K))).1 (ε / 2) (half_pos hε))] with n h2 h3 y hy
  have h4 := h3 (y • v (m n)) (mem_closedBall_zero_iff.2 (by
    rw [norm_smul]
    have := mem_closedBall_zero_iff.1 hy
    gcongr
    exacts [(norm_nonneg _).trans this, hvK _]))
  have h5 : p₀ (m n) + N (m n) (y • v (m n)) =
      (ζ (m n), zeroMoment (w (m n)) (A (m n)) (ζ (m n)) + y / ρ (m n)) := by
    rw [hNv]
    simp [hp₀]
  change dist (α (y * (v (m n)).2)) (exp (θ (s₁ n) (y • v (m n)) * I) *
    w (m n) (p₀ (m n) + N (m n) (y • v (m n)))) < ε / 2 at h4
  rw [h5] at h4
  have h6 := (dist_triangle _ _ _).trans_lt ((add_lt_add (h2 y hy) h4).trans_eq (add_halves ε))
  refine lt_of_le_of_lt ?_ h6
  rw [div_inv_eq_mul, ← hαf, dist_eq_norm, dist_eq_norm]
  have h7 := abs_norm_sub_norm_le (α (y * v₀.2)) (exp (θ (s₁ n) (y • v (m n)) * I) *
    w (m n) (ζ (m n), zeroMoment (w (m n)) (A (m n)) (ζ (m n)) + y / ρ (m n)))
  rwa [norm_mul (exp _), norm_exp_ofReal_mul_I, one_mul] at h7

/-- **The zeros in the fibres** tend to the first moment, in lengths `ρ⁻¹`. -/
theorem eventually_norm_sub_zeroMoment_le {s : ℝ} (hs : s < 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ ζ ∈ closedBall (0 : ℂ) s, ∀ z ∈ ball (0 : ℂ) 1, w n (ζ, z) = 0 →
      ρ n * ‖z - zeroMoment (w n) (A n) ζ‖ ≤ ε := by
  by_contra hn
  obtain ⟨t, ht', hn⟩ := extraction_of_frequently_atTop (not_eventually.1 hn)
  simp only [not_forall, not_le] at hn
  choose ζ hζ z hz hwz hzε using hn
  obtain ⟨f, hf⟩ := exists_isProfile hκ
  have ht1 := ht'.tendsto_atTop
  obtain ⟨m, b, c, hm, hc, -, -, hlim⟩ := exists_subseq_tendsto_profile hκ (hρ.comp ht1)
    (fun n => hJ (t n)) (fun n => hL (t n)) (fun n => h (t n)) (fun n => ht (t n)) (hδ.comp ht1)
    (fun n => hδρ (t n)) hf hs fun n => mem_closedBall_zero_iff.1 (hζ n)
  obtain ⟨C, hC, hfib⟩ := exists_setIntegral_windingForm_eq K
  -- the radial vortex has no other zeros
  obtain ⟨μ, hμ, hμf⟩ : ∃ μ > 0, ∀ y ∈ closedBall (0 : ℂ) (C / √(2 * κ)), ε ≤ ‖y‖ →
      μ ≤ ‖profileSection f (y / c)‖ := by
    set S := closedBall (0 : ℂ) (C / √(2 * κ)) ∩ {y | ε ≤ ‖y‖}
    have hS : IsCompact S :=
      (isCompact_closedBall 0 _).inter_right (isClosed_le continuous_const continuous_norm)
    obtain ⟨μ, hμ, h1⟩ := hS.exists_forall_le' (f := fun y => ‖profileSection f (y / c)‖) (a := 0)
      (hf.isVortex.contDiff_section.continuous.comp (by fun_prop)).norm.continuousOn
        fun y hy => norm_pos_iff.2 (mul_ne_zero (div_ne_zero (norm_pos_iff.1 (hε.trans_le hy.2)) hc)
          (ofReal_ne_zero.2 (Real.exp_ne_zero _)))
    exact ⟨μ, hμ, fun y hy hy' => h1 y ⟨hy, hy'⟩⟩
  have hmt := ht1.comp hm.tendsto_atTop
  have h1 : ∀ᶠ n in atTop, C * δ (t (m n)) ≤ 1 := by
    have h2 := (hδ.comp hmt).const_mul C
    rw [mul_zero] at h2
    exact (h2.eventually_lt_const one_pos).mono fun n hn => hn.le
  obtain ⟨n, h2, h3, h4⟩ := ((Metric.tendstoUniformlyOn_iff.1 (hlim (C / √(2 * κ))) μ hμ).and
    (h1.and ((hρ.comp hmt).eventually_ge_atTop (max 1 (C / (2 * κ)))))).exists
  have hρ1 : 1 ≤ ρ (t (m n)) := (le_max_left _ _).trans h4
  have hρC : C / (2 * κ) ≤ ρ (t (m n)) := (le_max_right _ _).trans h4
  have hρ0 : 0 < ρ (t (m n)) := one_pos.trans_le hρ1
  have hsqrt : √(2 * κ * ρ (t (m n)) ^ 2) = √(2 * κ) * ρ (t (m n)) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hρ0.le]
  obtain ⟨-, h5, -⟩ := hfib _ _ _ _ _ (by
    rw [div_le_iff₀ (by positivity)] at hρC
    nlinarith) h3 (hJ (t (m n))) (h (t (m n))) (ζ (m n)) (mem_ball_zero_iff.2
      ((mem_closedBall_zero_iff.1 (hζ (m n))).trans_lt hs))
  have h6 := h5 (z (m n)) ((mem_ball_zero_iff.1 (hz (m n))).trans one_lt_two) (by
    rw [hwz]
    norm_num)
  set y : ℂ := ρ (t (m n)) * (z (m n) - zeroMoment (w (t (m n))) (A (t (m n))) (ζ (m n)))
  have hy : ‖y‖ = ρ (t (m n)) *
      ‖z (m n) - zeroMoment (w (t (m n))) (A (t (m n))) (ζ (m n))‖ := by
    rw [norm_mul, Complex.norm_of_nonneg hρ0.le]
  rw [hsqrt, ← div_div, le_div_iff₀ hρ0, mul_comm, ← hy] at h6
  have h7 := h2 y (mem_closedBall_zero_iff.2 h6)
  dsimp only [Function.comp_apply] at h7
  rw [mul_div_cancel_left₀ _ (ofReal_ne_zero.2 hρ0.ne'), add_sub_cancel, hwz, norm_zero,
    dist_zero_right, norm_norm] at h7
  exact (hμf y (mem_closedBall_zero_iff.2 h6) (hy ▸ (hzε (m n)).le)).not_gt h7

end Sheet

end SeibergWitten.VortexPosition
