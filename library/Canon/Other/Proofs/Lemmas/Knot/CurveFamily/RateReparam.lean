import Canon.Other.Proofs.Lemmas.Knot.Closure.Planar
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Changes of parameter with a prescribed rate at two points

Given two points of the circle and a positive rate near them, there is a direction-preserving
change of parameter which takes the points to `∓1/4` and has the given derivative near each of
them.
-/

noncomputable section

open scoped ContDiff Topology
open Set Real Filter Function MeasureTheory

namespace Canon.CircleReparam

/-- The periodic cut-off that is `1` within `r/2` of `c + ℤ` and vanishes at distance at least `r`
from it. -/
def circleBump (c r t : ℝ) : ℝ :=
  Knot.plateau (sin (π * (r / 2))) (sin (π * r)) (sin (π * (t - c)))

variable {c r t : ℝ}

lemma contDiff_circleBump (c r : ℝ) : ContDiff ℝ ∞ (circleBump c r) :=
  (Knot.contDiff_plateau _ _).comp
    (contDiff_sin.comp (contDiff_const.mul (contDiff_id.sub contDiff_const)))

lemma circleBump_periodic (c r : ℝ) : Periodic (circleBump c r) 1 := fun t => by
  simp [circleBump, show π * (t + 1 - c) = π * (t - c) + π by ring, sin_add_pi, Knot.plateau]

lemma circleBump_nonneg (c r t : ℝ) : 0 ≤ circleBump c r t := smoothTransition.nonneg _

lemma circleBump_le_one (c r t : ℝ) : circleBump c r t ≤ 1 := smoothTransition.le_one _

private lemma sin_bounds (hr : 0 < r) (hr' : r < 1 / 2) :
    0 ≤ sin (π * (r / 2)) ∧ sin (π * (r / 2)) < sin (π * r) :=
  ⟨sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [pi_pos]),
    sin_lt_sin_of_lt_of_le_pi_div_two (by nlinarith [pi_pos]) (by nlinarith [pi_pos])
      (by nlinarith [pi_pos])⟩

lemma circleBump_eq_zero (hr : 0 < r) (hr' : r < 1 / 2) (h : r ≤ |t - c|)
    (h' : |t - c| ≤ 1 - r) : circleBump c r t = 0 := by
  refine Knot.plateau_eq_zero (sin_bounds hr hr').1 (sin_bounds hr hr').2 ?_
  have key : ∀ x, r ≤ x → x ≤ 1 - r → sin (π * r) ≤ sin (π * x) := fun x h1 h2 => by
    rcases le_total x (1 / 2) with hx | hx
    · exact sin_le_sin_of_le_of_le_pi_div_two (by nlinarith [pi_pos]) (by nlinarith [pi_pos])
        (by nlinarith [pi_pos])
    · rw [← sin_pi_sub (π * x), ← mul_one_sub]
      exact sin_le_sin_of_le_of_le_pi_div_two (by nlinarith [pi_pos]) (by nlinarith [pi_pos])
        (by nlinarith [pi_pos])
  refine (key _ h h').trans ?_
  rcases abs_choice (t - c) with e | e <;> rw [e]
  · exact le_abs_self _
  · rw [mul_neg, sin_neg]; exact neg_le_abs _

lemma circleBump_eq_one (hr : 0 < r) (hr' : r < 1 / 2) (h : |t - c| ≤ r / 2) :
    circleBump c r t = 1 := by
  refine Knot.plateau_eq_one (sin_bounds hr hr').1 (sin_bounds hr hr').2 ?_
  rw [abs_le] at h ⊢
  constructor
  · rw [← sin_neg, ← mul_neg]
    exact sin_le_sin_of_le_of_le_pi_div_two (by nlinarith [pi_pos]) (by nlinarith [pi_pos])
      (by nlinarith [pi_pos])
  · exact sin_le_sin_of_le_of_le_pi_div_two (by nlinarith [pi_pos]) (by nlinarith [pi_pos])
      (by nlinarith [pi_pos])

/-- Two points `a < b < a + 1` can be moved to `-1/4` and `1/4` by a change of parameter with
prescribed positive smooth periodic derivative near them. -/
theorem exists_of_rate {a b : ℝ} (hab : a < b) (hba : b < a + 1) {G : ℝ → ℝ} (hGp : Periodic G 1)
    {U : Set ℝ} (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U) (haU : a ∈ U) (hbU : b ∈ U)
    (ha : 0 < G a) (hb : 0 < G b) :
    ∃ h : CircleReparam, h.toFun a = -(1 / 4) ∧ h.toFun b = 1 / 4 ∧
      (∀ᶠ t in 𝓝 a, deriv h.toFun t = G t) ∧ ∀ᶠ t in 𝓝 b, deriv h.toFun t = G t := by
  set M := G a + G b + 1 with hM
  have hcont : ∀ x ∈ U, ContinuousAt G x := fun x hx =>
    (hG x hx).continuousWithinAt.continuousAt (hU.mem_nhds hx)
  have hev : ∀ x ∈ U, 0 < G x → G x < M → ∀ᶠ t in 𝓝 x, t ∈ U ∧ 0 < G t ∧ G t < M :=
    fun x hx h0 hM => (Filter.eventually_mem_set.2 (hU.mem_nhds hx)).and
      (((hcont x hx).eventually_const_lt h0).and ((hcont x hx).eventually_lt_const hM))
  obtain ⟨ra, hra, hbra⟩ := Metric.eventually_nhds_iff.1 (hev a haU ha (by rw [hM]; linarith))
  obtain ⟨rb, hrb, hbrb⟩ := Metric.eventually_nhds_iff.1 (hev b hbU hb (by rw [hM]; linarith))
  set L := min (b - a) (a + 1 - b) with hL
  have hL0 : 0 < L := lt_min (by linarith) (by linarith)
  have hL1 : L ≤ b - a := min_le_left _ _
  have hL2 : L ≤ a + 1 - b := min_le_right _ _
  have hM0 : 0 < M := by linarith
  obtain ⟨r, hr0, hr2, hr4, hrM, hra', hrb'⟩ : ∃ r, 0 < r ∧ r < 1 / 2 ∧ 4 * r ≤ L ∧
      16 * M * r ≤ 1 / 2 ∧ r < ra ∧ r < rb := by
    have := ((eventually_lt_nhds (show (0 : ℝ) < 1 / 2 by norm_num)).and
      ((eventually_lt_nhds (show (0 : ℝ) < L / 4 by linarith)).and
      ((eventually_lt_nhds (show (0 : ℝ) < 1 / 2 / (16 * M) by positivity)).and
      ((eventually_lt_nhds hra).and (eventually_lt_nhds hrb))))).filter_mono
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    obtain ⟨r, ⟨h1, h2, h3, h4, h5⟩, h0⟩ :=
      (this.and (eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).exists
    exact ⟨r, h0, h1, by linarith,
      by linarith [(lt_div_iff₀ (by positivity : (0 : ℝ) < 16 * M)).1 h3], h4, h5⟩
  set m₁ := (a + b) / 2 with hm₁
  set m₂ := (b + a + 1) / 2 with hm₂
  set B : ℝ → ℝ := fun t => circleBump a r t + circleBump b r t with hB
  set g : ℝ → ℝ := fun t => 1 / 4 + B t * (G t - 1 / 4) with hg
  -- where a cut-off is not zero
  have supp : ∀ c t, circleBump c r t ≠ 0 → ∃ k : ℤ, |t - k - c| < r := fun c t h => by
    refine ⟨round (t - c), ?_⟩
    by_contra! hle
    refine h ?_
    rw [← (circleBump_periodic c r).sub_int_mul_eq (n := round (t - c)), mul_one]
    have := abs_sub_round (t - c)
    rw [show t - c - round (t - c) = t - round (t - c) - c by ring] at this
    exact circleBump_eq_zero hr0 hr2 hle (by linarith)
  -- the cut-offs at `a` and `b` do not overlap
  have hdis : ∀ t, circleBump a r t ≠ 0 → circleBump b r t = 0 := fun t h => by
    by_contra h'
    obtain ⟨k, hk⟩ := supp a t h
    obtain ⟨l, hl⟩ := supp b t h'
    rw [abs_lt] at hk hl
    have h1 : ((-1 : ℤ) : ℝ) < ((k - l : ℤ) : ℝ) := by push_cast; linarith
    have h2 : ((k - l : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith
    rw [Int.cast_lt] at h1 h2
    have : (k : ℝ) = l := by exact_mod_cast (show k = l by omega)
    linarith
  have hB1 : ∀ t, 0 ≤ B t ∧ B t ≤ 1 := fun t => by
    refine ⟨add_nonneg (circleBump_nonneg _ _ _) (circleBump_nonneg _ _ _), ?_⟩
    by_cases h : circleBump a r t = 0
    · simpa [hB, h] using circleBump_le_one b r t
    · simpa [hB, hdis t h] using circleBump_le_one a r t
  have hGnear : ∀ t, B t ≠ 0 → ∃ k : ℤ, t - k ∈ U ∧ 0 < G t ∧ G t < M := fun t h => by
    by_cases ha' : circleBump a r t = 0
    · obtain ⟨k, hk⟩ := supp b t (fun e => h (by simp [hB, ha', e]))
      obtain ⟨h1, h2, h3⟩ := hbrb (y := t - k) (by rw [Real.dist_eq]; linarith)
      rw [show G (t - k) = G t by simpa using hGp.sub_int_mul_eq (x := t) (n := k)] at h2 h3
      exact ⟨k, h1, h2, h3⟩
    · obtain ⟨k, hk⟩ := supp a t ha'
      obtain ⟨h1, h2, h3⟩ := hbra (y := t - k) (by rw [Real.dist_eq]; linarith)
      rw [show G (t - k) = G t by simpa using hGp.sub_int_mul_eq (x := t) (n := k)] at h2 h3
      exact ⟨k, h1, h2, h3⟩
  have hBs : ContDiff ℝ ∞ B := (contDiff_circleBump a r).add (contDiff_circleBump b r)
  have hclosed : ∀ t, t ∈ tsupport B →
      ∃ k : ℤ, |t - k - a| ≤ r ∨ |t - k - b| ≤ r := by
    have hsub : tsupport B ⊆ {t | ‖((t - a : ℝ) : UnitAddCircle)‖ ≤ r} ∪
        {t | ‖((t - b : ℝ) : UnitAddCircle)‖ ≤ r} := by
      have hc : ∀ c : ℝ, Continuous fun t : ℝ => ‖((t - c : ℝ) : UnitAddCircle)‖ := fun c =>
        ((AddCircle.continuous_mk' 1).comp (continuous_id.sub continuous_const)).norm
      refine closure_minimal (fun t ht => ?_)
        ((isClosed_le (hc a) continuous_const).union (isClosed_le (hc b) continuous_const))
      have hk : ∀ c, circleBump c r t ≠ 0 → ‖((t - c : ℝ) : UnitAddCircle)‖ ≤ r := fun c h => by
        obtain ⟨k, hk⟩ := supp c t h
        rw [UnitAddCircle.norm_eq]
        exact (round_le (t - c) k).trans (by rw [sub_right_comm]; exact hk.le)
      by_cases ha' : circleBump a r t = 0
      · exact Or.inr (hk b fun e => ht (by simp [hB, ha', e]))
      · exact Or.inl (hk a ha')
    intro t ht
    rcases hsub ht with h | h <;> rw [mem_ofPred_eq, UnitAddCircle.norm_eq] at h
    · exact ⟨round (t - a), Or.inl (by rwa [sub_right_comm])⟩
    · exact ⟨round (t - b), Or.inr (by rwa [sub_right_comm])⟩
  have hgs : ContDiff ℝ ∞ g := by
    refine contDiff_const.add (contDiff_iff_contDiffAt.2 fun t => ?_)
    by_cases ht : t ∈ tsupport B
    · obtain ⟨k, hk⟩ := hclosed t ht
      have hkU : t - k ∈ U := by
        rcases hk with h | h
        · exact (hbra (y := t - k) (by rw [Real.dist_eq]; linarith)).1
        · exact (hbrb (y := t - k) (by rw [Real.dist_eq]; linarith)).1
      have hGt : ContDiffAt ℝ ∞ G t := by
        rw [show G = fun s => G (s - k) from funext fun s =>
          (by simpa using (hGp.sub_int_mul_eq (x := s) (n := k)).symm)]
        exact (hG.contDiffAt (hU.mem_nhds hkU)).comp t (contDiffAt_id.sub contDiffAt_const)
      exact hBs.contDiffAt.mul (hGt.sub contDiffAt_const)
    · exact contDiffAt_const.congr_of_eventuallyEq
        ((notMem_tsupport_iff_eventuallyEq.1 ht).mono fun s (hs : B s = 0) => by
          show B s * (G s - 1 / 4) = (0 : ℝ)
          rw [hs, zero_mul])
  have hgp : Periodic g 1 := fun t => by
    simp only [hg, hB, circleBump_periodic a r t, circleBump_periodic b r t, hGp t]
  have hgpos : ∀ t, 0 < g t := fun t => by
    rcases eq_or_ne (B t) 0 with h | h
    · simp [hg, h]
    · obtain ⟨k, -, h2, -⟩ := hGnear t h
      obtain ⟨h0, h1⟩ := hB1 t
      simp only [hg]
      nlinarith [mul_nonneg h0 h2.le, mul_pos (h0.lt_of_ne' h) h2]
  have hgb : ∀ t, |g t - 1 / 4| ≤ 2 * M := fun t => by
    rcases eq_or_ne (B t) 0 with h | h
    · simp [hg, h]; positivity
    · obtain ⟨k, -, h2, h3⟩ := hGnear t h
      obtain ⟨h0, h1⟩ := hB1 t
      simp only [hg, add_sub_cancel_left, abs_mul, abs_of_nonneg h0]
      have : |G t - 1 / 4| ≤ 2 * M := abs_le.2 ⟨by linarith [hM], by linarith⟩
      exact (mul_le_of_le_one_left (abs_nonneg _) h1).trans this
  -- away from `a` and `b` the rate is `1/4`
  have hgap : ∀ t, a + r ≤ t → t ≤ a + 1 - r → r ≤ |t - b| → g t = 1 / 4 := fun t h1 h2 h3 => by
    have e1 : circleBump a r t = 0 := circleBump_eq_zero hr0 hr2
      (by rw [abs_of_nonneg (by linarith)]; linarith) (by rw [abs_of_nonneg (by linarith)]; linarith)
    have e2 : circleBump b r t = 0 :=
      circleBump_eq_zero hr0 hr2 h3 (abs_le.2 ⟨by linarith, by linarith⟩)
    simp [hg, hB, e1, e2]
  have hint : ∀ u v, IntervalIntegrable g volume u v := fun u v =>
    hgs.continuous.intervalIntegrable u v
  have hbase : ∀ u v, u + r ≤ v - r →
      (∀ t ∈ Icc (u + r) (v - r), g t = 1 / 4) → v - u < 1 →
      ∫ t in u..v, g t < 1 / 2 := by
    intro u v huv hz hlen
    have hend : ∀ p q, p ≤ q → q - p ≤ r → ∫ t in p..q, g t ≤ (1 / 4 + 2 * M) * r := by
      intro p q hpq hqp
      calc ∫ t in p..q, g t ≤ ∫ _ in p..q, (1 / 4 + 2 * M) :=
            intervalIntegral.integral_mono_on hpq (hint _ _) intervalIntegrable_const
              fun t _ => by linarith [(abs_le.1 (hgb t)).2]
        _ = (q - p) * (1 / 4 + 2 * M) := by rw [intervalIntegral.integral_const, smul_eq_mul]
        _ ≤ _ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hqp (by positivity)
    have hmid : ∫ t in (u + r)..(v - r), g t = (v - r - (u + r)) * (1 / 4) := by
      rw [intervalIntegral.integral_congr (g := fun _ => (1 / 4 : ℝ))
        (by rw [uIcc_of_le huv]; exact fun t ht => hz t ht)]
      simp
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint u (u + r)) (hint (u + r) v),
      ← intervalIntegral.integral_add_adjacent_intervals (hint (u + r) (v - r)) (hint (v - r) v),
      hmid]
    nlinarith [hend u (u + r) (by linarith) (by linarith), hend (v - r) v (by linarith) (by linarith),
      hr0, hM0]
  have hI1 : ∫ t in a..b, g t < 1 / 2 :=
    hbase a b (by linarith) (fun t ht => hgap t ht.1 (by linarith [ht.2])
      (by rw [abs_of_nonpos (by linarith [ht.2])]; linarith [ht.2])) (by linarith)
  have hI2 : ∫ t in b..(a + 1), g t < 1 / 2 :=
    hbase b (a + 1) (by linarith) (fun t ht => hgap t (by linarith [ht.1]) ht.2
      (by rw [abs_of_nonneg (by linarith [ht.1])]; linarith [ht.1])) (by linarith)
  set β₁ := circleBump m₁ r
  set β₂ := circleBump m₂ r
  have hβpos : ∀ c u v, u < c → c < v → 0 < ∫ t in u..v, circleBump c r t := fun c u v h1 h2 =>
    intervalIntegral.integral_pos (h1.trans h2) (contDiff_circleBump c r).continuous.continuousOn
      (fun t _ => circleBump_nonneg c r t)
      ⟨c, ⟨h1.le, h2.le⟩, by rw [circleBump_eq_one hr0 hr2 (by simp; linarith)]; exact one_pos⟩
  have hJ1 := hβpos m₁ a b (by linarith) (by linarith)
  have hJ2 := hβpos m₂ b (a + 1) (by linarith) (by linarith)
  have hz1 : ∀ t ∈ Icc b (a + 1), β₁ t = 0 := fun t ht => circleBump_eq_zero hr0 hr2
    (by rw [abs_of_nonneg (by linarith [ht.1])]; linarith [ht.1])
    (by rw [abs_of_nonneg (by linarith [ht.1])]; linarith [ht.2])
  have hz2 : ∀ t ∈ Icc a b, β₂ t = 0 := fun t ht => circleBump_eq_zero hr0 hr2
    (by rw [abs_of_nonpos (by linarith [ht.2])]; linarith [ht.2])
    (by rw [abs_of_nonpos (by linarith [ht.2])]; linarith [ht.1])
  set A₁ := (1 / 2 - ∫ t in a..b, g t) / ∫ t in a..b, β₁ t
  set A₂ := (1 / 2 - ∫ t in b..(a + 1), g t) / ∫ t in b..(a + 1), β₂ t
  have hA1 : 0 ≤ A₁ := div_nonneg (by linarith) hJ1.le
  have hA2 : 0 ≤ A₂ := div_nonneg (by linarith) hJ2.le
  set D : ℝ → ℝ := fun t => g t + A₁ * β₁ t + A₂ * β₂ t with hD
  have hDs : ContDiff ℝ ∞ D :=
    (hgs.add (contDiff_const.mul (contDiff_circleBump _ _))).add
      (contDiff_const.mul (contDiff_circleBump _ _))
  have hDp : Periodic D 1 := fun t => by
    simp only [hD, hgp t, β₁, β₂, circleBump_periodic m₁ r t, circleBump_periodic m₂ r t]
  have hDpos : ∀ t, 0 < D t := fun t => by
    have := mul_nonneg hA1 (circleBump_nonneg m₁ r t)
    have := mul_nonneg hA2 (circleBump_nonneg m₂ r t)
    simp only [hD, β₁, β₂]
    linarith [hgpos t]
  have hDi : ∀ u v, IntervalIntegrable D volume u v := fun u v =>
    hDs.continuous.intervalIntegrable u v
  have hβi : ∀ A c u v, IntervalIntegrable (fun t => A * circleBump c r t) volume u v :=
    fun A c u v => (continuous_const.mul (contDiff_circleBump c r).continuous).intervalIntegrable u v
  have hD1 : ∫ t in a..b, D t = 1 / 2 := by
    rw [intervalIntegral.integral_congr (g := fun t => g t + A₁ * β₁ t)
      (by rw [uIcc_of_le hab.le]; exact fun t ht => by simp [hD, hz2 t ht]),
      intervalIntegral.integral_add (hint _ _) (hβi A₁ m₁ _ _),
      intervalIntegral.integral_const_mul, div_mul_cancel₀ _ hJ1.ne']
    ring
  have hD2 : ∫ t in b..(a + 1), D t = 1 / 2 := by
    rw [intervalIntegral.integral_congr (g := fun t => g t + A₂ * β₂ t)
      (by rw [uIcc_of_le hba.le]; exact fun t ht => by simp [hD, hz1 t ht]),
      intervalIntegral.integral_add (hint _ _) (hβi A₂ m₂ _ _),
      intervalIntegral.integral_const_mul, div_mul_cancel₀ _ hJ2.ne']
    ring
  set h : ℝ → ℝ := fun t => -(1 / 4) + ∫ s in a..t, D s with hh
  have hderiv : ∀ t, HasDerivAt h (D t) t := fun t =>
    (hDs.continuous.integral_hasStrictDerivAt a t).hasDerivAt.const_add _
  have hde : deriv h = D := funext fun t => (hderiv t).deriv
  refine ⟨⟨h, contDiff_infty_iff_deriv.2 ⟨fun t => (hderiv t).differentiableAt, hde ▸ hDs⟩,
    fun t => hde ▸ hDpos t, fun t => ?_⟩, by simp [hh], ?_, ?_, ?_⟩
  · simp only [hh]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hDi a t) (hDi t (t + 1)),
      hDp.intervalIntegral_add_eq t a,
      ← intervalIntegral.integral_add_adjacent_intervals (hDi a b) (hDi b (a + 1)), hD1, hD2]
    ring
  · simp only [hh, hD1]; norm_num
  · show ∀ᶠ t in 𝓝 a, deriv h t = G t
    filter_upwards [Metric.ball_mem_nhds a (half_pos hr0)] with t ht
    rw [Metric.mem_ball, Real.dist_eq] at ht
    have e1 := circleBump_eq_one (c := a) hr0 hr2 ht.le
    have e2 : circleBump b r t = 0 := hdis t (by rw [e1]; exact one_ne_zero)
    rw [abs_lt] at ht
    have e3 : β₁ t = 0 := circleBump_eq_zero hr0 hr2
      (by rw [abs_of_nonpos (by linarith)]; linarith) (by rw [abs_of_nonpos (by linarith)]; linarith)
    have e4 : β₂ t = 0 := circleBump_eq_zero hr0 hr2
      (by rw [abs_of_nonpos (by linarith)]; linarith) (by rw [abs_of_nonpos (by linarith)]; linarith)
    rw [hde]; simp [hD, hg, hB, e1, e2, e3, e4]
  · show ∀ᶠ t in 𝓝 b, deriv h t = G t
    filter_upwards [Metric.ball_mem_nhds b (half_pos hr0)] with t ht
    rw [Metric.mem_ball, Real.dist_eq] at ht
    have e1 := circleBump_eq_one (c := b) hr0 hr2 ht.le
    have e2 : circleBump a r t = 0 := by
      by_contra h
      exact one_ne_zero (e1 ▸ hdis t h)
    rw [abs_lt] at ht
    have e3 : β₁ t = 0 := circleBump_eq_zero hr0 hr2
      (by rw [abs_of_nonneg (by linarith)]; linarith) (by rw [abs_of_nonneg (by linarith)]; linarith)
    have e4 : β₂ t = 0 := circleBump_eq_zero hr0 hr2
      (by rw [abs_of_nonpos (by linarith)]; linarith) (by rw [abs_of_nonpos (by linarith)]; linarith)
    rw [hde]; simp [hD, hg, hB, e1, e2, e3, e4]

end Canon.CircleReparam
