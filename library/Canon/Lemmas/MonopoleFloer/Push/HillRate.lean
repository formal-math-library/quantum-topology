/-
The radius of a path near a hill.
-/
import Canon.Lemmas.MonopoleFloer.Push.HillLines
import Canon.Lemmas.MonopoleFloer.Push.HillPoints
import Canon.Lemmas.MonopoleFloer.Push.NormalTerm

/-!
# The radial equation near a hill

Small variations of the radius of a path decay or grow with the rate of the path, which a hill
changes by `hillRate k s`, where `s` is the square of the radius on the scale of the hill.  They
decay on the inner slope and grow on the outer one.  On the way over the hill the sign is not
constant, but a bounded change of the norm makes it so.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.exists_forall_le_hillRate`: on the inner slope.
* `FurtherProofs.MonopoleKnot.SliceDatum.exists_forall_le_hillRate_late`: paths which come over
  the hill and end on the inner slope.
* `FurtherProofs.MonopoleKnot.SliceDatum.exists_forall_hillRate_le`: paths which leave the outer
  slope.
* `FurtherProofs.MonopoleKnot.SliceDatum.exists_forall_hillRate`: paths from the outer slope over
  the top to the inner one.
-/

open scoped ContDiff Topology
open Set Filter MonopoleFloer
open SemilinearFlow (IsRadiusOn)

noncomputable section

/-- A function which rises as long as it is at most `a` and falls at `b`. -/
private theorem min_le_and_le_of_hasDerivAt {f f' : ℝ → ℝ}
    (hf : ∀ t, 0 ≤ t → HasDerivAt f (f' t) t) (h0 : f 0 = 0) {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 < c) (h1 : ∀ t, 0 ≤ t → f t ∈ Icc 0 a → c < f' t)
    (h2 : ∀ t, 0 ≤ t → f t = b → f' t < 0) {t : ℝ} (ht : 0 ≤ t) :
    min (c * t) a ≤ f t ∧ f t ≤ b := by
  have hf' {s t} (hs : 0 ≤ s) : ContinuousOn f (Icc s t) := fun x hx =>
    (hf x (hs.trans hx.1)).continuousAt.continuousWithinAt
  constructor
  · have h3 {t : ℝ} (ht : 0 ≤ t) (hta : c * t ≤ a) : c * t ≤ f t := by
      refine neg_le_neg_iff.1 (image_le_of_deriv_right_lt_deriv_boundary (f := fun t => -f t)
        (f' := fun t => -f' t) (hf' le_rfl).neg (fun x hx => (hf x hx.1).hasDerivWithinAt.neg)
        (B := fun t => -(c * t)) (B' := fun _ => -c) (by simp [h0])
        (fun x => (((hasDerivAt_id x).const_mul c).neg).congr_deriv (by rw [mul_one]))
        (fun x hx h => ?_) ⟨ht, le_rfl⟩)
      have h4 : f x = c * x := neg_inj.1 h
      exact neg_lt_neg (h1 x hx.1 (h4 ▸ ⟨mul_nonneg hc.le hx.1,
        (mul_le_mul_of_nonneg_left hx.2.le hc.le).trans hta⟩))
    rcases le_total (c * t) a with h | h
    · exact (min_le_left _ _).trans (h3 ht h)
    have hac : 0 ≤ a / c := by positivity
    refine (min_le_right _ _).trans (neg_le_neg_iff.1 (image_le_of_deriv_right_lt_deriv_boundary
      (f := fun t => -f t) (f' := fun t => -f' t) (a := a / c) (b := t) (hf' hac).neg
      (fun x hx => (hf x (hac.trans hx.1)).hasDerivWithinAt.neg) (B := fun _ => -a)
      (B' := fun _ => 0) (neg_le_neg ?_) (fun x => hasDerivAt_const x _) (fun x hx h => ?_)
      ⟨(div_le_iff₀' hc).2 h, le_rfl⟩))
    · simpa only [mul_div_cancel₀ _ hc.ne'] using h3 hac (mul_div_cancel₀ _ hc.ne').le
    · have h4 : f x = a := neg_inj.1 h
      linarith [h1 x (hac.trans hx.1) ⟨ha.trans h4.ge, h4.le⟩]
  · exact image_le_of_deriv_right_lt_deriv_boundary (hf' le_rfl)
      (fun x hx => (hf x hx.1).hasDerivWithinAt) (B := fun _ => b) (B' := fun _ => 0)
      (by rwa [h0]) (fun x => hasDerivAt_const x _) (fun x hx h => h2 x hx.1 h) ⟨ht, le_rfl⟩

/-- Functions with a continuous derivative. -/
private theorem contDiff_one_of_hasDerivAt {A A' : ℝ → ℝ} (h : ∀ t, HasDerivAt A (A' t) t)
    (h' : Continuous A') : ContDiff ℝ 1 A :=
  contDiff_one_iff_deriv.2 ⟨fun t => (h t).differentiableAt, by rwa [funext fun t => (h t).deriv]⟩

/-- The equation for the square of the radius on the scale of the hill. -/
private theorem SemilinearFlow.IsRadiusOn.exists_hasDerivAt {k : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    {Λ r : ℝ → ℝ} (hr : IsRadiusOn k δ Λ univ r) : ∃ s : ℝ → ℝ, (∀ t, r t ^ 2 / δ ^ 2 = s t) ∧
      (∀ t, 0 < s t) ∧ ∀ t, HasDerivAt s (-(2 * s t * (Λ t + k (s t)))) t := by
  refine ⟨_, fun _ => rfl, fun t => ?_, fun t => ?_⟩
  · have := hr.pos t (mem_univ t)
    positivity
  · refine (((hasDerivWithinAt_univ.1 (hr.hasDerivWithinAt t (mem_univ t))).pow 2).div_const
      (δ ^ 2)).congr_deriv ?_
    push_cast
    ring

namespace MonopoleFloer.IsHillProfile

variable {k : ℝ → ℝ} {C K : ℝ} (hk : IsHillProfile k C K)
include hk

private theorem continuous_deriv : Continuous (deriv k) :=
  hk.contDiff.continuous_deriv (by simp)

private theorem deriv_nonneg {s : ℝ} (hs : s ≤ 1 / 2) : 0 ≤ deriv k s :=
  closure_minimal (fun x (hx : x < 1 / 2) => (hk.deriv_pos x hx).le)
    (isClosed_le continuous_const hk.continuous_deriv) (closure_Iio (1 / 2 : ℝ) ▸ hs)

private theorem deriv_nonpos {s : ℝ} (hs : 1 / 2 ≤ s) : deriv k s ≤ 0 := by
  rcases le_total s 1 with h | h
  · exact closure_minimal (fun x hx => (hk.deriv_neg x hx).le)
      (isClosed_le hk.continuous_deriv continuous_const)
        (closure_Ioo (by norm_num : (1 / 2 : ℝ) ≠ 1) ▸ ⟨hs, h⟩)
  · exact (hk.deriv_eq_zero h).le

theorem apply_le (s : ℝ) : k s ≤ K := by
  rcases le_total s (1 / 2) with h | h
  · exact hk.apply_half ▸ hk.strictMonoOn.monotoneOn h self_mem_Iic h
  rcases le_total s 1 with h1 | h1
  · exact hk.apply_half ▸ hk.strictAntiOn.antitoneOn ⟨le_rfl, by norm_num⟩ ⟨h, h1⟩ h
  · exact (hk.eq_zero s h1).trans_le hk.pos.le

/-- The slopes are steep at middle height. -/
private theorem exists_le_abs {l : ℝ} (hl : l ∈ Ioo 0 K) :
    ∃ η > 0, 4 * η ≤ l ∧ l + 2 * η < K ∧
      ∀ s, 1 / 4 ≤ s → k s ∈ Icc (l / 2) (l + 2 * η) → 4 * η ≤ |2 * s * deriv k s| := by
  have hk' := hk.continuous_deriv
  obtain ⟨hl0, hlK⟩ := hl
  obtain ⟨m, hm, h⟩ := (isCompact_Icc.inter_right (isClosed_Icc.preimage hk.contDiff.continuous)
    : IsCompact (Icc (1 / 4 : ℝ) 1 ∩ k ⁻¹' Icc (l / 2) ((l + K) / 2))).exists_forall_le'
    (f := fun s => |2 * s * deriv k s|) (by fun_prop) (a := 0) (fun s hs => by
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hs
      refine abs_pos.2 (mul_ne_zero (by linarith) ?_)
      rcases lt_trichotomy s (1 / 2) with h | rfl | h
      · exact (hk.deriv_pos s h).ne'
      · rw [hk.apply_half] at h4
        linarith
      · refine (hk.deriv_neg s ⟨h, h2.lt_of_ne ?_⟩).ne
        rintro rfl
        rw [hk.eq_zero 1 le_rfl] at h3
        linarith)
  obtain ⟨η, hη, h'⟩ := exists_between (lt_min (by positivity : 0 < m / 4)
    (lt_min (by positivity : 0 < l / 4) (by linarith : 0 < (K - l) / 4)))
  simp only [lt_min_iff] at h'
  refine ⟨η, hη, by linarith, by linarith, fun s hs h1 => ?_⟩
  have h2 : s ≤ 1 := by
    by_contra! h2
    linarith [h1.1, hk.eq_zero s h2.le]
  linarith [h s ⟨⟨hs, h2⟩, h1.1, h1.2.trans (by linarith)⟩]

end MonopoleFloer.IsHillProfile

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {k : ℝ → ℝ} {C K : ℝ} (hk : IsHillProfile k C K)
include hk

/-- On the inner slope, small variations of the radius decay. -/
theorem exists_forall_le_hillRate {s₁ s₂ : ℝ} (h₁ : 0 < s₁) (h₂ : s₂ < 1 / 2) :
    ∃ ε > 0, ∃ M, ∀ δ > 0, ∀ {Λ r : ℝ → ℝ}, Continuous Λ → IsRadiusOn k δ Λ univ r →
      (∀ t, r t ^ 2 / δ ^ 2 ∈ Icc s₁ s₂) → ∃ A : ℝ → ℝ, ContDiff ℝ 1 A ∧ (∀ t, |A t| ≤ M) ∧
        ∀ t, ε ≤ Λ t + hillRate k (r t ^ 2 / δ ^ 2) + deriv A t := by
  have hk' := hk.continuous_deriv
  obtain ⟨ε, hε, h⟩ := isCompact_Icc.exists_forall_le' (f := fun s => 2 * s * deriv k s)
    (by fun_prop) (fun s (hs : s ∈ Icc s₁ s₂) => mul_pos (by linarith [hs.1] : 0 < 2 * s)
      (hk.deriv_pos s (hs.2.trans_lt h₂)))
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (f := fun s => Real.log s / 2)
    (s := Icc s₁ s₂) ((Real.continuousOn_log.mono fun s hs => (h₁.trans_le hs.1).ne').div_const 2)
  refine ⟨ε, hε, M, fun δ hδ Λ r hΛ hr => ?_⟩
  obtain ⟨s, hrs, hs0, hs'⟩ := hr.exists_hasDerivAt hδ
  simp only [hrs]
  intro hs
  have hA (t : ℝ) : HasDerivAt (fun t => Real.log (s t) / 2) (-(Λ t + k (s t))) t :=
    (((hs' t).log (hs0 t).ne').div_const 2).congr_deriv (by field_simp [(hs0 t).ne'])
  refine ⟨_, contDiff_one_of_hasDerivAt hA (hΛ.add (hk.contDiff.continuous.comp
    (continuous_iff_continuousAt.2 fun t => (hs' t).continuousAt))).neg, fun t => hM _ (hs t),
      fun t => ?_⟩
  rw [(hA t).deriv, hillRate]
  linarith [h _ (hs t)]

/-- Over the hill to the inner slope. -/
theorem exists_forall_le_hillRate_late {l : ℝ} (hl : l ∈ Ioo 0 C) :
    ∃ η > 0, ∃ ε > 0, ∃ M, ∀ δ > 0, ∀ {Λ r : ℝ → ℝ}, Continuous Λ → IsRadiusOn k δ Λ univ r →
      ∀ t₀, 1 ≤ r t₀ ^ 2 / δ ^ 2 → (∀ t, t₀ ≤ t → |Λ t - l| ≤ η) →
        ∃ A : ℝ → ℝ, ContDiff ℝ 1 A ∧ (∀ t, |A t| ≤ M) ∧
          ∀ t, t₀ ≤ t → ε ≤ l + hillRate k (r t ^ 2 / δ ^ 2) + deriv A t := by
  have hl0 := hl.1
  have hk0 := hk.contDiff.continuous
  have hk' := hk.continuous_deriv
  have hK := hk.pos
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1)
    (f := fun s => 2 * s * deriv k s) (by fun_prop)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 ⟨le_rfl, zero_le_one⟩)
  obtain ⟨m, hm, hmS⟩ := (isCompact_Icc.inter_right (isClosed_le hk0 continuous_const)
    : IsCompact (Icc (1 / 4 : ℝ) (1 / 2) ∩ {s | k s ≤ -l / 2})).exists_forall_le'
    (f := fun s => 2 * s * deriv k s) (by fun_prop) (a := 0) (fun s hs => by
      refine mul_pos (by linarith [hs.1.1]) (hk.deriv_pos s (hs.1.2.lt_of_ne ?_))
      rintro rfl
      have h1 : k (1 / 2) ≤ -l / 2 := hs.2
      rw [hk.apply_half] at h1
      linarith)
  obtain ⟨d, hd, hd'⟩ : ∃ d > 0, 4 * (B + 1) * d = l ^ 3 :=
    ⟨l ^ 3 / (4 * (B + 1)), by positivity, by field_simp⟩
  obtain ⟨η, hη, h⟩ := exists_between (lt_min (lt_min (half_pos (sub_pos.2 hl.2))
    (by positivity : 0 < l / 4)) (lt_min (by positivity : 0 < d / (l + K))
      (by positivity : 0 < m * d / (4 * (l ^ 2 + d)) / 2)))
  simp only [lt_min_iff, lt_div_iff₀ (by positivity : 0 < l + K)] at h
  obtain ⟨⟨hη1, hη2⟩, hη3, hη4⟩ := h
  have hc : Continuous fun s => Real.log ((l + k s) ^ 2 + d) / 2 :=
    (Continuous.log (by fun_prop) fun s => by positivity).div_const 2
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1) hc.continuousOn
  refine ⟨η, hη, min (l / 2) (m * d / (4 * (l ^ 2 + d))), by positivity, M,
    fun δ hδ Λ r hΛ hr t₀ => ?_⟩
  obtain ⟨s, hrs, hs0, hs'⟩ := hr.exists_hasDerivAt hδ
  simp only [hrs]
  intro h0 ht₀
  have hsc : Continuous s := continuous_iff_continuousAt.2 fun t => (hs' t).continuousAt
  have hks (t : ℝ) : HasDerivAt (fun t => k (s t))
      (deriv k (s t) * -(2 * s t * (Λ t + k (s t)))) t :=
    ((hk.contDiff.differentiable (by simp)).differentiableAt.hasDerivAt).comp t (hs' t)
  have hA (t : ℝ) : HasDerivAt (fun t => Real.log ((l + k (s t)) ^ 2 + d) / 2)
      (-((l + k (s t)) * (2 * s t * deriv k (s t)) * (Λ t + k (s t)) /
        ((l + k (s t)) ^ 2 + d))) t := by
    refine ((((((hks t).const_add l).fun_pow 2).add_const d).log (by positivity)).div_const
      2).congr_deriv ?_
    push_cast
    ring
  -- the paths do not go down further than to the zero of `l + k`
  have h1 {t : ℝ} (ht : t₀ ≤ t) : -(2 * η) ≤ l + k (s t) := by
    have h2 := image_le_of_deriv_right_lt_deriv_boundary (f := fun t => -k (s t)) (a := t₀) (b := t)
      (f' := fun t => -(deriv k (s t) * -(2 * s t * (Λ t + k (s t)))))
      (hk0.comp hsc).neg.continuousOn (fun x _ => (hks x).hasDerivWithinAt.neg)
      (B := fun _ => l + 2 * η) (B' := fun _ => 0)
      (by linarith [hk.nonneg ((by norm_num : (1 / 2 : ℝ) ≤ 1).trans h0)])
      (fun x => hasDerivAt_const x _) (fun x hx h => ?_) ⟨ht, le_rfl⟩
    · linarith
    · have h3 : s x < 1 / 2 := by
        by_contra! h4
        linarith [hk.nonneg h4]
      have h4 : Λ x + k (s x) < 0 := by linarith [(abs_le.1 (ht₀ x hx.1)).2]
      linarith [mul_neg_of_pos_of_neg (mul_pos (hs0 x) (hk.deriv_pos _ h3)) h4]
  refine ⟨_, contDiff_one_of_hasDerivAt hA ?_, fun t => ?_, fun t ht => ?_⟩
  · exact (((continuous_const.add (hk0.comp hsc)).mul ((hsc.const_mul 2).mul (hk'.comp hsc))).mul
      (hΛ.add (hk0.comp hsc))).div (by fun_prop) (fun t => by positivity) |>.neg
  · rcases le_total (s t) 1 with h | h
    · exact hM _ ⟨(hs0 t).le, h⟩
    · simpa only [hk.eq_zero _ h, hk.eq_zero 1 le_rfl, Real.norm_eq_abs] using
        hM 1 ⟨zero_le_one, le_rfl⟩
  obtain ⟨hy1, hy2⟩ := abs_le.1 (ht₀ t ht)
  have hw := h1 ht
  have hw' : l + k (s t) ≤ l + K := by linarith [hk.apply_le (s t)]
  rw [(hA t).deriv, hillRate]
  rw [show l + (k (s t) + 2 * s t * deriv k (s t)) + -((l + k (s t)) * (2 * s t * deriv k (s t)) *
      (Λ t + k (s t)) / ((l + k (s t)) ^ 2 + d)) = l + k (s t) + 2 * s t * deriv k (s t) *
        ((d - (l + k (s t)) * (Λ t - l)) / ((l + k (s t)) ^ 2 + d)) by field_simp; ring]
  have h2 (h : l / 2 ≤ l + k (s t)) : |(l + k (s t)) * (Λ t - l)| ≤ d := by
    rw [abs_mul, abs_of_nonneg (by linarith)]
    exact (mul_le_mul hw' (ht₀ t ht) (abs_nonneg _) (by positivity)).trans (by linarith)
  have h3 (h : l / 2 ≤ l + k (s t)) :
      0 ≤ (d - (l + k (s t)) * (Λ t - l)) / ((l + k (s t)) ^ 2 + d) :=
    div_nonneg (by linarith [(abs_le.1 (h2 h)).2]) (by positivity)
  rcases le_total (1 / 2) (s t) with hs | hs
  · refine (min_le_left _ _).trans ?_
    have h4 := hk.nonneg hs
    have h5 : -B ≤ 2 * s t * deriv k (s t) := by
      rcases le_total (s t) 1 with h | h
      · exact (abs_le.1 (hB _ ⟨(hs0 t).le, h⟩)).1
      · rw [hk.deriv_eq_zero h, mul_zero]
        linarith
    have h6 : (d - (l + k (s t)) * (Λ t - l)) / ((l + k (s t)) ^ 2 + d) ≤ 2 * d / l ^ 2 :=
      div_le_div₀ (by positivity) (by linarith [(abs_le.1 (h2 (by linarith))).1]) (by positivity)
        (by linarith [pow_le_pow_left₀ hl0.le (by linarith : l ≤ l + k (s t)) 2])
    have h7 : B * (2 * d / l ^ 2) ≤ l / 2 := by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      linarith
    linarith [mul_le_mul_of_nonneg_right h5 (h3 (by linarith)), mul_le_mul_of_nonneg_left h6 hB0]
  rcases le_total (l / 2) (l + k (s t)) with h | h
  · exact (min_le_left _ _).trans (h.trans (le_add_of_nonneg_right
      (mul_nonneg (mul_nonneg (by linarith [hs0 t]) (hk.deriv_nonneg hs)) (h3 h))))
  · refine (min_le_right _ _).trans ?_
    have h4 : 1 / 4 ≤ s t := by
      by_contra! h4
      have h5 := hk.strictMonoOn hs (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2) h4
      rw [hk.apply_quarter] at h5
      linarith
    have h5 := hmS (s t) ⟨⟨h4, hs⟩, show k (s t) ≤ -l / 2 by linarith⟩
    have h6 : |(l + k (s t)) * (Λ t - l)| ≤ d / 2 := by
      rw [abs_mul]
      exact (mul_le_mul (abs_le.2 ⟨by linarith, h⟩) (ht₀ t ht) (abs_nonneg _)
        (by positivity)).trans (by linarith [mul_pos hη hK])
    have h6 : d / 2 / (l ^ 2 + d) ≤ (d - (l + k (s t)) * (Λ t - l)) / ((l + k (s t)) ^ 2 + d) :=
      div_le_div₀ (by linarith [(abs_le.1 h6).2]) (by linarith [(abs_le.1 h6).2]) (by positivity)
        (by linarith [sq_le_sq' (by linarith : -l ≤ l + k (s t)) (by linarith)])
    have h7 := mul_le_mul h5 h6 (by positivity) (hm.le.trans h5)
    have h8 : m * (d / 2 / (l ^ 2 + d)) = 2 * (m * d / (4 * (l ^ 2 + d))) := by field_simp; ring
    linarith

/-- Away from the outer slope. -/
theorem exists_forall_hillRate_le {l : ℝ} (hl : l ∈ Ioo 0 K) :
    ∃ η > 0, ∃ ε > 0, ∀ δ > 0, ∀ {Λ r : ℝ → ℝ}, Continuous Λ → IsRadiusOn k δ Λ univ r →
      ∀ t₀, 1 ≤ r t₀ ^ 2 / δ ^ 2 → (∀ t, t ≤ t₀ → |Λ t + l| ≤ η) →
        ∀ t, t ≤ t₀ → hillRate k (r t ^ 2 / δ ^ 2) - l ≤ -ε := by
  have hl0 := hl.1
  obtain ⟨η, hη, hη1, hη2, hS⟩ := hk.exists_le_abs hl
  obtain ⟨s₀, ⟨hs₀, hs₁⟩, hs₂, -, hs₃⟩ := hk.exists_falling ⟨by linarith, hη2⟩
  refine ⟨η, hη, 2 * η, by positivity, fun δ hδ Λ r _ hr t₀ => ?_⟩
  obtain ⟨s, hrs, hs0, hs'⟩ := hr.exists_hasDerivAt hδ
  simp only [hrs]
  intro h0 ht₀ t ht
  have h1 : s₀ < s t := by
    by_contra! h
    refine (hs₁.trans_le h0).not_ge (image_le_of_deriv_right_lt_deriv_boundary (f := s) (a := t)
      (b := t₀) (fun x _ => (hs' x).continuousAt.continuousWithinAt)
      (fun x _ => (hs' x).hasDerivWithinAt) (B := fun _ => s₀) (B' := fun _ => 0) h
      (fun x => hasDerivAt_const x _) (fun x hx h => ?_) ⟨ht, le_rfl⟩)
    have h3 : 0 < Λ x + k (s x) := by
      rw [h, hs₂]
      linarith [(abs_le.1 (ht₀ x hx.2.le)).1]
    linarith [mul_pos (hs0 x) h3]
  have h2 := mul_nonpos_of_nonneg_of_nonpos (by linarith [hs0 t] : 0 ≤ 2 * s t)
    (hk.deriv_nonpos (hs₀.trans h1).le)
  rw [hillRate]
  rcases le_total (l / 2) (k (s t)) with h | h
  · have h4 := hS (s t) (by linarith) ⟨h, (hs₃ _ h1).le⟩
    rw [abs_of_nonpos h2] at h4
    linarith [hs₃ _ h1]
  · linarith

/-- Over the top. -/
theorem exists_forall_hillRate {l : ℝ} (hl : l ∈ Ioo 0 K) (hC : 0 ≤ C) :
    ∃ η > 0, ∃ ε > 0, ∃ T > 0, ∀ δ > 0, ∀ {Λ r : ℝ → ℝ}, Continuous Λ → IsRadiusOn k δ Λ univ r →
      r 0 ^ 2 / δ ^ 2 = 1 / 2 → (∀ t, |Λ t + l| ≤ η) →
        (∀ t, T ≤ t → ε ≤ hillRate k (r t ^ 2 / δ ^ 2) - l) ∧
        (∀ t, t ≤ -T → hillRate k (r t ^ 2 / δ ^ 2) - l ≤ -ε) ∧
        ∀ t, |t| ≤ T⁻¹ → deriv r t < 0 := by
  have hl0 := hl.1
  obtain ⟨η, hη, hη1, hη2, hS⟩ := hk.exists_le_abs hl
  obtain ⟨a, ⟨ha1, ha2⟩, ha, -⟩ := hk.exists_rising (⟨by linarith, hη2⟩ : _ ∧ l + 2 * η < K)
  obtain ⟨a', ⟨ha1', ha2'⟩, ha', -⟩ :=
    hk.exists_rising (⟨by linarith, by linarith⟩ : _ ∧ l - 2 * η < K)
  obtain ⟨b, ⟨hb1, hb2⟩, hb, -⟩ := hk.exists_falling (⟨by linarith, hη2⟩ : _ ∧ l + 2 * η < K)
  obtain ⟨b', ⟨hb1', hb2'⟩, hb', -⟩ :=
    hk.exists_falling (⟨by linarith, by linarith⟩ : _ ∧ l - 2 * η < K)
  obtain ⟨T, hT'⟩ := exists_gt
    (max (2 / η) (max (2 * (η + K) / (1 / 2 - a)) (2 * (η + K) / (b - 1 / 2))))
  have hT : 0 < T := (by positivity : 0 < 2 / η).trans ((le_max_left _ _).trans_lt hT')
  simp only [max_lt_iff, div_lt_iff₀ hη, div_lt_iff₀ (sub_pos.2 ha2),
    div_lt_iff₀ (sub_pos.2 hb1)] at hT'
  obtain ⟨hT1, hT2, hT3⟩ := hT'
  refine ⟨η, hη, 2 * η, by positivity, T, hT, fun δ hδ Λ r _ hr => ?_⟩
  obtain ⟨s, hrs, hs0, hs'⟩ := hr.exists_hasDerivAt hδ
  simp only [hrs]
  intro h0 hΛl
  have hm1 := hk.strictMonoOn.monotoneOn
  have hm2 := hk.strictAntiOn.antitoneOn
  have h3 {t : ℝ} (ht : 0 ≤ t) := min_le_and_le_of_hasDerivAt (f := fun t => 1 / 2 - s t)
    (f' := fun t => 2 * s t * (Λ t + k (s t))) (a := 1 / 2 - a) (b := 1 / 2 - a') (c := η / 4)
    (fun t _ => ((hs' t).const_sub (1 / 2)).congr_deriv (neg_neg _)) (by simp [h0]) (by linarith)
    (by linarith) (by positivity) (fun t _ h => by
      have h4 := hm1 ha2.le (by linarith [h.1] : s t ≤ 1 / 2) (by linarith [h.2])
      exact (by linarith : η / 4 < 1 / 2 * η).trans_le (mul_le_mul (by linarith [h.2])
        (by linarith [(abs_le.1 (hΛl t)).1]) hη.le (by linarith [hs0 t]))) (fun t _ h => by
      have h4 : s t = a' := by linarith
      have h5 : Λ t + k (s t) < 0 := by
        rw [h4, ha']
        linarith [(abs_le.1 (hΛl t)).2]
      linarith [mul_neg_of_pos_of_neg (hs0 t) h5]) ht
  have h4 {t : ℝ} (ht : 0 ≤ t) := min_le_and_le_of_hasDerivAt (f := fun t => s (-t) - 1 / 2)
    (f' := fun t => 2 * s (-t) * (Λ (-t) + k (s (-t)))) (a := b - 1 / 2) (b := b' - 1 / 2)
    (c := η / 4) (fun t _ => (((hs' (-t)).comp t (hasDerivAt_neg t)).sub_const
      (1 / 2)).congr_deriv (by ring)) (by simp [h0]) (by linarith)
    (by linarith) (by positivity) (fun t _ h => by
      have h4 := hm2 (show s (-t) ∈ Icc _ _ from ⟨by linarith [h.1], by linarith [h.2]⟩)
        ⟨hb1.le, hb2.le⟩ (by linarith [h.2])
      exact (by linarith : η / 4 < 1 / 2 * η).trans_le (mul_le_mul (by linarith [h.1])
        (by linarith [(abs_le.1 (hΛl (-t))).1]) hη.le (by linarith [hs0 (-t)]))) (fun t _ h => by
      have h4 : s (-t) = b' := by linarith
      have h5 : Λ (-t) + k (s (-t)) < 0 := by
        rw [h4, hb']
        linarith [(abs_le.1 (hΛl (-t))).2]
      linarith [mul_neg_of_pos_of_neg (hs0 (-t)) h5]) ht
  refine ⟨fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · obtain ⟨h5, h6⟩ := h3 (hT.le.trans ht)
    rw [min_eq_right (by linarith [mul_le_mul_of_nonneg_right ht hη.le])] at h5
    have h7 : s t ≤ 1 / 2 := by linarith
    have h8 := hm1 h7 ha2.le (by linarith)
    have h9 := hm1 ha2'.le h7 (by linarith)
    have h10 := hS (s t) (by linarith) ⟨by linarith, by linarith⟩
    rw [abs_of_nonneg (mul_nonneg (by linarith) (hk.deriv_nonneg h7))] at h10
    rw [hillRate]
    linarith
  · obtain ⟨h5, h6⟩ := h4 (by linarith : 0 ≤ -t)
    rw [neg_neg] at h5 h6
    rw [min_eq_right (by linarith [mul_le_mul_of_nonneg_right ht hη.le])] at h5
    have h7 : s t ∈ Icc (1 / 2) 1 := ⟨by linarith, by linarith⟩
    have h8 := hm2 ⟨hb1.le, hb2.le⟩ h7 (by linarith)
    have h9 := hm2 h7 ⟨hb1'.le, hb2'.le⟩ (by linarith)
    have h10 := hS (s t) (by linarith) ⟨by linarith, by linarith⟩
    rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by linarith) (hk.deriv_nonpos h7.1))] at h10
    rw [hillRate]
    linarith
  · have h5 (x : ℝ) : ‖-(2 * s x * (Λ x + k (s x)))‖ ≤ 2 * (η + K) := by
      have h6 := hk.apply_le (s x)
      have h7 : s x ≤ 1 ∧ 0 ≤ k (s x) := by
        rcases le_total 0 x with hx | hx
        · obtain ⟨h7, h8⟩ := h3 hx
          have h9 : 0 ≤ min (η / 4 * x) (1 / 2 - a) := le_min (by positivity) (by linarith)
          have h10 := hm1 ha2'.le (by linarith : s x ≤ 1 / 2) (by linarith)
          exact ⟨by linarith, by linarith⟩
        · obtain ⟨h7, h8⟩ := h4 (neg_nonneg.2 hx)
          rw [neg_neg] at h7 h8
          have h9 : 0 ≤ min (η / 4 * -x) (b - 1 / 2) :=
            le_min (mul_nonneg (by positivity) (neg_nonneg.2 hx)) (by linarith)
          exact ⟨by linarith, hk.nonneg (by linarith)⟩
      rw [norm_neg, norm_mul, Real.norm_of_nonneg (by linarith [hs0 x])]
      refine mul_le_mul (by linarith) (abs_le.2 ⟨?_, ?_⟩) (norm_nonneg _) (by norm_num)
      all_goals linarith [abs_le.1 (hΛl x)]
    have h6 := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x _ => (hs' x).hasDerivWithinAt) (fun x _ => h5 x) (mem_univ 0) (mem_univ t)
    rw [h0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at h6
    have h7 {c : ℝ} (hc : 0 < c) (h : 2 * (η + K) < T * c) : |s t - 1 / 2| ≤ c :=
      calc |s t - 1 / 2| ≤ 2 * (η + K) * |t| := h6
        _ ≤ T * c * T⁻¹ := mul_le_mul h.le ht (abs_nonneg t) (by positivity)
        _ = c := by field_simp
    obtain ⟨h8, -⟩ := abs_le.1 (h7 (sub_pos.2 ha2) hT2)
    obtain ⟨-, h9⟩ := abs_le.1 (h7 (sub_pos.2 hb1) hT3)
    have h10 : l + 2 * η ≤ k (s t) := by
      rcases le_total (s t) (1 / 2) with h | h
      · exact ha ▸ hm1 ha2.le h (by linarith)
      · exact hb ▸ hm2 ⟨h, by linarith⟩ ⟨hb1.le, hb2.le⟩ (by linarith)
    rw [(hasDerivWithinAt_univ.1 (hr.hasDerivWithinAt t (mem_univ t))).deriv, hrs]
    exact mul_neg_of_neg_of_pos (by linarith [abs_le.1 (hΛl t)]) (hr.pos t (mem_univ t))

end FurtherProofs.MonopoleKnot.SliceDatum
