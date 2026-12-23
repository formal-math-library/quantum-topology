/-
The zeros of solutions near a flat ray at half the scale.
-/
import Canon.Lemmas.SeibergWitten.FlatRay.ThickSolution
import Canon.Lemmas.SeibergWitten.MovingField.AwayFromZeros
import Canon.Lemmas.SeibergWitten.MovingField.Confinement

/-!
# The zeros at half the scale

Consider a solution near a flat ray whose zeros are at most at the distance one from the ray. If the
disc is large and the field along the ray is small, then the zeros are at most at half this
distance.

## Main result

* `SeibergWitten.FlatRay.exists_norm_sub_half_le`
-/

open Complex EmbeddedContact MeasureTheory Metric SeibergWitten.MovingField SeibergWitten.ZeroLine
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.FlatRay

/-- The field of a spinor compared with that of the vacuum. -/
private theorem four_mul_norm_sub_sq_le {s t α β : ℂ × ℂ → ℂ} {p : ℂ × ℂ} :
    4 * ‖conj (α p) * β p - conj (s p) * t p‖ ^ 2 ≤
      defect s t α β p ^ 2 + 4 * ‖secondPart s t α β p‖ ^ 2 := by
  have h : defect s t α β p ^ 2 + 4 * ‖secondPart s t α β p‖ ^ 2 -
      4 * ‖conj (α p) * β p - conj (s p) * t p‖ ^ 2 =
        (‖α p‖ ^ 2 - ‖β p‖ ^ 2 - (‖s p‖ ^ 2 - ‖t p‖ ^ 2)) ^ 2 := by
    simp only [defect, secondPart, ← normSq_eq_norm_sq, normSq_apply]
    simp
    ring
  linarith [sq_nonneg (‖α p‖ ^ 2 - ‖β p‖ ^ 2 - (‖s p‖ ^ 2 - ‖t p‖ ^ 2))]

variable {δ L : ℝ} {k : ℝ → ℝ} {p : ℂ × ℂ}

/-- The component of the field across the ray. -/
private theorem norm_raySnd_sub_le (hk : IsFlatProfile δ L k) (hp : ‖p.1‖ < L) :
    ‖raySnd k p - -(I / 2) * conj p.2‖ ≤ δ / 2 * ‖p.2‖ := by
  have h1 := hk.abs_iteratedDeriv_le p.1.im ((abs_im_le_norm _).trans_lt hp) 1 (by norm_num)
  rw [iteratedDeriv_one] at h1
  have h2 : raySnd k p - -(I / 2) * conj p.2 = I / 2 * (deriv k p.1.im * p.2.re : ℝ) := by
    rw [raySnd]
    ring
  rw [h2, norm_mul, norm_div, norm_I, norm_real, Real.norm_eq_abs, abs_mul, RCLike.norm_ofNat]
  have h3 := mul_le_mul h1 (abs_re_le_norm p.2) (abs_nonneg _) ((abs_nonneg _).trans h1)
  linarith

/-- The derivatives of the field. -/
private theorem fderiv_ray_le (hk : IsFlatProfile δ L k) (hp : ‖p.1‖ < L) (hp2 : ‖p.2‖ < 2)
    (x : ℂ × ℂ) : |fderiv ℝ (rayFst k) p x| ≤ δ * ‖x‖ ∧
      ‖fderiv ℝ (raySnd k) p x - -(I / 2) * conj x.2‖ ≤ 3 / 2 * δ * ‖x‖ := by
  have h0 (n : ℕ) (hn : n ≤ 4) :=
    hk.abs_iteratedDeriv_le p.1.im ((abs_im_le_norm _).trans_lt hp) n hn
  have h1 := h0 1 (by norm_num)
  have h2 := h0 2 (by norm_num)
  rw [iteratedDeriv_one] at h1
  rw [iteratedDeriv_succ, iteratedDeriv_one] at h2
  have hd {f : ℝ → ℝ} (hf : Differentiable ℝ f) :
      HasFDerivAt (fun q : ℂ × ℂ => f q.1.im) (deriv f p.1.im • imCLM ∘L .fst ℝ ℂ ℂ) p :=
    (hf p.1.im).hasDerivAt.comp_hasFDerivAt p (imCLM ∘L .fst ℝ ℂ ℂ).hasFDerivAt
  have hx1 := (abs_im_le_norm x.1).trans (norm_fst_le x)
  have hx2 := (abs_re_le_norm x.2).trans (norm_snd_le x)
  constructor
  · have h3 := (hd (hk.contDiff.differentiable (by simp))).fderiv
    rw [show rayFst k = fun q => k q.1.im from rfl, h3]
    change |deriv k p.1.im * x.1.im| ≤ _
    rw [abs_mul]
    exact mul_le_mul h1 hx1 (abs_nonneg _) ((abs_nonneg _).trans h1)
  · have hk' : ContDiff ℝ ∞ (deriv k) := (contDiff_infty_iff_deriv.1 hk.contDiff).2
    have h3 := ((conjCLE.toContinuousLinearMap ∘L .snd ℝ ℂ ℂ).hasFDerivAt (x := p)).sub
      (ofRealCLM.hasFDerivAt.comp p ((hd (hk'.differentiable (by simp))).mul
        (reCLM ∘L .snd ℝ ℂ ℂ).hasFDerivAt))
    have h4 := (h3.const_mul (-(I / 2))).fderiv
    have h5 : fderiv ℝ (raySnd k) p x - -(I / 2) * conj x.2 =
        I / 2 * (deriv k p.1.im * x.2.re + p.2.re * (deriv (deriv k) p.1.im * x.1.im) : ℝ) := by
      refine (congrArg (fun L : ℂ × ℂ →L[ℝ] ℂ => L x - -(I / 2) * conj x.2) h4).trans ?_
      simp
      ring
    rw [h5, norm_mul, norm_div, norm_I, norm_real, Real.norm_eq_abs, RCLike.norm_ofNat]
    have h6 := mul_le_mul h1 hx2 (abs_nonneg _) ((abs_nonneg _).trans h1)
    have h7 := mul_le_mul ((abs_re_le_norm p.2).trans hp2.le) (mul_le_mul h2 hx1 (abs_nonneg _)
      ((abs_nonneg _).trans h2)) (by positivity) zero_le_two
    have h8 := abs_add_le (deriv k p.1.im * x.2.re) (p.2.re * (deriv (deriv k) p.1.im * x.1.im))
    rw [abs_mul, abs_mul, abs_mul] at h8
    linarith

/-- Solutions with bounded mass about another point. -/
private theorem exists_isThickSolution_comp_add (D : ℝ) : ∃ D' : ℝ, ∀ {κ : ℝ} {U : Set (ℂ × ℂ)}
    {s t α β : ℂ × ℂ → ℂ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} (q : ℂ × ℂ), IsThickSolution s t α β A D κ U →
      IsThickSolution (fun x => s (q + x)) (fun x => t (q + x)) (fun x => α (q + x))
        (fun x => β (q + x)) (fun x => A (q + x)) D' κ ((fun x => q + x) ⁻¹' U) := by
  obtain ⟨D', h⟩ := exists_isThickSolution_comp_turn D one_pos
  refine ⟨D', fun {κ U s t α β A} q hT => ?_⟩
  have h1 : turn 1 0 = .id ℝ (ℂ × ℂ) := by
    ext <;> simp [turn_apply]
  simpa [h1] using h (a := 1) (b := 0) q (by simp) hT

/-- **The zeros at half the scale**. -/
theorem exists_norm_sub_half_le (D : ℝ) : ∃ L₀ : ℝ, ∀ L, L₀ ≤ L → ∃ δ K : ℝ, 0 < δ ∧ 0 < K ∧
    ∀ {κ : ℝ} {k : ℝ → ℝ} {α β : ℂ × ℂ → ℂ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {p : ℂ × ℂ}, K ≤ κ →
      IsFlatProfile δ L k → IsRaySolution D L κ k A α β → ‖p.1‖ ≤ L / 2 → 1 / 2 ≤ ‖p.2‖ →
        ‖p.2‖ ≤ 1 → ‖conj (α p) * β p - raySnd k p‖ ≤ ‖p.2‖ / 16 ∧ ‖p.2‖ / 8 ≤ ‖α p‖ ^ 2 := by
  obtain ⟨δ₁, R, hδ₁, hR, hc⟩ := exists_confinement 1 (m := -(I / 2)) (by simp)
  obtain ⟨D₁, hD₁⟩ := exists_isThickSolution D R (η := 1 / 8) (by norm_num)
  obtain ⟨D₂, hD₂⟩ := exists_isThickSolution_comp_add D₁
  obtain ⟨K₁, hK₁, hc⟩ := hc D₂
  obtain ⟨K₂, hK₂, hb⟩ := exists_le_of_half_le (max D₁ 8) (r := 1 / 16) (by norm_num)
  refine ⟨2 * (R + 2), fun L hL => ⟨min (1 / 100) (δ₁ / 2), K₁ + 64 * K₂ + 1, by positivity,
    by positivity, fun {κ k α β A p} hκ hk h hp h1 h2 => ?_⟩⟩
  have hk' : IsFlatProfile (1 / 100) L k :=
    ⟨hk.contDiff, fun t ht n hn => (hk.abs_iteratedDeriv_le t ht n hn).trans (min_le_left _ _)⟩
  have hk₁ : IsFlatProfile (δ₁ / 2) L k :=
    ⟨hk.contDiff, fun t ht n hn => (hk.abs_iteratedDeriv_le t ht n hn).trans (min_le_right _ _)⟩
  obtain ⟨s, t, hst, hT⟩ := hD₁ (by linarith) hk' h
  replace hT := hT p.1 (by linarith)
  have hL' {q : ℂ × ℂ} (hq : ‖q.1 - p.1‖ < R) : ‖q.1‖ < L := by
    linarith [norm_le_norm_add_norm_sub' q.1 p.1]
  -- away from the ray
  have h3 {q : ℂ × ℂ} (hq : ‖q.1 - p.1‖ < R) (hq1 : 1 ≤ ‖q.2‖) (hq2 : ‖q.2‖ < 2) :
      3 / 4 ≤ ‖firstPart s t α β q‖ ^ 2 := by
    have h4 : q ∈ ball (0 : ℂ) L ×ˢ ball (0 : ℂ) 2 :=
      ⟨mem_ball_zero_iff.2 (hL' hq), mem_ball_zero_iff.2 hq2⟩
    obtain ⟨h5, h6⟩ := hst q h4 (by linarith)
    exact hk'.le_norm_firstPart_sq (hL' hq) (by linarith) (h.le_norm_sq q h4 hq1).1 h5 h6
  -- near the ray
  have h4 {q : ℂ × ℂ} (hq : ‖q.1 - p.1‖ < 1) (hq1 : 1 / 4 ≤ ‖q.2‖) (hq2 : ‖q.2‖ < 1) :
      3 / 4 ≤ ‖firstPart s t α β q‖ ^ 2 := by
    set b : ℂ × ℂ := (p.1, 0) with hb
    have hU : (fun x => b + x) ⁻¹' {q ∈ ball p.1 R ×ˢ ball 0 2 | 1 / 8 < ‖q.2‖} =
        {q | ‖q.1‖ < R ∧ 1 / 8 < ‖q.2‖ ∧ ‖q.2‖ < 2} := by
      ext q
      simp [hb]
      tauto
    have hT' := hD₂ b hT
    rw [hU] at hT'
    have h5 {x : ℂ × ℂ} (hx : ‖x.1‖ < R ∧ 1 / 8 < ‖x.2‖ ∧ ‖x.2‖ < 2) :
        ‖(b + x).1 - p.1‖ < R ∧ (b + x).2 = x.2 := by
      simpa [hb] using hx.1
    have h6 {x : ℂ × ℂ} (hx : ‖x.1‖ < R ∧ 1 / 8 < ‖x.2‖ ∧ ‖x.2‖ < 2) :=
      hst (b + x) ⟨mem_ball_zero_iff.2 (hL' (h5 hx).1), mem_ball_zero_iff.2
        ((h5 hx).2 ▸ hx.2.2)⟩ ((h5 hx).2 ▸ hx.2.1)
    have h7 := hc (κ := κ) (by linarith) hT' (fun x hx => ?_) (fun x hx hx1 => ?_) (q - b)
      (by simpa [hb] using hq) (by simpa [hb] using hq1) (by simpa [hb] using hq2)
    · simpa [firstPart] using h7
    · have h8 := hL' (h5 hx).1
      have h9 := (h5 hx).2
      have h10 {E : Type} {f g : ℂ × ℂ → E} (hfg : ∀ {x : ℂ × ℂ},
          (‖x.1‖ < R ∧ 1 / 8 < ‖x.2‖ ∧ ‖x.2‖ < 2) → f x = g x) : f =ᶠ[nhds x] g := by
        filter_upwards [hT'.isVacuumOn.isOpen.mem_nhds hx] with y hy using hfg hy
      rw [(h10 fun hx => (h6 hx).1).fderiv_eq, (h10 fun hx => (h6 hx).2).fderiv_eq,
        fderiv_comp_add_left, fderiv_comp_add_left]
      refine ⟨(congrArg abs (h6 hx).1).trans_le ((hk'.abs_rayFst_le h8).trans (by norm_num)), ?_,
        fun v => ?_⟩
      · have h11 := norm_raySnd_sub_le hk₁ h8
        rw [h9] at h11
        refine (congrArg (fun z => ‖z - -(I / 2) * conj x.2‖) (h6 hx).2).trans_le (h11.trans ?_)
        nlinarith [hx.2.2]
      · obtain ⟨h11, h12⟩ := fderiv_ray_le hk₁ h8 (h9 ▸ hx.2.2) v
        have h13 : 0 ≤ δ₁ * ‖v‖ := by positivity
        constructor <;> linarith
    · exact h3 (h5 hx).1 ((h5 hx).2 ▸ hx1) ((h5 hx).2 ▸ hx.2.2)
  have h5 : closedBall p (1 / 16) ⊆ {q ∈ ball p.1 R ×ˢ ball 0 2 | 1 / 8 < ‖q.2‖} ∧
      ∀ q ∈ closedBall p (1 / 16), 1 / 2 ≤ ‖firstPart s t α β q‖ ^ 2 := by
    have h6 {q : ℂ × ℂ} (hq : q ∈ closedBall p (1 / 16)) : ‖q.1 - p.1‖ ≤ 1 / 16 ∧
        1 / 4 ≤ ‖q.2‖ ∧ ‖q.2‖ < 2 := by
      rw [mem_closedBall_iff_norm] at hq
      have h7 := (norm_snd_le (q - p)).trans hq
      rw [Prod.snd_sub] at h7
      exact ⟨(norm_fst_le (q - p)).trans hq, by linarith [norm_le_norm_add_norm_sub q.2 p.2],
        by linarith [norm_le_norm_add_norm_sub' q.2 p.2]⟩
    refine ⟨fun q hq => ⟨⟨mem_ball_iff_norm.2 (by linarith [h6 hq]), mem_ball_zero_iff.2
      (h6 hq).2.2⟩, by linarith [h6 hq]⟩, fun q hq => ?_⟩
    rcases lt_or_ge ‖q.2‖ 1 with h7 | h7
    · linarith [h4 (by linarith [h6 hq]) (h6 hq).2.1 h7]
    · linarith [h3 (by linarith [h6 hq]) h7 (h6 hq).2.2]
  have hκ0 : 0 < κ := by linarith
  have h6 : p ∈ ball (0 : ℂ) L ×ˢ ball (0 : ℂ) 2 :=
    ⟨mem_ball_zero_iff.2 (by linarith), mem_ball_zero_iff.2 (by linarith)⟩
  obtain ⟨h7, h8, -⟩ := hb κ (by linarith) (hT.isVacuumOn.mono (le_max_left _ _)) hT.isSolutionOn
    (fun q hq => (h.sum_sq_le q ⟨mem_ball_zero_iff.2 (hL' (mem_ball_iff_norm.1 hq.1.1)),
      hq.1.2⟩).trans (by gcongr; exact le_max_right _ _)) h5.1 h5.2
  have h9 {x : ℝ} (hx : κ * x ≤ K₂) : x ≤ 1 / 64 := by
    by_contra! h10
    nlinarith
  replace h7 := abs_le.1 (h9 h7)
  obtain ⟨h10, h11⟩ := hst p h6 (by linarith)
  obtain ⟨h12, h13⟩ := hk'.norm_raySnd_bounds (p := p) (by linarith)
  have h14 : ‖conj (α p) * β p - raySnd k p‖ ≤ ‖p.2‖ / 16 := by
    have h15 := four_mul_norm_sub_sq_le (s := s) (t := t) (α := α) (β := β) (p := p)
    rw [h11] at h15
    refine le_of_sq_le_sq ?_ (by positivity)
    linarith [sq_le_sq' h7.1 h7.2, pow_le_pow_left₀ (norm_nonneg _) (h9 h8) 2,
      pow_le_pow_left₀ (by norm_num) (by linarith : 1 / 32 ≤ ‖p.2‖ / 16) 2]
  refine ⟨h14, ?_⟩
  have h15 : ‖s p‖ ^ 2 + ‖t p‖ ^ 2 ≤ 1 / 100 + 101 / 100 * ‖p.2‖ := by
    refine (Real.le_sqrt_of_sq_le (Eq.le ?_)).trans (hk'.rayLength_le (p := p) (by linarith))
    rw [← h10, ← h11, norm_mul, norm_conj]
    ring
  have h16 : 173 / 400 * ‖p.2‖ ≤ ‖conj (α p) * β p‖ := by
    linarith [norm_sub_norm_le (raySnd k p) (conj (α p) * β p),
      norm_sub_rev (raySnd k p) (conj (α p) * β p)]
  replace h16 := pow_le_pow_left₀ (by positivity) h16 2
  rw [norm_mul, norm_conj, mul_pow] at h16
  by_contra! h17
  have h18 : ‖β p‖ ^ 2 ≤ 107 / 100 * ‖p.2‖ := by
    rw [defect] at h7
    linarith [sq_nonneg ‖α p‖]
  linarith [mul_le_mul h17.le h18 (sq_nonneg _) (by positivity),
    pow_pos (by linarith : 0 < ‖p.2‖) 2]

end SeibergWitten.FlatRay
