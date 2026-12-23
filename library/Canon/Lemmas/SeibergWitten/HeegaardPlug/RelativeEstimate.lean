/-
One-forms near a moving curve are positive if they grow fast.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RelativeFar
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RelativeNear

/-!
# The growth that makes a one-form near a moving curve positive

A one-form vanishes on the surface of a moving curve. The surface is holomorphic for the field on
the curve. At some distance from the curve there is an error, which is at most a multiple of the
distance. So the derivative of the one-form is positive on complex lines, if the one-form grows fast
enough.

## Main result

* `SeibergWitten.HeegaardPlug.Guide.exists_isPositiveForm_near`
-/

open Complex Filter Set Topology
open scoped ComplexConjugate ContDiff Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The error in the equation of a surface with the derivatives `b` and `c`. -/
private def turnError (σ : ℝ) (ν : ℂ) (V : ℂ × ℝ) (b c : ℂ) : ℂ :=
  V.2 * quarterTurn ν c - quarterTurn ν V.1 - (conj V.1 * c).im * c -
    σ * ((conj V.1 * quarterTurn ν c).im + V.2) * b

/-- Coordinates in which a quarter turn is near that of the complex numbers. -/
private def rescale (g : ℝ) (a : ℂ) : ℂ := ⟨√g * a.re, a.im / √g⟩

private theorem re_quarterTurn (ν a : ℂ) :
    (quarterTurn ν a).re = a.re * ν.re - a.im / ν.im * (ν.re ^ 2 + 1) := by
  simp only [quarterTurn_eq, sub_re, smul_re, add_re, one_re, smul_eq_mul]
  ring

private theorem im_quarterTurn {ν : ℂ} (hν : ν.im ≠ 0) (a : ℂ) :
    (quarterTurn ν a).im = a.re * ν.im - a.im * ν.re := by
  simp only [quarterTurn_eq, sub_im, smul_im, add_im, one_im, smul_eq_mul]
  field_simp
  ring

private theorem rescale_quarterTurn {g : ℝ} (hg : 0 < g) {ν : ℂ} (hν : ν.im ≠ 0) (a : ℂ) :
    quarterTurn ⟨ν.re, ν.im / g⟩ (rescale g a) = rescale g (quarterTurn ν a) := by
  have h1 : √g ≠ 0 := (Real.sqrt_pos.2 hg).ne'
  have h2 : √g ^ 2 = g := Real.sq_sqrt hg.le
  apply Complex.ext
  · simp only [re_quarterTurn, rescale]
    field_simp
    rw [h2]
    ring
  · rw [im_quarterTurn (div_ne_zero hν hg.ne')]
    simp only [im_quarterTurn hν, rescale]
    field_simp
    rw [h2]
    ring

private theorem im_conj_mul_rescale {g : ℝ} (hg : 0 < g) (a b : ℂ) :
    (conj (rescale g a) * rescale g b).im = (conj a * b).im := by
  have h1 : √g ≠ 0 := (Real.sqrt_pos.2 hg).ne'
  simp [rescale]
  field_simp

private theorem turnError_rescale {g : ℝ} (hg : 0 < g) {ν : ℂ} (hν : ν.im ≠ 0) (σ : ℝ) (V : ℂ × ℝ)
    (b c : ℂ) : turnError σ ⟨ν.re, ν.im / g⟩ (rescale g V.1, V.2) (rescale g b) (rescale g c) =
      rescale g (turnError σ ν V b c) := by
  have h1 (r : ℝ) (a : ℂ) : (r : ℂ) * rescale g a = rescale g (r * a) := by
    apply Complex.ext <;> simp [rescale] <;> ring
  have h2 (a b : ℂ) : rescale g a - rescale g b = rescale g (a - b) := by
    apply Complex.ext <;> simp [rescale] <;> ring
  simp only [turnError, rescale_quarterTurn hg hν, im_conj_mul_rescale hg]
  rw [h1, h2, h1, h2, ← ofReal_add, ← ofReal_mul, h1, h2]

/-- If the surface is holomorphic, then there is no error. -/
private theorem turnError_eq_zero {σ r : ℝ} (hσ : σ = 1 ∨ σ = -1) {ν : ℂ} (hν : ν.im ≠ 0)
    {V : ℂ × ℝ} {b c : ℂ} (hr : r ≠ 0)
    (h : r • V = (c + σ * quarterTurn ν b, 1 - σ * (conj b * c).im)) : turnError σ ν V b c = 0 := by
  obtain ⟨⟨p, q⟩, v⟩ := V
  have h1 := congrArg (fun u : ℂ × ℝ => u.1.re) h
  have h2 := congrArg (fun u : ℂ × ℝ => u.1.im) h
  have h3 := congrArg (fun u : ℂ × ℝ => u.2) h
  simp only [Prod.smul_fst, Prod.smul_snd, smul_re, smul_im, smul_eq_mul, add_re, add_im, mul_re,
    mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, sub_zero, re_quarterTurn, im_quarterTurn hν,
    conj_re, conj_im] at h1 h2 h3
  rw [mul_comm, ← eq_div_iff hr] at h1 h2 h3
  subst h1 h2 h3
  apply Complex.ext
  · simp only [turnError, sub_re, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, zero_mul,
      add_zero, sub_zero, re_quarterTurn, im_quarterTurn hν, conj_re, conj_im, zero_re, mul_zero]
    field_simp
    rcases hσ with rfl | rfl <;> ring
  · simp only [turnError, sub_im, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, zero_mul,
      add_zero, sub_zero, re_quarterTurn, im_quarterTurn hν, conj_re, conj_im, zero_im, mul_zero]
    field_simp
    rcases hσ with rfl | rfl <;> ring

/-- The error is a Lipschitz function of the data. -/
private theorem exists_norm_turnError_le (σ R : ℝ) (hR : 0 < R) : ∃ M : ℝ, 0 ≤ M ∧
    ∀ x ∈ {x : ℂ × (ℂ × ℝ) × ℂ × ℂ | ‖x‖ ≤ R ∧ R⁻¹ ≤ x.1.im},
      ∀ y ∈ {x : ℂ × (ℂ × ℝ) × ℂ × ℂ | ‖x‖ ≤ R ∧ R⁻¹ ≤ x.1.im},
        ‖turnError σ x.1 x.2.1 x.2.2.1 x.2.2.2 - turnError σ y.1 y.2.1 y.2.2.1 y.2.2.2‖ ≤
          M * ‖x - y‖ := by
  set S := {x : ℂ × (ℂ × ℝ) × ℂ × ℂ | ‖x‖ ≤ R ∧ R⁻¹ ≤ x.1.im}
  have h1 : ContDiffOn ℝ ∞ (fun x : ℂ × (ℂ × ℝ) × ℂ × ℂ =>
      turnError σ x.1 x.2.1 x.2.2.1 x.2.2.2) S := by
    intro x hx
    have h2 : x.1.im ≠ 0 := ((inv_pos.2 hR).trans_le hx.2).ne'
    refine ContDiffAt.contDiffWithinAt ?_
    have h3 (a : ℂ × (ℂ × ℝ) × ℂ × ℂ → ℂ) (ha : ContDiffAt ℝ ∞ a x) :
        ContDiffAt ℝ ∞ (fun x => quarterTurn x.1 (a x)) x :=
      ContDiffAt.comp (g := fun p : ℂ × ℂ => quarterTurn p.1 p.2) x
        (contDiffAt_quarterTurn h2 (a x)) (contDiffAt_fst.prodMk ha)
    have h4 {a b : ℂ × (ℂ × ℝ) × ℂ × ℂ → ℂ} (ha : ContDiffAt ℝ ∞ a x) (hb : ContDiffAt ℝ ∞ b x) :
        ContDiffAt ℝ ∞ (fun x => (conj (a x) * b x).im) x :=
      imCLM.contDiff.contDiffAt.comp x ((conjCLE.contDiff.contDiffAt.comp x ha).mul hb)
    have h5 : ContDiffAt ℝ ∞ (fun x : ℂ × (ℂ × ℝ) × ℂ × ℂ => x.2.1) x := by fun_prop
    have h6 : ContDiffAt ℝ ∞ (fun x : ℂ × (ℂ × ℝ) × ℂ × ℂ => x.2.2) x := by fun_prop
    simp only [turnError, ← ofReal_add, ← real_smul, smul_mul_assoc]
    exact (((h5.snd.smul (h3 _ h6.snd)).sub (h3 _ h5.fst)).sub ((h4 h5.fst h6.snd).smul h6.snd)).sub
      ((((h4 h5.fst (h3 _ h6.snd)).add h5.snd).smul h6.fst).const_smul σ)
  have h2 : IsCompact S := by
    have h3 : S = Metric.closedBall 0 R ∩ {x | R⁻¹ ≤ x.1.im} := by
      ext x
      simp [S]
    rw [h3]
    exact (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const (by fun_prop))
  have h3 : Convex ℝ S := by
    have h3 : S = Metric.closedBall 0 R ∩ {x | R⁻¹ ≤ x.1.im} := by
      ext x
      simp [S]
    rw [h3]
    exact (convex_closedBall _ _).inter ((convex_Ici R⁻¹).is_linear_preimage
      (imCLM.comp (ContinuousLinearMap.fst ℝ ℂ _)).isLinear)
  obtain ⟨M, hM⟩ := h1.exists_lipschitzOnWith (by simp) h3 h2
  exact ⟨M, M.2, fun x hx y hy => hM.norm_sub_le hx hy⟩

variable {R g : ℝ} {ν : ℂ}

/-- The lengths given by `ν` are those in strips of the height `g`, up to a factor. -/
theorem turnSq_bounds (hg : 0 < g) (hR : 1 ≤ R)
    (hν : |ν.re| ≤ R ∧ ν.im ≤ R * g ∧ g ≤ R * ν.im) (a : ℂ) :
    turnSq ν (a, 0) ≤ 5 * R ^ 3 * (g * a.re ^ 2 + a.im ^ 2 / g) ∧
      g * a.re ^ 2 ≤ 5 * R ^ 3 * turnSq ν (a, 0) ∧ a.im ^ 2 ≤ ν.im * turnSq ν (a, 0) := by
  obtain ⟨h1, h2, h3⟩ := hν
  have h0 : 0 < ν.im := pos_of_mul_pos_right (hg.trans_le h3) (by linarith)
  have h4 : ν.re ^ 2 ≤ R ^ 2 := sq_le_sq' (abs_le.1 h1).1 (abs_le.1 h1).2
  have h5 : R ≤ R ^ 3 := le_self_pow₀ hR (by norm_num)
  have h6 : a.im ^ 2 / ν.im ≤ R * (a.im ^ 2 / g) := by
    rw [← mul_div_assoc, div_le_div_iff₀ h0 hg]
    nlinarith [sq_nonneg a.im]
  rw [turnSq_eq h0.ne']
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
  set X := a.re - ν.re / ν.im * a.im with hX
  have h7 : 0 ≤ a.im ^ 2 / ν.im := by positivity
  have h8 : 0 ≤ a.im ^ 2 / g := by positivity
  have h9 : ν.im * (ν.re / ν.im * a.im) ^ 2 = ν.re ^ 2 * (a.im ^ 2 / ν.im) := by
    field_simp
  refine ⟨?_, ?_, ?_⟩
  · have h10 : ν.im * X ^ 2 ≤ 2 * (ν.im * a.re ^ 2) + 2 * (ν.re ^ 2 * (a.im ^ 2 / ν.im)) := by
      rw [← h9]
      nlinarith [mul_nonneg h0.le (sq_nonneg (a.re + ν.re / ν.im * a.im))]
    have h11 : ν.im * a.re ^ 2 ≤ R ^ 3 * (g * a.re ^ 2) := by
      nlinarith [mul_nonneg hg.le (sq_nonneg a.re), sq_nonneg a.re]
    have h12 : ν.re ^ 2 * (a.im ^ 2 / ν.im) ≤ R ^ 3 * (a.im ^ 2 / g) := by
      calc ν.re ^ 2 * (a.im ^ 2 / ν.im) ≤ R ^ 2 * (R * (a.im ^ 2 / g)) :=
            mul_le_mul h4 h6 h7 (sq_nonneg R)
        _ = _ := by ring
    have h13 := mul_le_mul_of_nonneg_right h5 h8
    have h14 : 0 ≤ R ^ 3 * (g * a.re ^ 2) := by positivity
    have h15 : 0 ≤ R ^ 3 * (a.im ^ 2 / g) := by positivity
    linarith
  · have h10 : a.re ^ 2 ≤ 2 * X ^ 2 + 2 * (ν.re / ν.im * a.im) ^ 2 := by
      nlinarith [sq_nonneg (X - ν.re / ν.im * a.im)]
    have h11 : g * (ν.re / ν.im * a.im) ^ 2 ≤ R ^ 3 * (a.im ^ 2 / ν.im) := by
      calc g * (ν.re / ν.im * a.im) ^ 2 ≤ R * ν.im * (ν.re / ν.im * a.im) ^ 2 :=
            mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
        _ = R * (ν.re ^ 2 * (a.im ^ 2 / ν.im)) := by rw [mul_assoc, h9]
        _ ≤ R * (R ^ 2 * (a.im ^ 2 / ν.im)) := by gcongr
        _ = _ := by ring
    have h12 : g * X ^ 2 ≤ R ^ 3 * (ν.im * X ^ 2) := by
      calc g * X ^ 2 ≤ R * ν.im * X ^ 2 := mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
        _ = R * (ν.im * X ^ 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h5 (by positivity)
    have h13 : 0 ≤ R ^ 3 * (ν.im * X ^ 2) := by positivity
    have h14 : 0 ≤ R ^ 3 * (a.im ^ 2 / ν.im) := by positivity
    nlinarith
  · have h10 : ν.im * (a.im ^ 2 / ν.im) = a.im ^ 2 := by field_simp
    nlinarith [mul_nonneg h0.le (mul_nonneg h0.le (sq_nonneg X))]

private theorem norm_rescale_sq (hg : 0 < g) (a : ℂ) :
    ‖rescale g a‖ ^ 2 = g * a.re ^ 2 + a.im ^ 2 / g := by
  rw [Complex.sq_norm, normSq_apply]
  simp only [rescale]
  have h1 := Real.sq_sqrt hg.le
  have h2 : √g ≠ 0 := (Real.sqrt_pos.2 hg).ne'
  rw [← sq, ← sq, mul_pow, div_pow, h1]

private theorem norm_rescale_le (u : ℂ × ℝ) :
    ‖(rescale g u.1, u.2)‖ ≤ stripNorm g u := by
  have h1 : ‖rescale g u.1‖ ≤ √g * |u.1.re| + |u.1.im| / √g := by
    refine (norm_le_abs_re_add_abs_im _).trans_eq ?_
    simp [rescale, abs_mul, abs_div, abs_of_nonneg (Real.sqrt_nonneg g)]
  refine max_le (h1.trans ?_) ?_
  · exact le_add_of_nonneg_right (abs_nonneg _)
  · rw [Real.norm_eq_abs]
    exact le_add_of_nonneg_left ((norm_nonneg _).trans h1)

/-- **The error near a holomorphic surface** is at most a multiple of the distance. -/
private theorem exists_sqrt_turnSq_le {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hR : 1 ≤ R) : ∃ M : ℝ, 0 ≤ M ∧
    ∀ {g N r : ℝ} {ν ν₀ b b₀ c c₀ : ℂ} {V V₀ : ℂ × ℝ}, 0 < g →
      (|ν.re| ≤ R ∧ ν.im ≤ R * g ∧ g ≤ R * ν.im) → (|ν₀.re| ≤ R ∧ ν₀.im ≤ R * g ∧ g ≤ R * ν₀.im) →
      stripNorm g V ≤ R → stripNorm g V₀ ≤ R → stripNorm g (b, 0) ≤ R → stripNorm g (b₀, 0) ≤ R →
      stripNorm g (c, 0) ≤ R → stripNorm g (c₀, 0) ≤ R → r ≠ 0 →
      r • V₀ = (c₀ + σ * quarterTurn ν₀ b₀, 1 - σ * (conj b₀ * c₀).im) →
      |(ν - ν₀).re| ≤ N → |(ν - ν₀).im| ≤ N * g → stripNorm g (V - V₀) ≤ N →
      stripNorm g (b - b₀, 0) ≤ N → stripNorm g (c - c₀, 0) ≤ N →
        √(turnSq ν (turnError σ ν V b c, 0)) ≤ M * N := by
  obtain ⟨M, hM, h⟩ := exists_norm_turnError_le σ (2 * R) (by linarith)
  refine ⟨√(5 * R ^ 3) * (M * 2), by positivity, ?_⟩
  intro g N r ν ν₀ b b₀ c c₀ V V₀ hg hν hν₀ hV hV₀ hb hb₀ hc hc₀ hr h1 h2 h3 h4 h5 h6
  have hν0 : 0 < ν.im := pos_of_mul_pos_right (hg.trans_le hν.2.2) (by linarith)
  have hν0' : 0 < ν₀.im := pos_of_mul_pos_right (hg.trans_le hν₀.2.2) (by linarith)
  have h7 {ν b c : ℂ} {V : ℂ × ℝ} (hν : |ν.re| ≤ R ∧ ν.im ≤ R * g ∧ g ≤ R * ν.im)
      (hν0 : 0 < ν.im) (hV : stripNorm g V ≤ R) (hb : stripNorm g (b, 0) ≤ R)
      (hc : stripNorm g (c, 0) ≤ R) :
      ((⟨ν.re, ν.im / g⟩ : ℂ), (rescale g V.1, V.2), rescale g b, rescale g c) ∈
        {x : ℂ × (ℂ × ℝ) × ℂ × ℂ | ‖x‖ ≤ 2 * R ∧ (2 * R)⁻¹ ≤ x.1.im} := by
    have h8 {a : ℂ} (ha : stripNorm g (a, 0) ≤ R) : ‖rescale g a‖ ≤ 2 * R :=
      ((norm_fst_le (rescale g a, (0 : ℝ))).trans (norm_rescale_le (a, 0))).trans (by linarith)
    refine ⟨max_le ?_ (max_le ((norm_rescale_le V).trans (by linarith))
      (max_le (h8 hb) (h8 hc))), ?_⟩
    · refine (norm_le_abs_re_add_abs_im _).trans ?_
      dsimp only
      rw [abs_of_pos (div_pos hν0 hg)]
      have := (div_le_iff₀ hg).2 hν.2.1
      linarith [hν.1]
    · dsimp only
      rw [inv_le_comm₀ (by linarith) (by positivity), inv_div, div_le_iff₀ hν0]
      nlinarith [hν.2.2]
  have h8 := h _ (h7 hν hν0 hV hb hc) _ (h7 hν₀ hν0' hV₀ hb₀ hc₀)
  have hN : 0 ≤ N := (abs_nonneg _).trans h2
  have h9 (a b : ℂ) : rescale g a - rescale g b = rescale g (a - b) := by
    apply Complex.ext <;> simp [rescale] <;> ring
  have h10 {a : ℂ} (ha : stripNorm g (a, 0) ≤ N) : ‖rescale g a‖ ≤ 2 * N :=
    ((norm_fst_le (rescale g a, (0 : ℝ))).trans (norm_rescale_le (a, 0))).trans (by linarith)
  dsimp only at h8
  rw [turnError_rescale hg hν0.ne', turnError_rescale hg hν0'.ne',
    turnError_eq_zero hσ hν0'.ne' hr h1, show rescale g 0 = 0 by simp [rescale, Complex.ext_iff],
    sub_zero] at h8
  have h11 : ‖((⟨ν.re, ν.im / g⟩ : ℂ), (rescale g V.1, V.2), rescale g b, rescale g c) -
      ((⟨ν₀.re, ν₀.im / g⟩ : ℂ), (rescale g V₀.1, V₀.2), rescale g b₀, rescale g c₀)‖ ≤ 2 * N := by
    refine max_le ?_ (max_le ?_ (max_le ?_ ?_))
    · refine (norm_le_abs_re_add_abs_im _).trans ?_
      dsimp only [Prod.fst_sub, sub_re, sub_im] at h2 h3 ⊢
      rw [← sub_div, abs_div, abs_of_pos hg]
      have := (div_le_iff₀ hg).2 h3
      linarith
    · dsimp only [Prod.fst_sub, Prod.snd_sub, Prod.mk_sub_mk]
      rw [h9]
      exact (norm_rescale_le (V - V₀)).trans (by linarith)
    · dsimp only [Prod.fst_sub, Prod.snd_sub, Prod.mk_sub_mk]
      rw [h9]
      exact h10 h5
    · dsimp only [Prod.fst_sub, Prod.snd_sub, Prod.mk_sub_mk]
      rw [h9]
      exact h10 h6
  have h12 := (turnSq_bounds hg hR hν (turnError σ ν V b c)).1
  rw [← norm_rescale_sq hg] at h12
  refine (Real.sqrt_le_sqrt h12).trans ?_
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _), mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h8.trans (mul_le_mul_of_nonneg_left h11 hM)) (Real.sqrt_nonneg _)

private theorem abs_snd_le (u : ℂ × ℝ) : |u.2| ≤ stripNorm g u ∧
    stripNorm g (u.1, 0) ≤ stripNorm g u := by
  simp only [stripNorm, abs_zero, add_zero]
  exact ⟨le_add_of_nonneg_left (by positivity), le_add_of_nonneg_right (abs_nonneg _)⟩

private theorem stripNorm_sq (hg : 0 < g) (a : ℂ) :
    g * a.re ^ 2 + a.im ^ 2 / g ≤ stripNorm g (a, 0) ^ 2 ∧
      stripNorm g (a, 0) ^ 2 ≤ 2 * (g * a.re ^ 2 + a.im ^ 2 / g) := by
  have h1 : (√g * |a.re|) ^ 2 = g * a.re ^ 2 := by rw [mul_pow, sq_abs, Real.sq_sqrt hg.le]
  have h2 : (|a.im| / √g) ^ 2 = a.im ^ 2 / g := by rw [div_pow, sq_abs, Real.sq_sqrt hg.le]
  simp only [stripNorm, abs_zero, add_zero]
  rw [← h1, ← h2]
  have h3 : 0 ≤ √g * |a.re| * (|a.im| / √g) := by positivity
  exact ⟨by nlinarith, by nlinarith [sq_nonneg (√g * |a.re| - |a.im| / √g)]⟩

/-- The distance from the curve is small against the growth of the one-form. -/
private theorem stripNorm_sq_mul_le {K w B ε P l k : ℝ} {u : ℂ} (hw : 0 < w) (hg : 0 < g)
    (hB : 128 * K ^ 2 * w ^ 2 + 1 ≤ B) (hε : K ^ 2 * ε ≤ 1 / 2048) (hl : 15 / 16 ≤ l)
    (hP : 0 ≤ P) (hgP : 1 / g ≤ ε * P) (hk1 : P * (l * u.im) ^ 2 ≤ k)
    (hk2 : B * g * (8 * u.re ^ 2 / w ^ 2) ≤ k) : K ^ 2 * stripNorm g (u, 0) ^ 2 ≤ k / 256 := by
  have hB0 : 0 < B := by
    have : 0 ≤ 128 * K ^ 2 * w ^ 2 := by positivity
    linarith
  have hk0 : 0 ≤ k := (by positivity : 0 ≤ P * (l * u.im) ^ 2).trans hk1
  have h1 : K ^ 2 * (g * u.re ^ 2) ≤ k / 1024 := by
    have h1 : B * g * (8 * u.re ^ 2 / w ^ 2) = 8 * B / w ^ 2 * (g * u.re ^ 2) := by ring
    rw [h1] at hk2
    have h2 : 1024 * K ^ 2 ≤ 8 * B / w ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have h3 := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ g * u.re ^ 2)
    linarith
  have h2 : K ^ 2 * (u.im ^ 2 / g) ≤ k / 1024 := by
    have h3 : (15 / 16) ^ 2 ≤ l ^ 2 := pow_le_pow_left₀ (by norm_num) hl 2
    have h4 : u.im ^ 2 ≤ 2 * (l * u.im) ^ 2 := by nlinarith [sq_nonneg u.im]
    calc K ^ 2 * (u.im ^ 2 / g) = K ^ 2 * (u.im ^ 2 * (1 / g)) := by ring
      _ ≤ K ^ 2 * (2 * (l * u.im) ^ 2 * (ε * P)) := by gcongr
      _ = K ^ 2 * ε * 2 * (P * (l * u.im) ^ 2) := by ring
      _ ≤ 1 / 2048 * 2 * k := by gcongr
      _ = k / 1024 := by ring
  have h3 := mul_le_mul_of_nonneg_left (stripNorm_sq hg u).2 (sq_nonneg K)
  linarith

/-- The parts of the one-form that depend on the distance from the curve. -/
private theorem abs_add_le_mul_sqrt {w B ε P l k p q ψ s σ c : ℝ} {u z : ℂ} (hR : 1 ≤ R)
    (hw : 0 < w) (hg : 0 < g) (hν : |ν.re| ≤ R ∧ ν.im ≤ R * g ∧ g ≤ R * ν.im) (hB : 0 ≤ B)
    (hε : 0 ≤ ε)
    (hε1 : 2 * (5 * R ^ 3) * ε ≤ 1 / 4096) (hε2 : 8 * π ^ 2 * (5 * R ^ 3) / w ^ 2 * ε ≤ 1 / 4096)
    (hl : |l - 1| ≤ 1 / 16) (hP : 0 ≤ P) (hgP : 1 / g ≤ ε * P) (hp : 8 * ν.im * p ^ 2 ≤ P)
    (hq : q ^ 2 ≤ ε * B * g ^ 2) (hs : s ^ 2 ≤ 2 * ψ) (hk1 : P * (l * u.im) ^ 2 ≤ k)
    (hk2 : B * g * ψ ≤ k) (hσ : |σ * c| ≤ 1) :
    |2 * p * l ^ 2 * u.im * z.im - q * (2 * π / w) * s * z.re - σ * c * (l * u.im) * z.re| ≤
      51 / 64 * √k * √(turnSq ν (z, 0)) := by
  obtain ⟨-, h1, h2⟩ := turnSq_bounds hg hR hν z
  set T := turnSq ν (z, 0)
  set R₅ := 5 * R ^ 3
  have hν0 : 0 < ν.im := pos_of_mul_pos_right (hg.trans_le hν.2.2) (by linarith)
  have hT : 0 ≤ T := nonneg_of_mul_nonneg_right ((sq_nonneg _).trans h2) hν0
  have hk : 0 ≤ k := (by positivity : 0 ≤ P * (l * u.im) ^ 2).trans hk1
  have hψ : 0 ≤ ψ := by linarith [sq_nonneg s]
  have h3 : z.re ^ 2 ≤ R₅ * T * (1 / g) := by
    rw [mul_one_div, le_div_iff₀ hg]
    linarith
  have h4 (c : ℝ) : (c * (√k * √T)) ^ 2 = c ^ 2 * (k * T) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hk, Real.sq_sqrt hT]
  have hkT : 0 ≤ k * T := mul_nonneg hk hT
  have h5 : |2 * p * l ^ 2 * u.im * z.im| ≤ 19 / 25 * (√k * √T) := by
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    rw [h4]
    have hl2 : l ^ 2 ≤ (17 / 16) ^ 2 := sq_le_sq' (by linarith [(abs_le.1 hl).1])
      (by linarith [(abs_le.1 hl).2])
    calc (2 * p * l ^ 2 * u.im * z.im) ^ 2
        = 4 * p ^ 2 * l ^ 2 * (l * u.im) ^ 2 * z.im ^ 2 := by ring
      _ ≤ 4 * p ^ 2 * l ^ 2 * (l * u.im) ^ 2 * (ν.im * T) := by gcongr
      _ = 8 * ν.im * p ^ 2 * (l * u.im) ^ 2 * T * (l ^ 2 / 2) := by ring
      _ ≤ P * (l * u.im) ^ 2 * T * ((17 / 16) ^ 2 / 2) := by gcongr
      _ ≤ k * T * ((17 / 16) ^ 2 / 2) := by gcongr
      _ ≤ _ := by linarith
  have h6 : |q * (2 * π / w) * s * z.re| ≤ 1 / 64 * (√k * √T) := by
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    rw [h4]
    calc (q * (2 * π / w) * s * z.re) ^ 2 = q ^ 2 * (2 * π / w) ^ 2 * s ^ 2 * z.re ^ 2 := by ring
      _ ≤ ε * B * g ^ 2 * (2 * π / w) ^ 2 * (2 * ψ) * (R₅ * T * (1 / g)) := by gcongr
      _ = 8 * π ^ 2 * R₅ / w ^ 2 * ε * (B * g * ψ * T) := by
        field_simp
        ring
      _ ≤ 1 / 4096 * (k * T) := by gcongr
      _ ≤ _ := by linarith
  have h7 : |σ * c * (l * u.im) * z.re| ≤ 1 / 64 * (√k * √T) := by
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    rw [h4]
    have h8 : (σ * c) ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).2 hσ
    calc (σ * c * (l * u.im) * z.re) ^ 2 = (σ * c) ^ 2 * (l * u.im) ^ 2 * z.re ^ 2 := by ring
      _ ≤ 1 * (l * u.im) ^ 2 * (R₅ * T * (ε * P)) := by gcongr; exact h3.trans (by gcongr)
      _ = R₅ * ε * (P * (l * u.im) ^ 2 * T) := by ring
      _ ≤ R₅ * ε * (k * T) := by gcongr
      _ ≤ _ := by nlinarith
  refine (abs_sub _ _).trans ?_
  have h8 := abs_sub (2 * p * l ^ 2 * u.im * z.im) (q * (2 * π / w) * s * z.re)
  have h9 : 0 ≤ √k * √T := by positivity
  linarith

private theorem stripNorm_nonneg (u : ℂ × ℝ) : 0 ≤ stripNorm g u := by
  unfold stripNorm
  positivity

/-- The derivatives in coordinates that follow the curve. -/
private theorem stripNorm_sub_le {y l m : ℝ} {a : ℂ} (hR : 0 ≤ R) (hg : 0 < g)
    (ha : stripNorm g (a, 0) ≤ R) (hl : 15 / 16 ≤ l) (hm : |m| ≤ R) (hy : y ^ 2 ≤ g) :
    stripNorm g (a - (y * m / l : ℝ) * I - a, 0) ≤ 2 * R * (|y| / √g) ∧
      stripNorm g (a - (y * m / l : ℝ) * I, 0) ≤ 3 * R := by
  have h0 : 0 < √g := Real.sqrt_pos.2 hg
  have h1 : |y * m / l| ≤ 2 * R * |y| := by
    rw [abs_div, abs_mul, abs_of_pos (by linarith : 0 < l), div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg (abs_nonneg y) hR, mul_le_mul_of_nonneg_left hm (abs_nonneg y)]
  have h2 : |y| / √g ≤ 1 := (div_le_one h0).2 (Real.abs_le_sqrt hy)
  have h3 : |y * m / l| / √g ≤ 2 * R * (|y| / √g) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right h1 h0.le
  constructor
  · simpa [stripNorm] using h3
  · have h4 := add_le_add ha (h3.trans (mul_le_of_le_one_right (by positivity) h2))
    refine (le_trans ?_ h4).trans (by linarith)
    simp only [stripNorm, sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im,
      mul_zero, sub_zero, mul_one, abs_zero, add_zero, add_assoc, ← add_div]
    gcongr
    exact abs_sub _ _

/-- **The error at some distance from the curve.** -/
private theorem exists_error_le {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hR : 1 ≤ R) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ {g r m₁ m₂ : ℝ} {ν ν₀ b c u : ℂ} {V v : ℂ × ℝ}, 0 < g →
      (|ν.re| ≤ R ∧ ν.im ≤ R * g ∧ g ≤ R * ν.im) → (|ν₀.re| ≤ R ∧ ν₀.im ≤ R * g ∧ g ≤ R * ν₀.im) →
      stripNorm g (V - (0, 1)) ≤ 1 / 16 → stripNorm g (v - (0, 1)) ≤ 1 / 16 →
      stripNorm g (b, 0) ≤ R → |m₁| ≤ R → stripNorm g (c, 0) ≤ R → |m₂| ≤ R → u.im ^ 2 ≤ g →
      |(ν - ν₀).re| ≤ R * stripNorm g (u, 0) → |(ν - ν₀).im| ≤ R * stripNorm g (u, 0) * g →
      stripNorm g (V - v) ≤ R * stripNorm g (u, 0) → r ≠ 0 →
      r • v = (c + σ * quarterTurn ν₀ b, 1 - σ * (conj b * c).im) →
        √(turnSq ν (turnError σ ν V (b - (u.im * m₁ / v.2 : ℝ) * I)
          (c - (u.im * m₂ / v.2 : ℝ) * I), 0)) ≤ K * stripNorm g (u, 0) := by
  obtain ⟨M, hM, h⟩ := exists_sqrt_turnSq_le hσ (R := 3 * R) (by linarith)
  refine ⟨M * (2 * R), by positivity, ?_⟩
  intro g r m₁ m₂ ν ν₀ b c u V v hg hν hν₀ hV hv hb hm₁ hc hm₂ hu h1 h2 h3 hr h4
  have hv2 : 15 / 16 ≤ v.2 := by
    have := (abs_le.1 ((abs_snd_le (v - (0, 1))).1.trans hv)).1
    simp only [Prod.snd_sub] at this
    linarith
  have h5 {ν : ℂ} (h : |ν.re| ≤ R ∧ ν.im ≤ R * g ∧ g ≤ R * ν.im) :
      |ν.re| ≤ 3 * R ∧ ν.im ≤ 3 * R * g ∧ g ≤ 3 * R * ν.im :=
    ⟨by linarith [h.1, abs_nonneg ν.re], by nlinarith [h.2.1], by nlinarith [h.2.2]⟩
  have h6 {V : ℂ × ℝ} (h : stripNorm g (V - (0, 1)) ≤ 1 / 16) : stripNorm g V ≤ 3 * R := by
    have h6 : |V.2| ≤ |V.2 - 1| + 1 := by
      simpa using abs_add_le (V.2 - 1) 1
    simp only [stripNorm, Prod.fst_sub, Prod.snd_sub, sub_zero] at h ⊢
    linarith
  have h7 : 0 ≤ R * stripNorm g (u, 0) := mul_nonneg (by linarith) (stripNorm_nonneg _)
  have h8 : |u.im| / √g ≤ stripNorm g (u, 0) := by
    simp only [stripNorm, abs_zero, add_zero]
    exact le_add_of_nonneg_left (by positivity)
  have h9 := stripNorm_sub_le (by linarith) hg hb hv2 hm₁ hu
  have h10 := stripNorm_sub_le (by linarith) hg hc hv2 hm₂ hu
  have h11 : 2 * R * (|u.im| / √g) ≤ 2 * R * stripNorm g (u, 0) :=
    mul_le_mul_of_nonneg_left h8 (by linarith)
  refine (h hg (h5 hν) (h5 hν₀) (h6 hV) (h6 hv) h9.2 (hb.trans (by linarith)) h10.2
    (hc.trans (by linarith)) hr h4 (N := 2 * R * stripNorm g (u, 0)) (by linarith) ?_ (by linarith)
    (h9.1.trans h11) (h10.1.trans h11)).trans_eq (by ring)
  nlinarith

private theorem mul_turnSq_le {B P l ψ ε : ℝ} {a u : ℂ} (hR : 1 ≤ R) (hg : 0 < g)
    (hν : |ν.re| ≤ R ∧ ν.im ≤ R * g ∧ g ≤ R * ν.im) (hB : 0 ≤ B) (hP : 0 ≤ P)
    (hl : |l - 1| ≤ 1 / 16) (hψ : ψ ≤ 2)
    (ha : (P * u.im ^ 2 + B * g) * stripNorm g (a, 0) ^ 2 ≤ ε) :
    (P * (l * u.im) ^ 2 + B * g * ψ) * turnSq ν (a, 0) ≤ 2 * (5 * R ^ 3) * ε := by
  have h1 := (turnSq_bounds hg hR hν a).1.trans (mul_le_mul_of_nonneg_left (stripNorm_sq hg a).1
    (by positivity))
  have h2 : l ^ 2 ≤ 2 := by nlinarith [(abs_le.1 hl).1, (abs_le.1 hl).2]
  have h3 : P * (l * u.im) ^ 2 + B * g * ψ ≤ 2 * (P * u.im ^ 2 + B * g) := by
    have h4 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ P * u.im ^ 2)
    have h5 := mul_le_mul_of_nonneg_left hψ (by positivity : 0 ≤ B * g)
    linarith
  calc _ ≤ 2 * (P * u.im ^ 2 + B * g) * (5 * R ^ 3 * stripNorm g (a, 0) ^ 2) := by
        refine mul_le_mul h3 h1 ?_ (by positivity)
        have hν0 : 0 < ν.im := pos_of_mul_pos_right (hg.trans_le hν.2.2) (by linarith)
        rw [turnSq_eq hν0.ne']
        positivity
    _ = 2 * (5 * R ^ 3) * ((P * u.im ^ 2 + B * g) * stripNorm g (a, 0) ^ 2) := by ring
    _ ≤ _ := by gcongr

/-- The estimate for the derivative of the one-form near the curve. -/
private theorem le_of_near {w σ B ε P l k p q ψ s : ℝ} {b c u : ℂ} {V : ℂ × ℝ} (hR : 1 ≤ R)
    (hw : 0 < w) (hσ : σ = 1 ∨ σ = -1) (hg : 0 < g) (hν : |ν.re| ≤ R ∧ ν.im ≤ R * g ∧ g ≤ R * ν.im)
    (hB : 0 ≤ B) (hε : 0 ≤ ε) (hε1 : 2 * (5 * R ^ 3) * ε ≤ 1 / 4096)
    (hε2 : 8 * π ^ 2 * (5 * R ^ 3) / w ^ 2 * ε ≤ 1 / 4096) (hl : |l - 1| ≤ 1 / 16)
    (hV : |V.2 - 1| ≤ 1 / 16) (hP : 0 ≤ P) (hgP : 1 / g ≤ ε * P) (hp : 8 * ν.im * p ^ 2 ≤ P)
    (hq : q ^ 2 ≤ ε * B * g ^ 2) (hs : s ^ 2 ≤ 2 * ψ) (hk1 : P * (l * u.im) ^ 2 ≤ k)
    (hk2 : B * g * ψ ≤ k) (hE : √(turnSq ν (turnError σ ν V b c, 0)) ≤ √k / 16)
    (h1 : √(turnSq ν (V.1, 0)) * (1 + √(turnSq ν (b, 0)) + √(turnSq ν (c, 0))) ≤ 1 / 16)
    (h2 : k * turnSq ν (V.1, 0) ≤ 1 / 256) :
    V.2 + (conj V.1 * quarterTurn ν c).im ≠ 0 ∧ ∀ a ∈ Icc (-1 : ℝ) 1, ∀ x : ℂ × ℝ,
      let y := fieldTurn σ ν V x
      let β := x.1 - x.2 * c
      (k * y.1 ^ 2 + turnSq ν (β, 0)) / 16 ≤ l * (conj β * (y.2.1 - y.2.2 * c - y.1 * b)).im +
        σ * y.1 * (k * x.2 + (2 * p * l ^ 2 * u.im * β.im - q * (2 * π / w) * s * β.re)) +
          a * y.1 * (-(l * u.im) * β.re) := by
  have hν0 : 0 < ν.im := pos_of_mul_pos_right (hg.trans_le hν.2.2) (by linarith)
  have hk0 : 0 ≤ k := (by positivity : 0 ≤ P * (l * u.im) ^ 2).trans hk1
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  refine ⟨fun h6 => ?_, fun a ha x => ?_⟩
  · have h7 := (abs_im_conj_mul_le hν0 V.1 c).2
    have h8 : √(turnSq ν (V.1, 0)) * √(turnSq ν (c, 0)) ≤ 1 / 16 := by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)) h1
      linarith [Real.sqrt_nonneg (turnSq ν (b, 0))]
    have h9 := (abs_le.1 hV).1
    have h10 := (abs_le.1 (h7.trans h8)).1
    linarith
  · intro y β
    let A : ℂ →L[ℝ] ℝ := (2 * p * l ^ 2 * u.im) • imCLM -
      (q * (2 * π / w) * s + σ * a * (l * u.im)) • reCLM
    have hA (z : ℂ) : A z = 2 * p * l ^ 2 * u.im * z.im - q * (2 * π / w) * s * z.re -
        σ * a * (l * u.im) * z.re := by
      simp only [A, sub_apply, smul_apply, imCLM_apply, reCLM_apply, smul_eq_mul]
      ring
    have h6 := mul_sq_fieldTurn_le (σ := σ) (l := l) (k := k) (L := 51 / 64 * √k) (b := b) (c := c)
      (a := A) hσ2 hν0 hl hV h1 h2 (fun z => ?_) hE ?_ x
    · refine h6.trans_eq ?_
      simp only [hA]
      linear_combination -(a * y.1 * (l * u.im) * β.re) * hσ2
    · rw [hA]
      refine abs_add_le_mul_sqrt hR hw hg hν hB hε hε1 hε2 hl hP hgP hp hq hs hk1 hk2 ?_
      have h7 : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
      rw [abs_mul, h7, one_mul]
      exact abs_le.2 ha
    · rw [show 51 / 64 * √k + 2 * (√k / 16) = 59 / 64 * √k by ring, mul_pow, Real.sq_sqrt hk0]
      linarith

/-- The estimate for the derivative of the one-form near the curve, in numbers. -/
private theorem exists_le_of_near {w σ : ℝ} (hw : 0 < w) (hσ : σ = 1 ∨ σ = -1) (hR : 1 ≤ R) :
    ∃ B₀ ε : ℝ, 0 < B₀ ∧ 0 < ε ∧ ε ≤ 1 / 16 ∧ ∀ {g r m₁ m₂ B P p q ψ s : ℝ} {ν ν₀ b c u : ℂ}
      {V v : ℂ × ℝ}, 0 < g →
      (|ν.re| ≤ R ∧ ν.im ≤ R * g ∧ g ≤ R * ν.im) → (|ν₀.re| ≤ R ∧ ν₀.im ≤ R * g ∧ g ≤ R * ν₀.im) →
      stripNorm g (V - (0, 1)) ≤ ε → stripNorm g (v - (0, 1)) ≤ ε →
      stripNorm g (b, 0) ≤ R → |m₁| ≤ R → stripNorm g (c, 0) ≤ R → |m₂| ≤ R → u.im ^ 2 ≤ g →
      |(ν - ν₀).re| ≤ R * stripNorm g (u, 0) → |(ν - ν₀).im| ≤ R * stripNorm g (u, 0) * g →
      stripNorm g (V - v) ≤ R * stripNorm g (u, 0) → r ≠ 0 →
      r • v = (c + σ * quarterTurn ν₀ b, 1 - σ * (conj b * c).im) →
      B₀ ≤ B → 8 * ν.im * p ^ 2 ≤ P → ε⁻¹ ≤ g * P → q ^ 2 ≤ ε * B * g ^ 2 →
      8 * u.re ^ 2 / w ^ 2 ≤ ψ → ψ ≤ 2 → s ^ 2 ≤ 2 * ψ →
      (P * u.im ^ 2 + B * g) * stripNorm g (V.1, 0) ^ 2 ≤ ε →
        let b' := b - (u.im * m₁ / v.2 : ℝ) * I
        let c' := c - (u.im * m₂ / v.2 : ℝ) * I
        let k := P * (v.2 * u.im) ^ 2 + B * g * ψ
        V.2 + (conj V.1 * quarterTurn ν c').im ≠ 0 ∧ ∀ a ∈ Icc (-1 : ℝ) 1, ∀ x : ℂ × ℝ,
          let y := fieldTurn σ ν V x
          let β := x.1 - x.2 * c'
          (k * y.1 ^ 2 + turnSq ν (β, 0)) / 16 ≤
            v.2 * (conj β * (y.2.1 - y.2.2 * c' - y.1 * b')).im +
              σ * y.1 * (k * x.2 + (2 * p * v.2 ^ 2 * u.im * β.im - q * (2 * π / w) * s * β.re)) +
              a * y.1 * (-(v.2 * u.im) * β.re) := by
  obtain ⟨K, hK, herr⟩ := exists_error_le hσ hR
  set R₅ := 5 * R ^ 3 with hR₅
  have hR5 : 1 ≤ R₅ := by
    have := one_le_pow₀ hR (n := 3)
    linarith
  have hlim (c : ℝ) {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), c * ε ≤ δ := by
    have h1 : Tendsto (fun ε : ℝ => c * ε) (𝓝 0) (𝓝 (c * 0)) :=
      (continuous_const.mul continuous_id).tendsto 0
    rw [mul_zero] at h1
    exact (h1.mono_left nhdsWithin_le_nhds).eventually_le_const hδ
  obtain ⟨ε, he1, he2, he3, he4, he5, hε⟩ := ((hlim 1 (δ := 1 / 16) (by norm_num)).and
    ((hlim (K ^ 2) (δ := 1 / 2048) (by norm_num)).and
      ((hlim (√R₅ * (1 + 6 * R * √R₅)) (δ := 1 / 16) (by norm_num)).and
        ((hlim (2 * R₅) (δ := 1 / 4096) (by norm_num)).and
          ((hlim (8 * π ^ 2 * R₅ / w ^ 2) (δ := 1 / 4096) (by norm_num)).and
            self_mem_nhdsWithin))))).exists
  replace hε : 0 < ε := hε
  refine ⟨128 * K ^ 2 * w ^ 2 + 1, ε, by positivity, hε, by linarith, ?_⟩
  intro g r m₁ m₂ B P p q ψ s ν ν₀ b c u V v hg hν hν₀ hV hv hb hm₁ hc hm₂ hu h1 h2 h3 hr hrv hB hp
    hP hq hψ1 hψ2 hs hV2 b' c' k
  have hV' : stripNorm g (V - (0, 1)) ≤ 1 / 16 := hV.trans (by linarith)
  have hv' : stripNorm g (v - (0, 1)) ≤ 1 / 16 := hv.trans (by linarith)
  have hE := herr hg hν hν₀ hV' hv' hb hm₁ hc hm₂ hu h1 h2 h3 hr hrv
  have hB0 : 0 < B := by
    have : 0 ≤ 128 * K ^ 2 * w ^ 2 := by positivity
    linarith
  have hν0 : 0 < ν.im := pos_of_mul_pos_right (hg.trans_le hν.2.2) (by linarith)
  have hl : |v.2 - 1| ≤ 1 / 16 := (abs_snd_le (v - (0, 1))).1.trans hv'
  have hV1 : |V.2 - 1| ≤ 1 / 16 := (abs_snd_le (V - (0, 1))).1.trans hV'
  have hl1 := (abs_le.1 hl).1
  have hP0 : 0 < P := pos_of_mul_pos_right ((inv_pos.2 hε).trans_le hP) hg.le
  have hψ0 : 0 ≤ ψ := by linarith [sq_nonneg s]
  have hk1 : P * (v.2 * u.im) ^ 2 ≤ k := le_add_of_nonneg_right (by positivity)
  have hk2 : B * g * ψ ≤ k := le_add_of_nonneg_left (by positivity)
  have hk0 : 0 ≤ k := by positivity
  have hgP : 1 / g ≤ ε * P := by
    rw [div_le_iff₀ hg]
    have := mul_le_mul_of_nonneg_left hP hε.le
    rw [mul_inv_cancel₀ hε.ne'] at this
    linarith
  have hN := stripNorm_sq_mul_le hw hg hB he2 (by linarith) hP0.le hgP hk1
    ((mul_le_mul_of_nonneg_left hψ1 (by positivity)).trans hk2)
  have hE' : √(turnSq ν (turnError σ ν V b' c', 0)) ≤ √k / 16 := by
    refine hE.trans ?_
    rw [le_div_iff₀ (by norm_num)]
    refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
    linarith
  have hT (a : ℂ) : √(turnSq ν (a, 0)) ≤ √R₅ * stripNorm g (a, 0) := by
    have h4 := (turnSq_bounds hg hR hν a).1.trans (mul_le_mul_of_nonneg_left (stripNorm_sq hg a).1
      (by linarith))
    refine (Real.sqrt_le_sqrt h4).trans_eq ?_
    rw [Real.sqrt_mul (by linarith), Real.sqrt_sq (stripNorm_nonneg _)]
  have hb' := (stripNorm_sub_le (by linarith) hg hb (by linarith : 15 / 16 ≤ v.2) hm₁ hu).2
  have hc' := (stripNorm_sub_le (by linarith) hg hc (by linarith : 15 / 16 ≤ v.2) hm₂ hu).2
  have hVε : stripNorm g (V.1, 0) ≤ ε := by
    have h1 := (abs_snd_le (g := g) (V - (0, 1))).2
    rw [Prod.fst_sub, sub_zero] at h1
    exact h1.trans hV
  have h4 : √(turnSq ν (V.1, 0)) * (1 + √(turnSq ν (b', 0)) + √(turnSq ν (c', 0))) ≤ 1 / 16 := by
    have h5 := Real.sqrt_nonneg R₅
    calc _ ≤ √R₅ * ε * (1 + √R₅ * (3 * R) + √R₅ * (3 * R)) := by
          gcongr
          exacts [(hT _).trans (by gcongr), (hT _).trans (by gcongr), (hT _).trans (by gcongr)]
      _ = √R₅ * (1 + 6 * R * √R₅) * ε := by ring
      _ ≤ _ := he3
  exact le_of_near hR hw hσ hg hν hB0.le hε.le he4 he5 hl hV1 hP0.le hgP hp hq hs hk1 hk2 hE' h4
    ((mul_turnSq_le hR hg hν hB0.le hP0.le hl hψ2 hV2).trans (he4.trans (by norm_num)))

/-- **The one-form near the curve is positive**, if it grows fast enough and the field is nearly
that on the curve. -/
theorem Guide.exists_isPositiveForm_near {w σ : ℝ} (hw : 0 < w) (hσ : σ = 1 ∨ σ = -1)
    (hR : 1 ≤ R) : ∃ B₀ ε : ℝ, 0 < ε ∧
      ∀ (E : Guide) {r p q : ℝ → ℝ} {s t g B : ℝ} {z u : ℂ} {V : ℂ × ℝ} (n : ℤ),
      E.sign = σ → E.period = w → B₀ ≤ B → 0 < g →
      ContDiffAt ℝ 2 E.curve (s, t) → DifferentiableAt ℝ E.vector (s, t) →
      DifferentiableAt ℝ p t → DifferentiableAt ℝ q t → ContinuousAt r t → |z.im| < r t →
      let ν := E.turn (z, t)
      let ν₀ := E.turn (E.curve (s, t), t)
      let v := E.vector (s, t)
      (|ν.re| ≤ R ∧ ν.im ≤ R * g ∧ g ≤ R * ν.im) → (|ν₀.re| ≤ R ∧ ν₀.im ≤ R * g ∧ g ≤ R * ν₀.im) →
      stripNorm g (V - (0, 1)) ≤ ε → stripNorm g (v - (0, 1)) ≤ ε →
      (∀ a ∈ ({(1, 0), (0, 1)} : Set (ℝ × ℝ)), stripNorm g (fderiv ℝ E.curve (s, t) a, 0) ≤ R ∧
        |(fderiv ℝ E.vector (s, t) a).2| ≤ R) →
      z = E.curve (s, t) + u + n * w → |u.re| ≤ w / 2 → u.im ^ 2 ≤ g →
      |(ν - ν₀).re| ≤ R * stripNorm g (u, 0) → |(ν - ν₀).im| ≤ R * stripNorm g (u, 0) * g →
      stripNorm g (V - v) ≤ R * stripNorm g (u, 0) →
      8 * ν.im * p t ^ 2 ≤ deriv p t → ε⁻¹ ≤ g * deriv p t → deriv q t = -B * g →
      q t ^ 2 ≤ ε * B * g ^ 2 →
      (deriv p t * u.im ^ 2 + B * g) * stripNorm g (V.1, 0) ^ 2 ≤ ε →
        ∃ m, deriv p t * (z.im - (E.relativeForm r p q (s, z, t)).1.1) ^ 2 / 32 ≤ m ∧
          ((∀ k : ℤ, z ≠ E.curve (s, t) + k * w) → 0 < m) ∧
          IsPositiveForm σ m ν V (E.relativeForm r p q) (s, z, t) := by
  obtain ⟨B₀, ε, hB₀, hε, hε1, h⟩ := exists_le_of_near hw hσ hR
  refine ⟨B₀, ε, hε, ?_⟩
  intro E r p q s t g B z u V n hs hper hB hg hξ hv hp hq hr hz ν ν₀ v hν hν₀ hV hv1 hd hzu hre him
    hd1 hd2 hd3 hp1 hp2 hq1 hq2 hV2
  have hν0 : 0 < ν.im := pos_of_mul_pos_right (hg.trans_le hν.2.2) (by linarith)
  have hl : |v.2 - 1| ≤ 1 / 16 := (abs_snd_le (v - (0, 1))).1.trans (hv1.trans hε1)
  have hl1 := (abs_le.1 hl).1
  have hv2 : v.2 ≠ 0 := by linarith
  set φ := 2 * π * u.re / w
  have hψ1 : 8 * u.re ^ 2 / w ^ 2 ≤ 1 - Real.cos φ := by
    have h1 : |φ| ≤ π := by
      simp only [φ]
      rw [abs_div, abs_mul, abs_of_pos hw, abs_of_pos (by positivity), div_le_iff₀ hw]
      nlinarith [Real.pi_pos]
    have h2 := Real.cos_le_one_sub_mul_cos_sq h1
    have h3 : 2 / π ^ 2 * φ ^ 2 = 8 * u.re ^ 2 / w ^ 2 := by
      simp only [φ]
      field_simp
      ring
    linarith
  have h1 : √(turnSq ν₀ (fderiv ℝ E.curve (s, t) (0, 1) + σ * quarterTurn ν₀
      (fderiv ℝ E.curve (s, t) (1, 0)), 1 - σ * (conj (fderiv ℝ E.curve (s, t) (1, 0)) *
        fderiv ℝ E.curve (s, t) (0, 1)).im)) ≠ 0 := by
    intro h1
    refine hv2 ?_
    simp only [v, Guide.vector, hs]
    rw [h1]
    simp
  have h2 := h hg hν hν₀ hV hv1 (hd (1, 0) (by simp)).1 (hd (1, 0) (by simp)).2
    (hd (0, 1) (by simp)).1 (hd (0, 1) (by simp)).2 him hd1 hd2 hd3 h1 ?_ hB hp1 hp2 hq2 hψ1
    (by linarith [Real.neg_one_le_cos φ]) (s := Real.sin φ) ?_ hV2
  · have hP : 0 < deriv p t := pos_of_mul_pos_right ((inv_pos.2 hε).trans_le hp2) hg.le
    have hBg : 0 < B * g := mul_pos (hB₀.trans_le hB) hg
    have hψ : 0 ≤ 1 - Real.cos φ := sub_nonneg.2 (Real.cos_le_one φ)
    have hu : (z - E.curve (s, t)).im = u.im := by simp [hzu]
    have hφ : 2 * π * (z - E.curve (s, t)).re / w = φ + n * (2 * π) := by
      have h3 : (z - E.curve (s, t)).re = u.re + n * w := by
        rw [hzu, add_assoc, add_sub_cancel_left]
        simp
      rw [h3]
      simp only [φ]
      field_simp
    set k := deriv p t * (v.2 * u.im) ^ 2 + B * g * (1 - Real.cos φ)
    refine ⟨k / 32, ?_, fun hzk => ?_, isPositiveForm_of_near (k := k)
      (by rcases hσ with rfl | rfl <;> norm_num) hν0 (by positivity) h2.1 fun a ha x => ?_⟩
    · have h3 : Real.smoothTransition (2 - (z.im / r t) ^ 2) = 1 := by
        have h4 : |z.im / r t| ≤ 1 := by
          rw [abs_div, abs_of_pos ((abs_nonneg _).trans_lt hz)]
          exact div_le_one_of_le₀ hz.le ((abs_nonneg _).trans_lt hz).le
        exact Real.smoothTransition.one_of_one_le
          (by linarith [(sq_le_one_iff_abs_le_one _).2 h4])
      have h4 : z.im - (E.relativeForm r p q (s, z, t)).1.1 = v.2 * u.im := by
        simp only [Guide.relativeForm, h3, hu, v]
        ring
      rw [h4]
      gcongr
      exact le_add_of_nonneg_right (by positivity)
    · refine div_pos (lt_of_not_ge fun h3 => hzk n ?_) (by norm_num)
      have h4 : 0 ≤ deriv p t * (v.2 * u.im) ^ 2 := by positivity
      have h5 : 0 ≤ B * g * (1 - Real.cos φ) := by positivity
      have h6 : v.2 * u.im = 0 := by
        by_contra h6
        have : 0 < deriv p t * (v.2 * u.im) ^ 2 := by positivity
        linarith
      have h7 : 1 - Real.cos φ = 0 := by
        by_contra h7
        have : 0 < B * g * (1 - Real.cos φ) := mul_pos hBg (hψ.lt_of_ne' h7)
        linarith
      have h8 : u.re = 0 := by
        by_contra h8
        have : 0 < 8 * u.re ^ 2 / w ^ 2 := by positivity
        linarith
      have h9 : u = 0 := Complex.ext h8 ((mul_eq_zero.1 h6).resolve_left hv2)
      rw [hzu, h9, add_zero]
    · have h3 := E.timeFormDeriv_relativeForm (x := (s, z, t)) hξ hv hv2 hp hq hr hz x
        (fieldTurn σ ν V x)
      simp only [hu, hs, hper, hφ, hq1, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
        at h3
      dsimp only
      rw [h3.1, h3.2]
      refine (h2.2 a ha x).trans_eq ?_
      ring
  · simp only [v, Guide.vector, hs]
    exact smul_inv_smul₀ h1 _
  · nlinarith [Real.sin_sq_add_cos_sq φ, Real.cos_le_one φ, Real.neg_one_le_cos φ]

end SeibergWitten.HeegaardPlug
