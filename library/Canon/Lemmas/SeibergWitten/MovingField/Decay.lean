/-
Away from its zeros a solution for a large field that varies is near the vacuum.
-/
import Canon.Lemmas.SeibergWitten.MovingField.CurvatureLaplacian
import Canon.Lemmas.SeibergWitten.MovingField.Holomorphic
import Canon.Lemmas.SeibergWitten.MovingField.InteriorMaximum
import Canon.Lemmas.SeibergWitten.MovingField.Parts
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Decay away from the zeros

On `ℂ × ℂ` consider solutions of the Seiberg-Witten equations for a large field `κ (c, w)` that
varies. The part of the spinor along the vacuum is a nearly holomorphic section. Away from its zeros
the difference between its length and one decays exponentially in terms of `√κ`, up to `1 / κ`, and
the curvature does too.

## Main result

* `SeibergWitten.MovingField.exists_le_exp`: decay of the spinor and of the curvature.
-/

open Complex EmbeddedContact Metric SeibergWitten.ZeroLine Set
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.MovingField

variable {D K κ : ℝ} {U : Set (ℂ × ℂ)} {s t α β : ℂ × ℂ → ℂ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {p : ℂ × ℂ}

/-- The Laplacian of the inverse of the square of the length of a section. -/
private theorem le_flatLaplacian_inv {u : ℂ × ℂ → ℂ} {h E : ℝ} (hA : ContDiffAt ℝ ∞ A p)
    (hu : ContDiffAt ℝ ∞ u p) (hu1 : 1 / 2 ≤ ‖u p‖ ^ 2) (hu2 : ‖u p‖ ^ 2 ≤ 2)
    (hE : ‖connectionLaplacian A u p + (κ * h : ℝ) * u p‖ ≤ E) (hK : ‖u p‖ ^ 2 * gradientSq A u p ≤
      5 / 2 * ∑ i, (conj (u p) * covariantDeriv A u p (axis i)).re ^ 2 + 12 * K ^ 2 * ‖u p‖ ^ 2) :
    2 * κ * h / ‖u p‖ ^ 2 + 3 / 10 * gradientSq A u p - 12 * E - 160 * K ^ 2 ≤
      flatLaplacian (fun q => (‖u q‖ ^ 2)⁻¹ - 1) p := by
  have h0 : ‖u p‖ ^ 2 ≠ 0 := by positivity
  have h1 := flatLaplacian_comp (f := fun q => ‖u q‖ ^ 2) (φ := fun x => x⁻¹ - 1)
    ((contDiffAt_inv ℝ h0).sub contDiffAt_const) ((hu.of_le (by norm_cast)).norm_sq ℝ)
  have h2 : deriv (fun x : ℝ => x⁻¹ - 1) = fun x => -(x ^ 2)⁻¹ := by
    ext x
    simp
  have h3 : deriv (fun x : ℝ => -(x ^ 2)⁻¹) (‖u p‖ ^ 2) = 2 / (‖u p‖ ^ 2) ^ 3 := by
    refine ((((hasDerivAt_id (‖u p‖ ^ 2)).pow 2).inv (pow_ne_zero 2 h0)).neg.deriv).trans ?_
    simp
    field_simp
  rw [h2, h3, flatLaplacian_norm_sq hA hu] at h1
  simp only [fderiv_norm_sq (A := A) (hu.differentiableAt (by simp)), mul_pow] at h1
  rw [← Finset.mul_sum] at h1
  rw [h1]
  have hE0 : 0 ≤ E := (norm_nonneg _).trans hE
  have hr : (conj (u p) * connectionLaplacian A u p).re ≤ 3 / 2 * E - κ * h * ‖u p‖ ^ 2 := by
    have h4 : conj (u p) * connectionLaplacian A u p = conj (u p) *
        (connectionLaplacian A u p + (κ * h : ℝ) * u p) - (κ * h * ‖u p‖ ^ 2 : ℝ) := by
      push_cast
      rw [← conj_mul']
      ring
    have h5 : ‖u p‖ ≤ 3 / 2 := by nlinarith [norm_nonneg (u p)]
    have h6 := re_le_norm (conj (u p) * (connectionLaplacian A u p + (κ * h : ℝ) * u p))
    rw [norm_mul, norm_conj] at h6
    rw [h4, sub_re, ofReal_re]
    linarith [mul_le_mul h5 hE (norm_nonneg _) (by norm_num)]
  have ha := gradientSq_nonneg (A := A) (p := p) u
  generalize ‖u p‖ ^ 2 = g at *
  generalize gradientSq A u p = a at *
  generalize ∑ i, (conj (u p) * covariantDeriv A u p (axis i)).re ^ 2 = R at *
  generalize (conj (u p) * connectionLaplacian A u p).re = x at *
  have hg : 0 < g := by linarith
  obtain ⟨i, hi⟩ : ∃ i, i = g⁻¹ := ⟨_, rfl⟩
  have hig : i * g = 1 := hi ▸ inv_mul_cancel₀ h0
  have hi0 : 0 < i := hi ▸ inv_pos.2 hg
  have hi1 : 1 / 4 ≤ i ^ 2 := by nlinarith
  have hi2 : i ^ 2 ≤ 4 := by nlinarith
  rw [div_eq_mul_inv _ g, ← inv_pow, div_eq_mul_inv _ (g ^ 3), ← inv_pow, ← hi]
  have f1 : i ^ 2 * a ≤ 5 / 2 * (i ^ 3 * R) + 12 * K ^ 2 * i ^ 2 := by
    linear_combination i ^ 3 * hK + (12 * K ^ 2 * i ^ 2 - i ^ 2 * a) * hig
  have f2 : i ^ 2 * x ≤ 3 / 2 * i ^ 2 * E - κ * h * i := by
    linear_combination i ^ 2 * hr - κ * h * i * hig
  nlinarith [mul_le_mul_of_nonneg_right hi2 hE0, mul_le_mul_of_nonneg_right hi1 ha,
    mul_le_mul_of_nonneg_right hi2 (sq_nonneg K)]

/-- The Laplacian of the inverse of the square of the length of the first part, and the derivatives
of the spinor. -/
private theorem exists_le_flatLaplacian_firstPart (D K : ℝ) : ∃ C L : ℝ, 0 ≤ C ∧ 0 < L ∧
    ∀ {κ : ℝ} {U : Set (ℂ × ℂ)} {s t α β : ℂ × ℂ → ℂ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {p : ℂ × ℂ},
      1 ≤ κ → K * D ≤ κ → IsVacuumOn D U s t → IsSolutionOn κ (fun p => ‖s p‖ ^ 2 - ‖t p‖ ^ 2)
        (fun p => conj (s p) * t p) U A α β → p ∈ U → IsBoundedAt s t α β A K κ p →
      1 / 2 ≤ ‖firstPart s t α β p‖ ^ 2 →
        2 * κ * (‖s p‖ ^ 2 + ‖t p‖ ^ 2) * ((‖firstPart s t α β p‖ ^ 2)⁻¹ - 1) +
          gradientSq A (firstPart s t α β) p / 4 - C ≤
            flatLaplacian (fun q => (‖firstPart s t α β q‖ ^ 2)⁻¹ - 1) p ∧
        gradientSq A α p + gradientSq A β p ≤ L * gradientSq A (firstPart s t α β) p + C := by
  obtain ⟨K₁, hK₁, h1⟩ := exists_norm_covariantDeriv_firstPart_sub_le D K
  obtain ⟨K₂, hK₂, h2⟩ := exists_norm_connectionLaplacian_sub_le D
  obtain ⟨L, hL, h3⟩ := exists_gradientSq_add_le D
  set C₁ := L * (|K| + 2 + 4 * |K| * D ^ 2) with hC₁
  set C₂ := C₁ / (20 * L) + 720 * K₂ ^ 2 * L + 24 * K₂ * |D| with hC₂
  refine ⟨C₁ + C₂ + 16 * |K| * |D| ^ 3 + 160 * K₁ ^ 2, L, by positivity, hL, ?_⟩
  intro κ U s t α β A p hκ hKD hs h hp hb hu
  have hκ0 : 0 < κ := one_pos.trans_le hκ
  have hD := hs.pos hp
  have hm := hs.norm_sq_pos hp
  have hU := hs.isOpen.mem_nhds hp
  obtain ⟨hK0, k1, k2, -, k3, -⟩ := hb.sizes hs hp hκ0 hKD
  rw [abs_of_nonneg hK0] at hC₁
  rw [abs_of_pos hD] at hC₂
  rw [abs_of_pos hD, abs_of_nonneg hK0]
  have hG : gradientSq A α p + gradientSq A β p ≤ L * gradientSq A (firstPart s t α β) p + C₁ := by
    have k4 : ‖secondPart s t α β p‖ ^ 2 ≤ 4 * K * D ^ 2 := by nlinarith
    refine (h3 hs h p hp).trans ?_
    rw [hC₁, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ hL.le
    linarith [hb.gradientSq_secondPart_le]
  have hG0 : 0 ≤ gradientSq A α p + gradientSq A β p :=
    add_nonneg (gradientSq_nonneg _) (gradientSq_nonneg _)
  have h4 := le_flatLaplacian_inv (κ := κ) (h := defect s t α β p) (h.contDiffOn_form.contDiffAt hU)
    ((hs.contDiffOn_firstPart h).contDiffAt hU) hu k1
    ((congrArg norm (by push_cast; exact rfl)).trans_le (h2 hs h p hp).2)
    (norm_sq_mul_gradientSq_le hm.ne' (h1 hκ hs h hp hb))
  rw [defect_eq hm.ne'] at h4
  have hC₂0 : 0 ≤ C₂ := by positivity
  have hC₁0 : 0 ≤ C₁ := by positivity
  have hKD0 : 0 ≤ 16 * K * D ^ 3 := by positivity
  refine ⟨le_trans ?_ h4, hG.trans (by linarith [sq_nonneg K₁])⟩
  have e1 : √(‖α p‖ ^ 2 + ‖β p‖ ^ 2) ≤ 2 * D := Real.sqrt_le_iff.2 ⟨by positivity, by linarith⟩
  have e2 : (‖s p‖ ^ 2 + ‖t p‖ ^ 2)⁻¹ ≤ D := by
    rw [inv_le_comm₀ hm hD, ← one_div, div_le_iff₀' hD]
    exact hs.one_le p hp
  generalize ‖s p‖ ^ 2 + ‖t p‖ ^ 2 = m at *
  generalize ‖firstPart s t α β p‖ ^ 2 = g at *
  generalize ‖secondPart s t α β p‖ = w at *
  generalize gradientSq A (firstPart s t α β) p = a at *
  generalize gradientSq A α p + gradientSq A β p = G at *
  have hg : 0 < g := lt_of_lt_of_le (by norm_num) hu
  have e3 : 2 * κ * (m * (1 - g) - w ^ 2 / m) / g =
      2 * κ * m * (g⁻¹ - 1) - 2 * (κ * w ^ 2) * m⁻¹ * g⁻¹ := by
    field_simp
  have e4 : 2 * (κ * w ^ 2) * m⁻¹ * g⁻¹ ≤ 2 * (4 * K * D ^ 2) * D * 2 := by
    gcongr
    rw [inv_le_comm₀ hg two_pos]
    linarith
  have e5 : 12 * K₂ * √G ≤ a / 20 + C₁ / (20 * L) + 720 * K₂ ^ 2 * L := by
    refine le_of_mul_le_mul_right ?_ (mul_pos (by norm_num : (0 : ℝ) < 20) hL)
    have e6 : C₁ / (20 * L) * (20 * L) = C₁ := div_mul_cancel₀ _ (by positivity)
    linarith [two_mul_le_add_sq (√G) (120 * K₂ * L), Real.sq_sqrt hG0]
  rw [e3]
  linarith [mul_le_mul_of_nonneg_left e1 hK₂.le]

private theorem one_sub_le_inv_sub_one {g : ℝ} (hg : 0 < g) : 1 - g ≤ g⁻¹ - 1 := by
  have h1 : g⁻¹ - 1 - (1 - g) = (1 - g) ^ 2 * g⁻¹ := by
    field_simp
  have h2 : 0 ≤ (1 - g) ^ 2 * g⁻¹ := by positivity
  linarith

private theorem inv_le_two {g : ℝ} (hg : 1 / 2 ≤ g) : g⁻¹ ≤ 2 := by
  rw [inv_le_comm₀ (by linarith) two_pos]
  linarith

/-- **Decay of the first part.** -/
private theorem exists_inv_le_exp (D K : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ {κ : ℝ} {U : Set (ℂ × ℂ)}
    {s t α β : ℂ × ℂ → ℂ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {p : ℂ × ℂ} {r : ℝ}, 1 ≤ κ → K * D ≤ κ →
      IsVacuumOn D U s t → IsSolutionOn κ (fun p => ‖s p‖ ^ 2 - ‖t p‖ ^ 2)
        (fun p => conj (s p) * t p) U A α β → (∀ q ∈ U, IsBoundedAt s t α β A K κ q) → 0 ≤ r →
      closedBall p r ⊆ U → (∀ q ∈ closedBall p r, 1 / 2 ≤ ‖firstPart s t α β q‖ ^ 2) →
        (‖firstPart s t α β p‖ ^ 2)⁻¹ - 1 ≤ C / κ + 2 * Real.exp (-(√(κ / D) * r / 4)) := by
  obtain ⟨C, L, hC, -, h1⟩ := exists_le_flatLaplacian_firstPart D K
  refine ⟨C * |D|, by positivity, fun {κ U s t α β A p r} hκ hKD hs h hb hr hp hu => ?_⟩
  have hκ0 : 0 < κ := one_pos.trans_le hκ
  have hpr := mem_closedBall_self (x := p) hr
  have hD := hs.pos (hp hpr)
  obtain rfl | hr := hr.eq_or_lt
  · have : 0 ≤ C * |D| / κ := by positivity
    simp only [mul_zero, zero_div, neg_zero, Real.exp_zero]
    linarith [inv_le_two (hu p hpr)]
  have hc := hs.contDiffOn_firstPart h
  have h2 := le_of_le_flatLaplacian (U := U ∩ firstPart s t α β ⁻¹' {0}ᶜ)
    (g := fun q => (‖firstPart s t α β q‖ ^ 2)⁻¹ - 1) (p := p) (s := r) (l := κ / D) (N := C)
    (B := 1)
    (hc.continuousOn.isOpen_inter_preimage hs.isOpen isOpen_compl_singleton)
    ((((hc.mono inter_subset_left).norm_sq ℝ).inv fun q hq => pow_ne_zero 2
      (norm_ne_zero_iff.2 hq.2)).sub contDiffOn_const |>.of_le (by norm_cast)) hr
    (fun q hq => ⟨hp hq, fun h0 => ?_⟩) (by positivity) hC one_pos.le
    (fun q hq => sub_le_iff_le_add.2 ((inv_le_two (hu q hq)).trans (by norm_num))) fun q hq h0 => ?_
  · refine h2.trans (add_le_add (le_of_eq ?_) (by simp))
    rw [abs_of_pos hD, div_div_eq_mul_div]
  · have := hu q hq
    rw [h0] at this
    norm_num at this
  · refine le_trans ?_ (h1 hκ hKD hs h (hp hq) (hb q (hp hq)) (hu q hq)).1
    have h3 : κ / D ≤ 2 * κ * (‖s q‖ ^ 2 + ‖t q‖ ^ 2) := by
      rw [div_le_iff₀ hD]
      nlinarith [hs.one_le q (hp hq)]
    linarith [mul_le_mul_of_nonneg_right h3 h0.le,
      gradientSq_nonneg (A := A) (p := q) (firstPart s t α β)]

/-- **Decay of the part of the curvature** that the equations do not determine. -/
private theorem exists_antiSelfDual_le_exp (D K : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ {κ : ℝ}
    {U : Set (ℂ × ℂ)} {s t α β : ℂ × ℂ → ℂ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {p : ℂ × ℂ} {r : ℝ},
      1 ≤ κ → K * D ≤ κ → IsVacuumOn D U s t → IsSolutionOn κ (fun p => ‖s p‖ ^ 2 - ‖t p‖ ^ 2)
        (fun p => conj (s p) * t p) U A α β → (∀ q ∈ U, IsBoundedAt s t α β A K κ q) → 0 ≤ r →
      closedBall p r ⊆ U → (∀ q ∈ closedBall p r, 1 / 2 ≤ ‖firstPart s t α β q‖ ^ 2) →
        √(1 + ∑ k, antiSelfDual A p k ^ 2) ≤ C * (κ * Real.exp (-(√(κ / D) * r / 4)) + 1) := by
  obtain ⟨C, L, hC, hL, h1⟩ := exists_le_flatLaplacian_firstPart D K
  obtain ⟨C₁, h2⟩ := exists_norm_iteratedFDeriv_field_le D
  obtain ⟨C₂, hC₂, h3⟩ := exists_le_flatLaplacian_antiSelfDual C₁
  set N := 8 * L with hN
  set C₃ := 2 * C + C₂ * (1 + 4 * D ^ 2) + N * C + 4 * |D| ^ 3 * |K| * N with hC₃
  refine ⟨C₃ * |D| + 2 * (|K| + 2 * D ^ 2 + N) + N * |K| * |D|, by positivity, ?_⟩
  intro κ U s t α β A p r hκ hKD hs h hb hr hp hu
  have hκ0 : 0 < κ := one_pos.trans_le hκ
  have hpr := mem_closedBall_self (x := p) hr
  have hD := hs.pos (hp hpr)
  have hK0 := ((hb p (hp hpr)).sizes hs (hp hpr) hκ0 hKD).1
  have hN0 : 0 ≤ N := by positivity
  have hC₃0 : 0 ≤ C₃ := by positivity
  rw [abs_of_pos hD, abs_of_nonneg hK0] at hC₃
  rw [abs_of_pos hD, abs_of_nonneg hK0]
  obtain ⟨P, hP⟩ : ∃ P, P = fun q => (‖firstPart s t α β q‖ ^ 2)⁻¹ - 1 := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = fun q => √(1 + ∑ k, antiSelfDual A q k ^ 2) := ⟨_, rfl⟩
  have hR0 (q) : 0 ≤ R q := hR ▸ Real.sqrt_nonneg _
  have hPU : ContDiffOn ℝ 2 P (U ∩ firstPart s t α β ⁻¹' {0}ᶜ) := by
    rw [hP]
    exact (((((hs.contDiffOn_firstPart h).mono inter_subset_left).norm_sq ℝ).inv fun q hq =>
      pow_ne_zero 2 (norm_ne_zero_iff.2 hq.2)).sub contDiffOn_const).of_le (by norm_cast)
  have hRU (q) (hq : q ∈ U) : ContDiffAt ℝ 2 R q := by
    rw [hR]
    exact ((contDiffAt_const.add (ContDiffAt.sum fun k _ => (contDiffAt_antiSelfDual
      (h.contDiffOn_form.contDiffAt (hs.isOpen.mem_nhds hq)) k).pow 2)).sqrt
        (by positivity)).of_le (by norm_cast)
  have hO := (hs.contDiffOn_firstPart h).continuousOn.isOpen_inter_preimage hs.isOpen
    (isOpen_compl_singleton (x := 0))
  have hpO : closedBall p r ⊆ U ∩ firstPart s t α β ⁻¹' {0}ᶜ := fun q hq => ⟨hp hq, fun h0 => by
    have := hu q hq
    rw [h0] at this
    norm_num at this⟩
  -- bounds on the ball
  have h4 (q) (hq : q ∈ closedBall p r) :
      R q ≤ (K + 2 * D ^ 2) * κ ∧ P q ≤ 1 ∧ -(K * D) ≤ κ * P q := by
    obtain ⟨-, -, -, k1, -, -⟩ := (hb q (hp hq)).sizes hs (hp hq) hκ0 hKD
    have k2 := hu q hq
    rw [hR, hP]
    refine ⟨?_, by linarith [inv_le_two k2], ?_⟩
    · have k3 := (hb q (hp hq)).excess_le
      have k4 : √κ ≤ κ := Real.sqrt_le_iff.2 ⟨hκ0.le, by nlinarith⟩
      have k5 : defect s t α β q ≤ 2 * D ^ 2 := by
        rw [defect]
        linarith [hs.norm_sq_le (hp hq), sq_nonneg ‖α q‖, sq_nonneg ‖β q‖]
      rw [excess] at k3
      linarith [mul_le_mul_of_nonneg_left k4 hK0, mul_le_mul_of_nonneg_left k5 hκ0.le]
    · linarith [mul_le_mul_of_nonneg_left (one_sub_le_inv_sub_one (half_pos one_pos |>.trans_le k2))
        hκ0.le]
  obtain rfl | hr := hr.eq_or_lt
  · have k1 := (h4 p hpr).1
    rw [hR] at k1
    refine k1.trans ?_
    simp only [mul_zero, zero_div, neg_zero, Real.exp_zero, mul_one]
    have k2 : 0 ≤ C₃ * D + (K + 2 * D ^ 2 + 2 * N) + N * K * D := by positivity
    have k3 : 0 ≤ C₃ * D + 2 * (K + 2 * D ^ 2 + N) + N * K * D := by positivity
    linarith [mul_nonneg k2 hκ0.le]
  have h5 (q) (hq : q ∈ closedBall p r) :
      κ / D * (R q + N * κ * P q) - C₃ * κ ≤ flatLaplacian (fun q => R q + N * κ * P q) q := by
    obtain ⟨-, -, k1, -, -, -⟩ := (hb q (hp hq)).sizes hs (hp hq) hκ0 hKD
    obtain ⟨l1, l2⟩ := h1 hκ hKD hs h (hp hq) (hb q (hp hq)) (hu q hq)
    obtain ⟨b1, b2, b3⟩ := h2 hs
    have l3 := h3 hκ0 hs.isOpen b1 b2 h q (hp hq) (b3 q (hp hq) 2 (by lia)).1
      (b3 q (hp hq) 2 (by lia)).2
    have c1 := (hPU q (hpO hq)).contDiffAt (hO.mem_nhds (hpO hq))
    rw [flatLaplacian_add (hRU q (hp hq)) (contDiffAt_const.mul c1), flatLaplacian_const_mul c1]
    have hm := hs.norm_sq_pos (hp hq)
    have d1 := defect_eq (α := α) (β := β) hm.ne'
    have d2 := hs.one_le q (hp hq)
    have d3 := hs.norm_sq_le (hp hq)
    rw [defect] at d1
    obtain ⟨-, -, p1⟩ := h4 q hq
    have p2 := hR0 q
    have p3 := hu q hq
    rw [← hP] at l1
    rw [← hR, add_assoc] at l3
    rw [show (‖firstPart s t α β q‖ ^ 2)⁻¹ - 1 = P q by rw [hP]] at l1
    rw [show √(1 + ∑ k, antiSelfDual A q k ^ 2) = R q by rw [hR]] at l3
    generalize R q = x at *
    generalize P q = y at *
    generalize flatLaplacian R q = x' at *
    generalize flatLaplacian P q = y' at *
    generalize ‖s q‖ ^ 2 + ‖t q‖ ^ 2 = m at *
    generalize ‖α q‖ ^ 2 + ‖β q‖ ^ 2 = g' at *
    generalize gradientSq A α q + gradientSq A β q = G at *
    generalize gradientSq A (firstPart s t α β) q = a at *
    have d4 : 0 ≤ ‖secondPart s t α β q‖ ^ 2 / m := by positivity
    have d5 : κ / D ≤ κ * m := by
      rw [div_le_iff₀ hD]
      nlinarith
    have d6 : m ≤ 2 * g' := by linarith [mul_le_mul_of_nonneg_left p3 hm.le]
    have e1 : κ / D * x ≤ 2 * κ * g' * x :=
      mul_le_mul_of_nonneg_right (by linarith [mul_le_mul_of_nonneg_left d6 hκ0.le]) p2
    have e2 : κ / D * (N * κ * y) ≤ N * κ * (2 * κ * m * y) + 4 * D ^ 3 * K * N * κ := by
      have e3 : 0 ≤ 2 * κ * m - κ / D := by nlinarith
      have e4 := mul_le_mul_of_nonneg_left p1 (mul_nonneg hN0 e3)
      have e5 : N * (2 * κ * m - κ / D) * (K * D) ≤ N * (4 * D ^ 2 * κ) * (K * D) := by
        gcongr
        nlinarith [div_pos hκ0 hD]
      linarith
    have e3 := mul_le_mul_of_nonneg_left l1 (mul_nonneg hN0 hκ0.le)
    have e4 := mul_le_mul_of_nonneg_left l2 hκ0.le
    have e5 := mul_le_mul_of_nonneg_left k1 (mul_nonneg hC₂.le hκ0.le)
    have e6 : N * κ * (a / 4) = 2 * κ * L * a := by
      rw [hN]
      ring
    rw [hC₃]
    clear_value N C₃
    linarith
  have h6 := le_of_le_flatLaplacian (g := fun q => R q + N * κ * P q) (p := p) (s := r)
    (l := κ / D) (N := C₃ * κ) (B := (K + 2 * D ^ 2 + N) * κ) hO
    (fun q hq => ((hRU q hq.1).contDiffWithinAt).add (contDiffWithinAt_const.mul (hPU q hq))) hr hpO
    (by positivity) (by positivity) (by positivity) (fun q hq => ?_) fun q hq _ => h5 q hq
  · have e1 : C₃ * κ / (κ / D) = C₃ * D := by field_simp
    rw [e1] at h6
    rw [show √(1 + ∑ k, antiSelfDual A p k ^ 2) = R p by rw [hR]]
    have e2 := mul_le_mul_of_nonneg_left (h4 p hpr).2.2 hN0
    have e3 : 0 ≤ κ * Real.exp (-(√(κ / D) * r / 4)) := by positivity
    generalize Real.exp (-(√(κ / D) * r / 4)) = x at *
    have e4 : 0 ≤ (C₃ * D + N * K * D) * (κ * x) := by positivity
    have e5 : 0 ≤ K + 2 * D ^ 2 + N := by positivity
    linarith
  · obtain ⟨l1, l2, -⟩ := h4 q hq
    linarith [mul_le_mul_of_nonneg_left l2 (mul_nonneg hN0 hκ0.le)]

/-- **Decay away from the zeros** of the spinor and of the curvature. -/
theorem exists_le_exp (D K : ℝ) : ∃ K' : ℝ, 0 < K' ∧ ∀ κ, K' ≤ κ →
    ∀ {U : Set (ℂ × ℂ)} {s t α β : ℂ × ℂ → ℂ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {p : ℂ × ℂ} {r : ℝ},
      IsVacuumOn D U s t → IsSolutionOn κ (fun p => ‖s p‖ ^ 2 - ‖t p‖ ^ 2)
        (fun p => conj (s p) * t p) U A α β → (∀ q ∈ U, IsBoundedAt s t α β A K κ q) → 0 ≤ r →
      closedBall p r ⊆ U → (∀ q ∈ closedBall p r, 1 / 2 ≤ ‖firstPart s t α β q‖ ^ 2) →
      1 - ‖firstPart s t α β p‖ ^ 2 ≤ K' * (Real.exp (-(√κ * r / K')) + 1 / κ) ∧
        ∀ i j, |curvature A i j p| ≤ K' * (κ * Real.exp (-(√κ * r / K')) + 1) := by
  obtain ⟨C₁, hC₁, h1⟩ := exists_inv_le_exp D K
  obtain ⟨C₂, hC₂, h2⟩ := exists_antiSelfDual_le_exp D K
  set E := |K| * |D| with hE
  set C₃ := 8 * |D| ^ 3 * (1 + K ^ 2 + 2 * |K| * D ^ 2 * (C₁ + E)) + 2 * D ^ 2 * (C₁ + E) with hC₃
  have hE0 : 0 ≤ E := by positivity
  have hC₃0 : 0 ≤ C₃ := by positivity
  have hp0 : 0 ≤ 32 * |D| ^ 5 * |K| + 4 * D ^ 2 := by positivity
  have hp1 : 0 ≤ 4 * √|D| := by positivity
  refine ⟨2 + 4 * √|D| + E + C₁ + C₂ + |K| + C₃ + (32 * |D| ^ 5 * |K| + 4 * D ^ 2),
    by positivity, ?_⟩
  intro κ hκ' U s t α β A p r hs h hb hr hp hu
  set K' := 2 + 4 * √|D| + E + C₁ + C₂ + |K| + C₃ + (32 * |D| ^ 5 * |K| + 4 * D ^ 2) with hK'
  have hK'0 : 0 < K' := by positivity
  have hK0' := abs_nonneg K
  have hκ : 1 ≤ κ := by linarith
  have hκ0 : 0 < κ := one_pos.trans_le hκ
  have hpr := mem_closedBall_self (x := p) hr
  have hD := hs.pos (hp hpr)
  have hKD : K * D ≤ κ := (le_abs_self _).trans ((abs_mul K D).trans_le (by linarith))
  obtain ⟨hK0, k1, k2, k3, -, k4⟩ := (hb p (hp hpr)).sizes hs (hp hpr) hκ0 hKD
  rw [abs_of_pos hD, abs_of_nonneg hK0] at hE hC₃
  rw [abs_of_pos hD] at hp1
  rw [abs_of_pos hD, abs_of_nonneg hK0] at hp0 hK'
  have h3 := h1 hκ hKD hs h hb hr hp hu
  have h4 := h2 hκ hKD hs h hb hr hp hu
  have hx : Real.exp (-(√(κ / D) * r / 4)) ≤ Real.exp (-(√κ * r / K')) := by
    have e1 : √(κ / D) * r / 4 = √κ * r / (4 * √D) := by
      rw [Real.sqrt_div hκ0.le]
      field_simp
    rw [Real.exp_le_exp, neg_le_neg_iff, e1]
    gcongr
    linarith
  have hx0 : 0 < Real.exp (-(√(κ / D) * r / 4)) := Real.exp_pos _
  have h5 := (one_sub_le_inv_sub_one (half_pos one_pos |>.trans_le (hu p hpr))).trans h3
  have h6 := abs_curvature_le_parts hs h (hp hpr) hκ0.le k2
    (by nlinarith [norm_nonneg (firstPart s t α β p)])
  have hm := hs.norm_sq_pos (hp hpr)
  have hm' := hs.norm_sq_le (hp hpr)
  generalize Real.exp (-(√(κ / D) * r / 4)) = x at *
  generalize Real.exp (-(√κ * r / K')) = y at *
  generalize ‖firstPart s t α β p‖ ^ 2 = g at *
  generalize ‖secondPart s t α β p‖ = w at *
  generalize ‖s p‖ ^ 2 + ‖t p‖ ^ 2 = m at *
  constructor
  · refine h5.trans ?_
    have e1 : C₁ / κ ≤ K' * (1 / κ) := by
      rw [div_eq_mul_one_div]
      gcongr
      linarith
    linarith [mul_le_mul (by linarith : 2 ≤ K') hx hx0.le hK'0.le]
  intro i j
  have h7 : κ * |1 - g| ≤ C₁ + 2 * (κ * x) + E := by
    have e1 := mul_le_mul_of_nonneg_left h5 hκ0.le
    have e2 : κ * (C₁ / κ + 2 * x) = C₁ + 2 * (κ * x) := by
      field_simp
    have e3 : 0 ≤ κ * x := by positivity
    rcases abs_cases (1 - g) with ⟨h8, -⟩ | ⟨h8, -⟩ <;> rw [h8] <;> linarith
  have h8 : κ * w ≤ 1 + K * (2 * D ^ 2 * (C₁ + 2 * (κ * x) + E) + K) := by
    have e1 : κ * (m * (1 - g)) ≤ 2 * D ^ 2 * (C₁ + 2 * (κ * x) + E) := by
      calc κ * (m * (1 - g)) = m * (κ * (1 - g)) := mul_left_comm _ _ _
        _ ≤ m * (κ * |1 - g|) := by
          gcongr
          exact le_abs_self _
        _ ≤ 2 * D ^ 2 * (C₁ + 2 * (κ * x) + E) := by gcongr
    linarith [mul_le_mul_of_nonneg_left e1 hK0, sq_nonneg (κ * w - 1 / 2)]
  have h9 : 0 ≤ κ * x := by positivity
  have e1 := mul_le_mul_of_nonneg_left h8 (show 0 ≤ 8 * D ^ 3 by positivity)
  have e2 := mul_le_mul_of_nonneg_left h7 (show 0 ≤ 2 * D ^ 2 by positivity)
  have e3 : (C₂ + (32 * D ^ 5 * K + 4 * D ^ 2)) * (κ * x) ≤ K' * (κ * y) :=
    mul_le_mul (by linarith) (by gcongr) h9 hK'0.le
  linarith [h6 i j]

end SeibergWitten.MovingField
