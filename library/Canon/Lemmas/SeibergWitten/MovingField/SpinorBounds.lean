/-
The size of the spinor for a large field that varies.
-/
import Canon.Lemmas.SeibergWitten.MovingField.InteriorMaximum
import Canon.Lemmas.SeibergWitten.MovingField.VacuumBounds

/-!
# The size of the spinor for a large field that varies

The length of a solution is at most a little larger than that of the vacuum, and the part of the
spinor across the vacuum is small. Both follow from the maximum principle inside a ball: the
Laplacian of the difference of the squares of the lengths contains this difference with a large
factor.

## Main results

* `SeibergWitten.MovingField.exists_norm_sq_le`: a solution is bounded.
* `SeibergWitten.MovingField.exists_defect_nonneg`: a solution is not much longer than the vacuum.
* `SeibergWitten.MovingField.exists_secondPart_le`: the size of the second part.
-/

open Complex EmbeddedContact Metric SeibergWitten.ZeroLine
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.MovingField

variable {κ D r : ℝ} {s t α β : ℂ × ℂ → ℂ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {U : Set (ℂ × ℂ)}
  {p : ℂ × ℂ}

private theorem two_le : (2 : WithTop ℕ∞) ≤ ∞ := by
  norm_cast

private theorem flatLaplacian_add_mul_add {f g : ℂ × ℂ → ℝ} (hf : ContDiffAt ℝ 2 f p)
    (hg : ContDiffAt ℝ 2 g p) (a c : ℝ) :
    flatLaplacian (fun q => f q + (a * g q + c)) p = flatLaplacian f p + a * flatLaplacian g p := by
  have h0 : flatLaplacian (fun _ : ℂ × ℂ => c) p = 0 := by simp [flatLaplacian]
  rw [flatLaplacian_add hf (by fun_prop),
    flatLaplacian_add (f := fun q => a * g q) (by fun_prop) contDiffAt_const,
    flatLaplacian_const_mul hg, h0, add_zero]

/-- **A solution is bounded** inside. -/
theorem exists_norm_sq_le (D : ℝ) {r : ℝ} (hr : 0 < r) : ∃ K : ℝ, 0 < K ∧ ∀ κ, 1 ≤ κ →
    ∀ {U : Set (ℂ × ℂ)} {s t α β : ℂ × ℂ → ℂ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {p : ℂ × ℂ},
      IsVacuumOn D U s t → IsSolutionOn κ (fun p => ‖s p‖ ^ 2 - ‖t p‖ ^ 2)
        (fun p => conj (s p) * t p) U A α β → closedBall p r ⊆ U →
      ‖α p‖ ^ 2 + ‖β p‖ ^ 2 ≤ K := by
  refine ⟨2 * D ^ 2 + 32 / r ^ 2, by positivity, fun κ hκ U s t α β A p hs hα hp => ?_⟩
  have hd := (hs.contDiffOn_defect hα).of_le (m := 2) two_le
  have hm := hs.contDiffOn_norm_sq.of_le two_le
  have hg : (fun q => ‖α q‖ ^ 2 + ‖β q‖ ^ 2 - 2 * D ^ 2) =
      fun q => (‖s q‖ ^ 2 + ‖t q‖ ^ 2) + (-1 * defect s t α β q + -(2 * D ^ 2)) := by
    funext q
    simp only [defect]
    ring
  have key := le_of_sq_le_flatLaplacian (g := fun q => ‖α q‖ ^ 2 + ‖β q‖ ^ 2 - 2 * D ^ 2)
    (l := 2 * κ) hs.isOpen (by rw [hg]; fun_prop) hr hp (by positivity) fun q hq hq0 => by
      have hqU := hp hq
      have hU := hs.isOpen.mem_nhds hqU
      rw [hg, flatLaplacian_add_mul_add (f := fun q => ‖s q‖ ^ 2 + ‖t q‖ ^ 2) (hm.contDiffAt hU)
        (hd.contDiffAt hU), flatLaplacian_defect hs hα hqU]
      have h1 := hs.norm_sq_le hqU
      have h2 : 0 ≤ gradientSq A α q := gradientSq_nonneg α
      have h3 : 0 ≤ gradientSq A β q := gradientSq_nonneg β
      have h4 : 0 ≤ κ * ‖secondPart s t α β q‖ ^ 2 := by positivity
      have h5 : (‖α q‖ ^ 2 + ‖β q‖ ^ 2 - 2 * D ^ 2) ^ 2 ≤
          (‖α q‖ ^ 2 + ‖β q‖ ^ 2) * -defect s t α β q := by
        rw [sq]
        refine mul_le_mul (by nlinarith [sq_nonneg D]) ?_ hq0.le (by positivity)
        simp only [defect]
        linarith
      nlinarith [mul_le_mul_of_nonneg_left h5 (show 0 ≤ 2 * κ by positivity)]
  have h6 : 64 / (2 * κ * r ^ 2) ≤ 32 / r ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg r, mul_le_mul_of_nonneg_right hκ (sq_nonneg r)]
  linarith

/-- The exponential function decays faster than powers. -/
theorem exp_neg_le {l s : ℝ} (hl : 0 < l) (hs : 0 < s) :
    Real.exp (-(√l * s / 4)) ≤ 32 / (l * s ^ 2) ∧
      Real.exp (-(√l * s / 4)) ≤ 6144 / (l ^ 2 * s ^ 4) := by
  have hx : 0 ≤ √l * s / 4 := by positivity
  have h2 := Real.pow_div_factorial_le_exp _ hx 2
  have h4 := Real.pow_div_factorial_le_exp _ hx 4
  have e2 : (√l * s / 4) ^ 2 / (Nat.factorial 2 : ℝ) = l * s ^ 2 / 32 := by
    rw [div_pow, mul_pow, Real.sq_sqrt hl.le]
    norm_num [Nat.factorial]
    ring
  have e4 : (√l * s / 4) ^ 4 / (Nat.factorial 4 : ℝ) = l ^ 2 * s ^ 4 / 6144 := by
    rw [div_pow, mul_pow, show √l ^ 4 = (√l ^ 2) ^ 2 by ring, Real.sq_sqrt hl.le]
    norm_num [Nat.factorial]
    ring
  rw [e2] at h2
  rw [e4] at h4
  rw [Real.exp_neg, ← inv_div (l * s ^ 2) 32, ← inv_div (l ^ 2 * s ^ 4) 6144]
  exact ⟨inv_anti₀ (by positivity) h2, inv_anti₀ (by positivity) h4⟩

/-- **A solution is not much longer than the vacuum** inside. -/
theorem exists_defect_nonneg (D : ℝ) {r : ℝ} (hr : 0 < r) : ∃ K : ℝ, 0 < K ∧ ∀ κ, 1 ≤ κ →
    ∀ {U : Set (ℂ × ℂ)} {s t α β : ℂ × ℂ → ℂ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {p : ℂ × ℂ},
      IsVacuumOn D U s t → IsSolutionOn κ (fun p => ‖s p‖ ^ 2 - ‖t p‖ ^ 2)
        (fun p => conj (s p) * t p) U A α β → closedBall p r ⊆ U →
      0 ≤ defect s t α β p + K / κ := by
  obtain ⟨C, hC, hq⟩ := exists_norm_sq_le D (half_pos hr)
  rcases le_or_gt D 0 with hD | hD
  · exact ⟨1, one_pos, fun κ _ U s t α β A p hs _ hp =>
      absurd (hs.pos (hp (mem_closedBall_self hr.le))) hD.not_gt⟩
  obtain ⟨B, hB, hΔ⟩ := exists_abs_flatLaplacian_le D
  refine ⟨B * D / 2 + 128 * C * D / r ^ 2, by positivity, fun κ hκ U s t α β A p hs hα hp => ?_⟩
  have hd := (hs.contDiffOn_defect hα).of_le two_le
  have hκ0 : 0 < κ := by linarith
  have hb {q} (hq : q ∈ closedBall p (r / 2)) : closedBall q (r / 2) ⊆ U :=
    (closedBall_subset_closedBall' (by linarith [mem_closedBall.1 hq])).trans hp
  have key := le_of_le_flatLaplacian (g := fun q => -1 * defect s t α β q) (l := 2 * κ / D)
    (N := B) (B := C) hs.isOpen (by fun_prop) (half_pos hr)
    (hb (mem_closedBall_self (by positivity))) (by positivity) hB.le hC.le
    (fun q hqp => by
      have h1 := hq κ hκ hs hα (hb hqp)
      have h2 : 0 ≤ ‖s q‖ ^ 2 + ‖t q‖ ^ 2 := by positivity
      simp only [defect]
      linarith) fun q hqp hq0 => by
      have hqU := hb hqp (mem_closedBall_self (by positivity))
      rw [flatLaplacian_const_mul (hd.contDiffAt (hs.isOpen.mem_nhds hqU)),
        flatLaplacian_defect hs hα hqU]
      have h1 := (abs_le.1 (hΔ hs q hqU)).2
      have h2 : 0 ≤ gradientSq A α q := gradientSq_nonneg α
      have h3 : 0 ≤ gradientSq A β q := gradientSq_nonneg β
      have h4 : 0 ≤ κ * ‖secondPart s t α β q‖ ^ 2 := by positivity
      have h5 : 1 / D ≤ ‖α q‖ ^ 2 + ‖β q‖ ^ 2 := by
        rw [div_le_iff₀ hD]
        have := hs.one_le q hqU
        have h6 : ‖s q‖ ^ 2 + ‖t q‖ ^ 2 ≤ ‖α q‖ ^ 2 + ‖β q‖ ^ 2 := by
          simp only [defect] at hq0
          linarith
        nlinarith
      have h7 := mul_le_mul_of_nonneg_right h5 hq0.le
      have h8 := mul_le_mul_of_nonneg_left h7 (show 0 ≤ 2 * κ by positivity)
      have h9 : 2 * κ / D * (-1 * defect s t α β q) =
        2 * κ * (1 / D * (-1 * defect s t α β q)) := by ring
      rw [h9]
      linarith
  have h1 := mul_le_mul_of_nonneg_left (exp_neg_le (l := 2 * κ / D) (by positivity)
    (half_pos hr)).1 (show 0 ≤ 2 * C by positivity)
  have h2 : B / (2 * κ / D) + 2 * C * (32 / (2 * κ / D * (r / 2) ^ 2)) =
      (B * D / 2 + 128 * C * D / r ^ 2) / κ := by
    field_simp
    ring
  linarith

/-- The Laplacian of the square of the length of the second part. -/
private theorem le_flatLaplacian_secondPart {K : ℝ} (hκ : 0 < κ) (hs : IsVacuumOn D U s t)
    (hα : IsSolutionOn κ (fun p => ‖s p‖ ^ 2 - ‖t p‖ ^ 2) (fun p => conj (s p) * t p) U A α β)
    (hp : p ∈ U) (hK : ‖connectionLaplacian A (secondPart s t α β) p - κ * (‖α p‖ ^ 2 + ‖β p‖ ^ 2 +
      ‖s p‖ ^ 2 + ‖t p‖ ^ 2 : ℝ) * secondPart s t α β p‖ ≤
        K * (√(gradientSq A α p + gradientSq A β p) + √(‖α p‖ ^ 2 + ‖β p‖ ^ 2))) :
    κ * (2 * (‖α p‖ ^ 2 + ‖β p‖ ^ 2) + (‖s p‖ ^ 2 + ‖t p‖ ^ 2)) * (κ * ‖secondPart s t α β p‖ ^ 2) -
      2 * D * K ^ 2 * (gradientSq A α p + gradientSq A β p + (‖α p‖ ^ 2 + ‖β p‖ ^ 2)) ≤
        κ * flatLaplacian (fun q => ‖secondPart s t α β q‖ ^ 2) p := by
  have hD := hs.pos hp
  have hU := hs.isOpen.mem_nhds hp
  rw [flatLaplacian_norm_sq (hα.contDiffOn_form.contDiffAt hU)
    ((hs.contDiffOn_secondPart hα).contDiffAt hU)]
  set v := secondPart s t α β p
  set L := connectionLaplacian A (secondPart s t α β) p
  set q := ‖α p‖ ^ 2 + ‖β p‖ ^ 2 with hq
  set G := gradientSq A α p + gradientSq A β p with hG
  have hq0 : 0 ≤ q := by positivity
  have hG0 : 0 ≤ G := add_nonneg (gradientSq_nonneg α) (gradientSq_nonneg β)
  have hm := hs.one_le p hp
  set m := ‖s p‖ ^ 2 + ‖t p‖ ^ 2
  rw [show q + ‖s p‖ ^ 2 + ‖t p‖ ^ 2 = q + m by simp only [m]; ring] at hK
  have h1 : (conj v * L).re = (conj v * (L - κ * (q + m : ℝ) * v)).re + κ * (q + m) * ‖v‖ ^ 2 := by
    rw [mul_sub, sub_re, show conj v * (κ * (q + m : ℝ) * v) =
      ((κ * (q + m) : ℝ) : ℂ) * (conj v * v) by push_cast; ring, conj_mul', ← ofReal_pow,
      ← ofReal_mul, ofReal_re]
    ring
  have h2 : -(‖v‖ * (K * (√G + √q))) ≤ (conj v * (L - κ * (q + m : ℝ) * v)).re := by
    refine (neg_le_neg ?_).trans (neg_abs_le _)
    refine (abs_re_le_norm _).trans ?_
    rw [norm_mul, RCLike.norm_conj]
    gcongr
  have h3 : 0 ≤ gradientSq A (secondPart s t α β) p := gradientSq_nonneg _
  have h4 : (√G + √q) ^ 2 ≤ 2 * (G + q) := by
    nlinarith [sq_nonneg (√G - √q), Real.sq_sqrt hG0, Real.sq_sqrt hq0]
  have h5 : 2 * (κ * ‖v‖) * (K * (√G + √q)) ≤
      m * (κ * ‖v‖) ^ 2 + 2 * D * K ^ 2 * (G + q) := by
    have h6 := sq_nonneg (κ * ‖v‖ - D * (K * (√G + √q)))
    have h7 : (κ * ‖v‖) ^ 2 ≤ D * m * (κ * ‖v‖) ^ 2 := by
      nlinarith [sq_nonneg (κ * ‖v‖)]
    have h8 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ D ^ 2 * K ^ 2 by positivity)
    refine le_of_mul_le_mul_left ?_ hD
    nlinarith
  rw [h1]
  nlinarith [mul_nonneg hκ.le h3, mul_le_mul_of_nonneg_left h2 hκ.le]

private theorem mul_sub_le {m q h V N : ℝ} (hD : 0 < D) (hκ : 0 < κ) (hN : 0 < N) (hm : 1 ≤ D * m)
    (hh : h = m - q) (hq : 0 ≤ q) (hV : 0 ≤ V) (hg : 0 < V - N * (h + N / κ)) :
    κ / D * (V - N * (h + N / κ)) ≤ κ * (2 * q + m) * V - 2 * N * κ * q * h := by
  have h1 : 0 < N * (N / κ) := by positivity
  have h2 : 0 < V - N * h := by linarith
  have h3 : V - N * h ≤ D * (2 * q * (V - N * h) + m * V) := by
    rcases le_or_gt 0 h with h0 | h0
    · have h4 : V - N * h ≤ V := by linarith [mul_nonneg hN.le h0]
      have h5 := mul_le_mul_of_nonneg_right hm hV
      have h6 := mul_nonneg hD.le (mul_nonneg hq h2.le)
      linarith
    · have h4 := mul_le_mul_of_nonneg_right hm h2.le
      have h5 := mul_le_mul_of_nonneg_right (show m ≤ q by linarith) (mul_pos hD h2).le
      have h6 := mul_nonneg (show 0 ≤ D * m by linarith) hV
      linarith [mul_nonneg hD.le (mul_nonneg hq h2.le)]
  rw [div_mul_eq_mul_div, div_le_iff₀ hD]
  have h4 := mul_le_mul_of_nonneg_left (show V - N * (h + N / κ) ≤ V - N * h by linarith) hκ.le
  linarith [mul_le_mul_of_nonneg_left h3 hκ.le]

/-- **The size of the spinor** and of its second part. -/
theorem exists_secondPart_le (D : ℝ) {r : ℝ} (hr : 0 < r) : ∃ K : ℝ, 0 < K ∧ ∀ κ, K ≤ κ →
    ∀ {U : Set (ℂ × ℂ)} {s t α β : ℂ × ℂ → ℂ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {p : ℂ × ℂ},
      IsVacuumOn D U s t → IsSolutionOn κ (fun p => ‖s p‖ ^ 2 - ‖t p‖ ^ 2)
        (fun p => conj (s p) * t p) U A α β → closedBall p r ⊆ U →
      0 ≤ defect s t α β p + K / κ ∧
        κ * ‖secondPart s t α β p‖ ^ 2 ≤ K * (defect s t α β p + K / κ) := by
  obtain ⟨C, hC, hq⟩ := exists_norm_sq_le D (half_pos hr)
  obtain ⟨C', hC', hh⟩ := exists_defect_nonneg D (half_pos hr)
  obtain ⟨M, -, hM⟩ := exists_norm_connectionLaplacian_sub_le D
  obtain ⟨B, hB, hΔ⟩ := exists_abs_flatLaplacian_le D
  rcases le_or_gt D 0 with hD | hD
  · exact ⟨1, one_pos, fun κ _ U s t α β A p hs _ hp =>
      absurd (hs.pos (hp (mem_closedBall_self hr.le))) hD.not_gt⟩
  set N := D * M ^ 2 + C' with hN
  set R := 2 * D * M ^ 2 * C + N * B with hR
  set E := D * R + 393216 * C * D ^ 4 / r ^ 4 with hE
  have hN0 : 0 < N := by positivity
  have hR0 : 0 < R := by positivity
  have hE0 : 0 < E := by positivity
  refine ⟨N + C' + E + 1, by positivity, fun κ hκ U s t α β A p hs hα hp => ?_⟩
  have hκ1 : 1 ≤ κ := by linarith
  have hκ0 : 0 < κ := by linarith
  have hd := (hs.contDiffOn_defect hα).of_le two_le
  have hv := ((hs.contDiffOn_secondPart hα).norm_sq ℝ).of_le two_le
  have hb {q} (hq : q ∈ closedBall p (r / 2)) : closedBall q (r / 2) ⊆ U :=
    (closedBall_subset_closedBall' (by linarith [mem_closedBall.1 hq])).trans hp
  have hg : (fun q => κ * ‖secondPart s t α β q‖ ^ 2 - N * (defect s t α β q + N / κ)) =
      fun q => κ * ‖secondPart s t α β q‖ ^ 2 + (-N * defect s t α β q + -(N ^ 2 / κ)) := by
    funext q
    ring
  have key := le_of_le_flatLaplacian (l := κ / D) (N := R) (B := 2 * D ^ 2 * C * κ)
    (g := fun q => κ * ‖secondPart s t α β q‖ ^ 2 - N * (defect s t α β q + N / κ)) hs.isOpen
    (by rw [hg]; fun_prop) (half_pos hr) (hb (mem_closedBall_self (by positivity)))
    (by positivity) hR0.le (by positivity) (fun q hqp => by
      have hqU := hb hqp (mem_closedBall_self (by positivity))
      have h1 := hh κ hκ1 hs hα (hb hqp)
      have h2 : C' / κ ≤ N / κ := by
        gcongr
        rw [hN]
        nlinarith [mul_nonneg hD.le (sq_nonneg M)]
      have h3 := (norm_secondPart_sq_le (s := s) (t := t) (α := α) (β := β) (p := q)).trans
        (mul_le_mul (hs.norm_sq_le hqU) (hq κ hκ1 hs hα (hb hqp)) (by positivity) (by positivity))
      have h4 := mul_le_mul_of_nonneg_left h3 hκ0.le
      have h5 := mul_nonneg hN0.le (h1.trans (by linarith : _ ≤ defect s t α β q + N / κ))
      linarith) fun q hqp hq0 => by
      have hqU := hb hqp (mem_closedBall_self (by positivity))
      have hU := hs.isOpen.mem_nhds hqU
      rw [hg, flatLaplacian_add_mul_add (f := fun q => κ * ‖secondPart s t α β q‖ ^ 2)
        (contDiffAt_const.mul (hv.contDiffAt hU)) (hd.contDiffAt hU),
        flatLaplacian_const_mul (hv.contDiffAt hU), flatLaplacian_defect hs hα hqU]
      have h1 := le_flatLaplacian_secondPart hκ0 hs hα hqU (hM hs hα q hqU).1
      have h2 := (abs_le.1 (hΔ hs q hqU)).2
      have h3 : 0 ≤ gradientSq A α q + gradientSq A β q :=
        add_nonneg (gradientSq_nonneg α) (gradientSq_nonneg β)
      have h4 := hq κ hκ1 hs hα (hb hqp)
      have h5 := hs.one_le q hqU
      have h6 : defect s t α β q = ‖s q‖ ^ 2 + ‖t q‖ ^ 2 - (‖α q‖ ^ 2 + ‖β q‖ ^ 2) := rfl
      have h7 : 0 ≤ ‖α q‖ ^ 2 + ‖β q‖ ^ 2 := by positivity
      have h8 : 0 ≤ κ * ‖secondPart s t α β q‖ ^ 2 := by positivity
      have h9 : κ / D * (κ * ‖secondPart s t α β q‖ ^ 2 - N * (defect s t α β q + N / κ)) ≤
          κ * (2 * (‖α q‖ ^ 2 + ‖β q‖ ^ 2) + (‖s q‖ ^ 2 + ‖t q‖ ^ 2)) *
            (κ * ‖secondPart s t α β q‖ ^ 2) -
              2 * N * κ * (‖α q‖ ^ 2 + ‖β q‖ ^ 2) * defect s t α β q :=
        mul_sub_le hD hκ0 hN0 h5 h6 h7 h8 hq0
      have h10 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 2 * D * M ^ 2 by positivity)
      have h11 : D * M ^ 2 * (gradientSq A α q + gradientSq A β q) ≤
          N * (gradientSq A α q + gradientSq A β q) :=
        mul_le_mul_of_nonneg_right (by rw [hN]; linarith) h3
      have h12 := mul_le_mul_of_nonneg_left h2 hN0.le
      have h13 := mul_nonneg hN0.le h8
      rw [hR]
      linarith
  have h1 := mul_le_mul_of_nonneg_left (exp_neg_le (l := κ / D) (by positivity)
    (half_pos hr)).2 (show 0 ≤ 2 * (2 * D ^ 2 * C * κ) by positivity)
  have h2 : R / (κ / D) + 2 * (2 * D ^ 2 * C * κ) * (6144 / ((κ / D) ^ 2 * (r / 2) ^ 4)) =
      E / κ := by
    rw [hE]
    field_simp
    ring
  have h3 := hh κ hκ1 hs hα (hb (mem_closedBall_self (by positivity)))
  refine ⟨h3.trans (by gcongr; linarith), ?_⟩
  have h4 := mul_nonneg (show 0 ≤ C' + E + 1 by positivity) h3
  have h5 : N * (N / κ) + E / κ ≤
      (N + C' + E + 1) * ((N + C' + E + 1) / κ) - (C' + E + 1) * (C' / κ) := by
    rw [← mul_div_assoc, ← mul_div_assoc, ← mul_div_assoc, ← add_div, ← sub_div]
    gcongr
    nlinarith [mul_pos hN0 hC', mul_pos hN0 hE0, mul_pos hC' hE0]
  linarith

end SeibergWitten.MovingField
