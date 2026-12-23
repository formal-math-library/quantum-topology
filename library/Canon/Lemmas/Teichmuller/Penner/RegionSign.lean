/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Teichmuller.Penner.CuspCoordinate
import Canon.Lemmas.Teichmuller.Penner.RegionPiece

/-!
# The sign of the commutator of a component over a piece

The generators `A` and `B` of the turns at two ends of a component over a piece are matrices
whose commutator has negative determinant.  At a cusp the other generator moves the fixed point,
as the small horoball of one end does not meet that of the other; two lifts at two ends have
unlinked axes.

## Main statements

* `Teichmuller.IsEndMap.det_commutator_neg`: **the sign** for two ends.
* `Teichmuller.det_commutator_pieceTurn_neg`: for the generators of a component.
-/

open UpperHalfPlane Topology Filter Set MeasureTheory Surface.PointPush
open scoped MatrixGroups

noncomputable section

namespace Teichmuller

/-- Two elements with one action are equal up to sign. -/
theorem eq_or_eq_neg_of_forall_smul {A B : SL(2, ℝ)} (h : ∀ w : ℍ, A • w = B • w) :
    A = B ∨ A = -B := by
  rcases sl2_eq_one_or_neg_one_of_eventually_fix (B⁻¹ * A) UpperHalfPlane.I
    (Eventually.of_forall fun w => by rw [mul_smul, h w, inv_smul_smul]) with e | e
  · exact Or.inl (inv_mul_eq_one.1 e).symm
  · exact Or.inr (by rwa [inv_mul_eq_iff_eq_mul, mul_neg, mul_one] at e)

/-- The determinant of a commutator can be read in coordinates. -/
theorem det_commutator_of_smul {A B a b g : SL(2, ℝ)} (hA : ∀ w : ℍ, A • g • w = g • a • w)
    (hB : ∀ w : ℍ, B • g • w = g • b • w) :
    ((A : Matrix (Fin 2) (Fin 2) ℝ) * B - (B : Matrix (Fin 2) (Fin 2) ℝ) * A).det =
      ((a : Matrix (Fin 2) (Fin 2) ℝ) * b - (b : Matrix (Fin 2) (Fin 2) ℝ) * a).det := by
  have key : ∀ {P Q : SL(2, ℝ)}, (∀ w : ℍ, P • g • w = g • Q • w) →
      P = g * Q * g⁻¹ ∨ P = -(g * Q * g⁻¹) := fun {P Q} h =>
    eq_or_eq_neg_of_forall_smul fun w => by
      rw [mul_smul, mul_smul, ← h, smul_inv_smul]
  have hsign : ∀ (ε δ : ℝ) (P Q : Matrix (Fin 2) (Fin 2) ℝ), ε ^ 2 = 1 → δ ^ 2 = 1 →
      ((ε • P) * (δ • Q) - (δ • Q) * (ε • P)).det = (P * Q - Q * P).det := by
    intro ε δ P Q hε hδ
    rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm δ ε, ← smul_sub, Matrix.det_smul,
      Fintype.card_fin, mul_pow, hε, hδ, one_mul, one_mul]
  obtain ⟨ε, hε, eA⟩ : ∃ ε : ℝ, ε ^ 2 = 1 ∧ (A : Matrix (Fin 2) (Fin 2) ℝ) =
      ε • ((g * a * g⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) := by
    rcases key hA with e | e
    · exact ⟨1, one_pow 2, by rw [e, one_smul]⟩
    · exact ⟨-1, by norm_num, by rw [e, Matrix.SpecialLinearGroup.coe_neg, neg_one_smul]⟩
  obtain ⟨δ, hδ, eB⟩ : ∃ δ : ℝ, δ ^ 2 = 1 ∧ (B : Matrix (Fin 2) (Fin 2) ℝ) =
      δ • ((g * b * g⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) := by
    rcases key hB with e | e
    · exact ⟨1, one_pow 2, by rw [e, one_smul]⟩
    · exact ⟨-1, by norm_num, by rw [e, Matrix.SpecialLinearGroup.coe_neg, neg_one_smul]⟩
  rw [eA, eB, hsign ε δ _ _ hε hδ, ← Matrix.SpecialLinearGroup.coe_mul,
    ← Matrix.SpecialLinearGroup.coe_mul, show g * a * g⁻¹ * (g * b * g⁻¹) = g * (a * b) * g⁻¹ by
      group, show g * b * g⁻¹ * (g * a * g⁻¹) = g * (b * a) * g⁻¹ by group]
  simp only [Matrix.SpecialLinearGroup.coe_mul]
  rw [← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.det_mul, Matrix.det_mul,
    Matrix.SpecialLinearGroup.det_coe, Matrix.SpecialLinearGroup.det_coe, one_mul, mul_one]

/-- The commutator with a translation. -/
theorem det_commutator_trans (t : ℝ) (b : SL(2, ℝ)) :
    ((trans t : Matrix (Fin 2) (Fin 2) ℝ) * b - (b : Matrix (Fin 2) (Fin 2) ℝ) * trans t).det =
      -(t * b 1 0) ^ 2 := by
  simp only [Matrix.det_fin_two, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, trans_apply]
  simp
  ring

/-- The commutator of two dilations with the axes of `1` and of `h`. -/
theorem det_commutator_dil (t s : ℝ) (h : SL(2, ℝ)) :
    ((dil t : Matrix (Fin 2) (Fin 2) ℝ) * (h * dil s * h⁻¹ : SL(2, ℝ)) -
        ((h * dil s * h⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) * dil t).det =
      -((h 0 0 * h 0 1 * h 1 0 * h 1 1) *
        ((Real.exp t - Real.exp (-t)) * (Real.exp s - Real.exp (-s))) ^ 2) := by
  simp only [Matrix.det_fin_two, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, dil_apply,
    Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  simp
  ring

/-- Translations about two points commute past a change of coordinates only if it fixes
infinity. -/
theorem lowerLeft_eq_zero_of_trans {M : SL(2, ℝ)} {a b : ℝ} (ha : a ≠ 0)
    (h : ∀ w : ℍ, M • trans a • w = trans b • M • w) : M 1 0 = 0 := by
  rcases eq_or_eq_neg_of_forall_smul (A := M * trans a) (B := trans b * M) fun w => by
    rw [mul_smul, mul_smul, h] with e | e
  · have h11 := congrArg (fun P : SL(2, ℝ) => P 1 1) e
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
      trans_apply] at h11
    simp [ha] at h11
    exact h11
  · have h10 := congrArg (fun P : SL(2, ℝ) => P 1 0) e
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_neg,
      Matrix.neg_apply, Matrix.mul_apply, Fin.sum_univ_two, trans_apply] at h10
    simp at h10
    linarith

variable {S : Type*} [TopologicalSpace S] [T2Space S] {Δ : Subgroup SL(2, ℝ)} {p : ℍ → S}
  {κ : Type*} [Finite κ] {c : κ → C(Circle, S)} {R : Set ℍ} {q q' : ℍ → ℂ}
  {E E' : C(leftHalfPlane, ℍ)} {A B : SL(2, ℝ)}
  (hp : IsUniformization Δ p) (hc : IsPantsSystem c) (hR : IsOpen R) (hconn : IsPreconnected R)
  (hfree : ∀ z ∈ R, p z ∉ ⋃ i, range (c i))
  (hfr : ∀ z ∈ frontier R, p z ∈ ⋃ i, range (c i))
  {D : Set ℍ} (hD : MeasurableSet D) (hDsurj : p '' D = univ) (hDfin : volume D < ⊤)
  (hq : IsPieceChart Δ R q) (hq' : IsPieceChart Δ R q')
  (hfar : ∀ z ∈ R, ‖q z‖ < 1 / 2 → ¬ ‖q' z‖ < 1 / 2)

include hp hc hR hconn hfree hfr hD hDsurj hDfin hq hq' hfar

/-- At a cusp the turn of another end moves the fixed point. -/
theorem IsEndMap.lowerLeft_ne_zero (hE : IsEndMap Δ R q E A) (hE' : IsEndMap Δ R q' E' B)
    {g : SL(2, ℝ)} {t : ℝ} (hg : ∀ w : ℍ, A • g • w = g • trans t • w)
    {Y : ℝ} (hY : ∀ w : ℍ, Y < w.im → g • w ∈ E '' {w | w.1.re < -Real.log 2}) :
    (g⁻¹ * B * g) 1 0 ≠ 0 := by
  intro h0
  set b := g⁻¹ * B * g with hb
  have hBg : ∀ w : ℍ, B • g • w = g • b • w := fun w => by
    rw [hb, mul_smul, mul_smul, smul_inv_smul]
  have hb00 : b 0 0 ≠ 0 := fun e => by
    have := sl2_det b
    rw [h0, e] at this
    simp at this
  have hbim : ∀ w : ℍ, (b • w).im = b 0 0 ^ 2 * w.im := fun w => by
    have := congrArg Complex.im (smul_coe_of_lower_left_eq_zero h0 w)
    rwa [Complex.add_im, Complex.im_ofReal_mul, Complex.ofReal_im, add_zero] at this
  obtain ⟨y, hy1, hy2⟩ : ∃ y : ℝ, Y < y ∧ Y < b 0 0 ^ 2 * y := by
    generalize b 0 0 = r at hb00
    have hr : 0 < r ^ 2 := sq_pos_of_ne_zero hb00
    refine ⟨max Y (Y / r ^ 2) + 1, lt_add_of_le_of_pos (le_max_left _ _) one_pos, ?_⟩
    calc Y = r ^ 2 * (Y / r ^ 2) := by field_simp
      _ < r ^ 2 * (max Y (Y / r ^ 2) + 1) :=
        mul_lt_mul_of_pos_left (lt_add_of_le_of_pos (le_max_right _ _) one_pos) hr
  have hy0 : 0 < max y 1 := lt_max_of_lt_right one_pos
  let w₀ : ℍ := ⟨⟨0, max y 1⟩, hy0⟩
  have him : w₀.im = max y 1 := rfl
  have h2 : Y < (b • w₀).im := by
    rw [hbim, him]
    exact hy2.trans_le (mul_le_mul_of_nonneg_left (le_max_left _ _) (sq_nonneg _))
  obtain ⟨v, -, hv⟩ := hY w₀ (hy1.trans_le (le_max_left _ _))
  obtain ⟨v', -, hv'⟩ := hY (b • w₀) h2
  rw [← hBg, ← hv] at hv'
  have hBR : ∀ z ∈ R, B • z ∈ R := hq'.smul_mem B hE'.mem_group _ (hE'.mem v)
    (hE'.turn_eq v ▸ hE'.mem _)
  obtain ⟨n, hn⟩ := hE.exists_zpow (w := v) (w' := v')
    (by rw [hv', hq.apply_smul hE'.mem_group (hE.mem v) (hBR _ (hE.mem v))])
  have hBA : ∀ w : ℍ, B • g • w = g • trans (n * t) • w := fun w => by
    rw [hp.smul_eq_smul hE'.mem_group (Δ.zpow_mem hE.mem_group n) (z := E v) (hv' ▸ hn),
      zpow_smul_of_smul hg, trans_zpow]
  rcases hE'.exists_translation_or_lift hp hc hR hconn hfree hfr hq' hD hDsurj hDfin with
    ⟨g', s, -, hg', Y', hY'⟩ | ⟨i, l, N, hl, -, hN, hNl, -, -, hor⟩
  · have hn0 : (n : ℝ) * t ≠ 0 := fun e => by
      refine hE'.smul_ne hq' hp hc hR hfree hfr (g • UpperHalfPlane.I) ?_
      rw [hBA, e, trans_zero, one_smul]
    have hM := lowerLeft_eq_zero_of_trans (M := g'⁻¹ * g) (b := s) hn0 fun w => by
      rw [mul_smul, ← hBA, mul_smul, ← smul_inv_smul g' (g • w), hg', inv_smul_smul,
        inv_smul_smul]
    have hM00 : (g'⁻¹ * g) 0 0 ≠ 0 := fun e => by
      have := sl2_det (g'⁻¹ * g)
      rw [hM, e] at this
      simp at this
    have h4 : 0 < (g'⁻¹ * g) 0 0 ^ 2 := by positivity
    let u : ℍ := ⟨⟨0, max (max Y 1) ((|Y'| + 1) / (g'⁻¹ * g) 0 0 ^ 2) + 1⟩, by
      have := le_max_left (max Y 1) ((|Y'| + 1) / (g'⁻¹ * g) 0 0 ^ 2)
      have := le_max_right Y 1
      show 0 < _ + (1 : ℝ)
      linarith⟩
    have huY : Y < u.im := by
      have := le_max_left (max Y 1) ((|Y'| + 1) / (g'⁻¹ * g) 0 0 ^ 2)
      have := le_max_left Y 1
      show Y < _ + (1 : ℝ)
      linarith
    have huY' : Y' < ((g'⁻¹ * g) • u).im := by
      have e := congrArg Complex.im (smul_coe_of_lower_left_eq_zero hM u)
      rw [Complex.add_im, Complex.im_ofReal_mul, Complex.ofReal_im, add_zero] at e
      have h5 := (div_le_iff₀' h4).1 (le_max_right (max Y 1) ((|Y'| + 1) / (g'⁻¹ * g) 0 0 ^ 2))
      rw [show ((g'⁻¹ * g) • u).im = _ from e]
      show Y' < _ * (_ + (1 : ℝ))
      nlinarith [le_abs_self Y']
    obtain ⟨w, hw, hwu⟩ := hY u huY
    obtain ⟨w', hw', hwu'⟩ := hY' _ huY'
    rw [mul_smul, smul_inv_smul, ← hwu] at hwu'
    have h6 : ∀ v : leftHalfPlane, v.1.re < -Real.log 2 → ‖Complex.exp v.1‖ < 1 / 2 :=
      fun v hv => by
        rw [Complex.norm_exp, ← Real.lt_log_iff_exp_lt (by norm_num), one_div, Real.log_inv]
        exact hv
    refine hfar _ (hE.mem w) ?_ ?_
    · rw [hE.apply_eq]
      exact h6 w hw
    · rw [← hwu', hE'.apply_eq]
      exact h6 w' hw'
  · obtain ⟨r, hr⟩ : ∃ r : ℝ, ∀ w : ℍ, N • g • w = g • trans r • w := by
      rcases hor with h | h
      · exact ⟨n * t, fun w => by rw [← h, hBA]⟩
      · refine ⟨((-1 : ℤ) : ℝ) * (n * t), fun w => ?_⟩
        have hNB : ∀ z : ℍ, N • z = B ^ (-1 : ℤ) • z := fun z => by
          rw [zpow_neg_one, eq_inv_smul_iff, h, inv_smul_smul]
        rw [hNB, zpow_smul_of_smul hBA, trans_zpow]
    have h2 := (exists_axis_coordinate hp hc hl hN hNl).1
    rw [abs_trace_eq_two_of_trans hr] at h2
    exact lt_irrefl 2 h2

/-- **The sign for two ends.** The turns of ends over two different punctures have a commutator
of negative determinant. -/
theorem IsEndMap.det_commutator_neg (hE : IsEndMap Δ R q E A) (hE' : IsEndMap Δ R q' E' B) :
    ((A : Matrix (Fin 2) (Fin 2) ℝ) * B - (B : Matrix (Fin 2) (Fin 2) ℝ) * A).det < 0 := by
  have hcusp : ∀ {P Q : SL(2, ℝ)} {g : SL(2, ℝ)} {t : ℝ}, t ≠ 0 →
      (∀ w : ℍ, P • g • w = g • trans t • w) → (g⁻¹ * Q * g) 1 0 ≠ 0 →
      ((P : Matrix (Fin 2) (Fin 2) ℝ) * Q - (Q : Matrix (Fin 2) (Fin 2) ℝ) * P).det < 0 := by
    intro P Q g t ht hP hQ
    rw [det_commutator_of_smul hP (b := g⁻¹ * Q * g) (fun w => by
      rw [mul_smul, mul_smul, smul_inv_smul]), det_commutator_trans, neg_lt_zero]
    positivity
  rcases hE.exists_translation_or_lift hp hc hR hconn hfree hfr hq hD hDsurj hDfin with
    ⟨g, t, ht, hg, Y, hY⟩ | ⟨i, l, N, hl, hlR, hN, hNl, hlim, -, hor⟩
  · exact hcusp ht hg (hE.lowerLeft_ne_zero hp hc hR hconn hfree hfr hD hDsurj hDfin hq hq' hfar
      hE' hg hY)
  rcases hE'.exists_translation_or_lift hp hc hR hconn hfree hfr hq' hD hDsurj hDfin with
    ⟨g, t, ht, hg, Y, hY⟩ | ⟨j, m, M, hm, -, hM, hMm, hlim', -, hor'⟩
  · rw [← neg_sub, Matrix.det_neg, Fintype.card_fin, neg_one_sq, one_mul]
    exact hcusp ht hg (hE'.lowerLeft_ne_zero hp hc hR hconn hfree hfr hD hDsurj hDfin hq' hq
      (fun z hz h1 h2 => hfar z hz h2 h1) hE hg hY)
  have hne : range l ≠ range m := fun e => by
    have hu : l 0 ∈ range m := e ▸ mem_range_self 0
    have := mem_closure_iff_nhdsWithin_neBot.1 (hlR (mem_range_self 0)).1
    obtain ⟨z, ⟨h1, h2⟩, hz⟩ := (((NormedAddGroup.tendsto_nhds_zero.1
      (hlim _ (mem_range_self 0)) (1 / 2) (by norm_num)).and (NormedAddGroup.tendsto_nhds_zero.1
      (hlim' _ hu) (1 / 2) (by norm_num))).and self_mem_nhdsWithin).exists
    exact hfar z hz h1 h2
  obtain ⟨-, g, t, ht, hg, k, hk⟩ := exists_axis_coordinate hp hc hl hN hNl
  obtain ⟨-, g', s, hs, hg', k', hk'⟩ := exists_axis_coordinate hp hc hm hM hMm
  have hpos := axes_unlinked hp hc hl hm hne hN hM ht.ne' hs.ne' hg hg' hk hk'
  have hdil : ∀ {P Q r : SL(2, ℝ)} {u : ℝ}, u ≠ 0 → (∀ w : ℍ, Q • r • w = r • dil u • w) →
      ((∀ z : ℍ, P • z = Q • z) ∨ ∀ z : ℍ, P • z = Q⁻¹ • z) →
      ∃ v : ℝ, v ≠ 0 ∧ ∀ w : ℍ, P • r • w = r • dil v • w := by
    intro P Q r u hu hQ h
    rcases h with h | h
    · exact ⟨u, hu, fun w => (h _).trans (hQ w)⟩
    · refine ⟨((-1 : ℤ) : ℝ) * u, mul_ne_zero (by norm_num) hu, fun w => ?_⟩
      rw [h, ← zpow_neg_one, zpow_smul_of_smul hQ, dil_zpow]
  obtain ⟨a, ha, hAa⟩ := hdil ht.ne' hg hor
  obtain ⟨b, hb, hBb⟩ := hdil hs.ne' hg' hor'
  rw [det_commutator_of_smul hAa (b := g⁻¹ * g' * dil b * (g⁻¹ * g')⁻¹) (fun w => by
    rw [mul_smul, mul_smul, mul_smul, smul_inv_smul, ← hBb, mul_inv_rev, inv_inv, mul_smul,
      smul_inv_smul]), det_commutator_dil, neg_lt_zero]
  have hexp : ∀ {x : ℝ}, x ≠ 0 → Real.exp x - Real.exp (-x) ≠ 0 := fun {x} hx e =>
    hx (by have := Real.exp_injective (sub_eq_zero.1 e); linarith)
  exact mul_pos hpos (pow_two_pos_of_ne_zero (mul_ne_zero (hexp ha) (hexp hb)))

omit hq' hfar in
/-- **The sign for a component.** The generators of a component over a piece have a commutator of
negative determinant. -/
theorem det_commutator_pieceTurn_neg {E : Fin 3 → C(leftHalfPlane, ℍ)}
    (hE : ∀ k, IsEndMap Δ R (fun z => toZero k (q z)) (E k) (pieceTurn A B k)) :
    ((A : Matrix (Fin 2) (Fin 2) ℝ) * B - (B : Matrix (Fin 2) (Fin 2) ℝ) * A).det < 0 :=
  (hE 0).det_commutator_neg hp hc hR hconn hfree hfr hD hDsurj hDfin (hq.comp 0) (hq.comp 1)
    (fun z _ h1 h2 => by
      have h3 : 1 ≤ ‖q z‖ + ‖1 - q z‖ := by simpa using norm_add_le (q z) (1 - q z)
      simp [toZero] at h1 h2
      linarith) (hE 1)

end Teichmuller
