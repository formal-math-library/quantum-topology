/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Teichmuller.Penner.PantsSeamPair

/-!
# No seam between two consecutive feet

Between the perpendiculars into the two boundary elements of a seam pair no perpendicular is a
seam: the element in which it would end is moved by `h` or by `dil t * h` across it, so the arc
would meet itself, or it is the line that `h` moves to the axis, and then the arc comes back to
the same side.

## Main statements

* `Teichmuller.false_of_moved`: an arc whose end is straddled by its images meets itself.
* `Teichmuller.IsSeamPair.isBoundaryEnds_pole`: the line that `h` moves to the axis is outermost.
* `Teichmuller.exists_ends_of_isSeamFoot`: the end of a seam.
* `Teichmuller.IsSeamPair.not_isSeamFoot`: **no seam in between**.
-/

open UpperHalfPlane Topology Filter Set
open scoped MatrixGroups

noncomputable section

namespace Teichmuller

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] {ι : S → Sbar}
  {q : ℍ → S} {U : Set S} {t : ℝ}

/-- The numbers `A` and `B` are positive and lie on different sides of `[z₁, z₂]`. -/
def Straddles (A B z₁ z₂ : ℝ) : Prop :=
  (0 < A ∧ A < z₁ ∧ z₂ < B) ∨ (0 < B ∧ B < z₁ ∧ z₂ < A)

/-- A semicircle that straddles the end of a radial arc crosses it before that end. -/
theorem exists_crossing_of_straddles {A B z₁ z₂ : ℝ} (hs : Straddles A B z₁ z₂) (h12 : z₁ ≤ z₂)
    {R : {R : ℝ // 0 < R}} (hR : (R : ℝ) ^ 2 = z₁ * z₂) :
    ∃ s, 0 < s ∧ lineForm A B (radialPoint R s) = 0 ∧
      (radialPoint R s).re < 2 * (R : ℝ) ^ 2 / (z₁ + z₂) := by
  have key : ∀ u v : ℝ, 0 < u → u < z₁ → z₂ < v → ∃ s, 0 < s ∧
      lineForm u v (radialPoint R s) = 0 ∧
      (radialPoint R s).re < 2 * (R : ℝ) ^ 2 / (z₁ + z₂) := by
    intro u v hu hu1 hv
    have hz1 : 0 < z₁ := hu.trans hu1
    have huR : u < R := by nlinarith [R.2]
    have hRv : (R : ℝ) < v := by nlinarith [R.2]
    obtain ⟨s, hs, h0, hre⟩ := exists_radialPoint_of_between hu huR hRv
    exact ⟨s, hs, h0, hre ▸ crossing_lt_of_encloses hR hu hu1 h12 hv⟩
  rcases hs with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact key A B h1 h2 h3
  · obtain ⟨s, hs, h0, hre⟩ := key B A h1 h2 h3
    exact ⟨s, hs, by rw [← h0, lineForm, lineForm]; ring, hre⟩

omit [TopologicalSpace S] in
/-- **An arc that meets itself.** If a period without fixed points and its inverse move the ends
of a radial circle to both sides of the end of the arc, the arc is not injective before it. -/
theorem false_of_moved {g : SL(2, ℝ)} (hg : ∀ z, q (g • z) = q z) (hfix : ∀ z : ℍ, g • z ≠ z)
    {R : {R : ℝ // 0 < R}} {z₁ z₂ : ℝ} (h12 : z₁ ≤ z₂) (hR : (R : ℝ) ^ 2 = z₁ * z₂) {I : Set ℝ}
    (hI : ∀ s, 0 < s → (radialPoint R s).re < 2 * (R : ℝ) ^ 2 / (z₁ + z₂) → s ∈ I)
    (hinj : InjOn (fun s => q (radialPoint R s)) I)
    (h1 : g 1 0 * R + g 1 1 ≠ 0) (h2 : g 1 0 * -R + g 1 1 ≠ 0)
    (h3 : g⁻¹ 1 0 * R + g⁻¹ 1 1 ≠ 0) (h4 : g⁻¹ 1 0 * -R + g⁻¹ 1 1 ≠ 0)
    (hs : Straddles (boundaryMob g R) (boundaryMob g (-R)) z₁ z₂)
    (hs' : Straddles (boundaryMob g⁻¹ R) (boundaryMob g⁻¹ (-R)) z₁ z₂) : False := by
  obtain ⟨s, hs0, hline, hre⟩ := exists_crossing_of_straddles hs h12 hR
  set X := radialPoint R s
  set Y := g⁻¹ • X with hY
  have hXY : g • Y = X := smul_inv_smul g X
  have hcirc : Y.re ^ 2 + Y.im ^ 2 = (R : ℝ) ^ 2 := by
    have e := lineForm_smul g h1 h2 Y
    rw [hXY, hline, zero_mul, lineForm] at e
    linear_combination -e
  have hYline : lineForm (boundaryMob g⁻¹ R) (boundaryMob g⁻¹ (-R)) Y = 0 := by
    have e := lineForm_smul g⁻¹ h3 h4 X
    have h0 : lineForm R (-(R : ℝ)) X = 0 := by
      rw [lineForm_radialPoint]
      ring
    rw [h0] at e
    exact (mul_eq_zero.1 e).resolve_right
      (mul_ne_zero (denom_sq_pos _ X).ne' (mul_ne_zero h3 h4))
  have hYre : 0 < Y.re ∧ Y.re < 2 * (R : ℝ) ^ 2 / (z₁ + z₂) := by
    rw [lineForm, hcirc] at hYline
    rcases hs' with ⟨h0, h5, h6⟩ | ⟨h0, h5, h6⟩
    all_goals
      have e := crossing_lt_of_encloses hR h0 h5 h12 h6
      have hsum := add_pos h0 ((h0.trans h5).trans_le (h12.trans h6.le))
      rw [div_lt_iff₀ hsum] at e
      have hpos := mul_pos h0 ((h0.trans h5).trans_le (h12.trans h6.le))
      constructor
    all_goals nlinarith [R.2]
  obtain ⟨s', hs'0, hs'e⟩ := exists_radialPoint_eq_of_re hYre.1 hcirc
  have he : s = s' := hinj (hI s hs0 hre) (hI s' hs'0 (by rw [hs'e]; exact hYre.2)) (by
    show q X = q (radialPoint R s')
    rw [hs'e, ← hg Y, hXY])
  refine hfix X ?_
  conv_lhs => rw [show X = Y by rw [← hs'e, ← he]]
  exact hXY

omit [TopologicalSpace S] in
/-- The end of a seam at the height `R`: a boundary element with geometric mean `R`, the arc
being injective before it, and not the line moved by `h` to the axis. -/
theorem exists_ends_of_isSeamFoot {h : SL(2, ℝ)}
    (hh : ∀ z, q (h • z) = q z) {p r : ℝ} (hp : h 1 0 * p = -h 1 1) (hr : h 0 0 * r = -h 0 1)
    (hpr : p ≠ r) {R : {R : ℝ // 0 < R}} (hR : IsSeamFoot ι q U 1 R) :
    ∃ z₁ z₂, IsBoundaryEnds ι q U z₁ z₂ ∧ (R : ℝ) ^ 2 = z₁ * z₂ ∧ ¬ (z₁ = p ∧ z₂ = r) ∧
      ∃ I : Set ℝ, (∀ s, 0 < s → (radialPoint R s).re < 2 * (R : ℝ) ^ 2 / (z₁ + z₂) → s ∈ I) ∧
        InjOn (fun s => q (radialPoint R s)) I := by
  simp only [IsSeamFoot, one_mul] at hR
  rcases hR with ⟨hinj, hU, hlim⟩ | ⟨L, hL, hinj, hU, ⟨g, hgU, hend⟩, hback⟩
  · refine ⟨R, R, ⟨R.2, le_rfl, fun e => absurd e (lt_irrefl _), fun _ => hlim,
      fun u v hu hu1 hv hl => ?_⟩, sq (R : ℝ), fun e => hpr (e.1 ▸ e.2), Ioi 0,
      fun s hs _ => hs, hinj⟩
    obtain ⟨s, hs, h0, -⟩ := exists_radialPoint_of_between hu hu1 hv
    exact hU s hs (hl _ h0)
  · obtain ⟨h0, h12, hRz, hre⟩ := end_facts R hL
    set z₁ := endLow R L with hz1
    set z₂ := endHigh R L with hz2
    have hline : LineIn q U z₁ z₂ := by
      intro z hz
      have h0' := (lineForm_radialFrame_iff hL ((radialFrame R L)⁻¹ • z)).1
        (by rwa [smul_inv_smul])
      rw [← smul_inv_smul (radialFrame R L) z, exists_eq_radialPoint h0', ← radial_end_eq hend]
      exact hgU _
    have hlt : ∀ s, (radialPoint R s).re < 2 * (R : ℝ) ^ 2 / (z₁ + z₂) → s < L := fun s hs => by
      rw [← hre] at hs
      exact (radialPoint_re_lt_iff R).1 hs
    refine ⟨z₁, z₂, ⟨h0, h12.le, fun _ => hline, fun e => absurd e h12.ne,
      fun u v hu hu1 hv hl => ?_⟩, hRz, ?_, Ioo 0 L, fun s hs hs' => ⟨hs, hlt s hs'⟩, hinj⟩
    · obtain ⟨s, hs, hs0, hsre⟩ := exists_crossing_of_straddles (Or.inl ⟨hu, hu1, hv⟩) h12.le hRz
      exact hU s ⟨hs, hlt s hsre⟩ (hl _ hs0)
    -- the arc into the line that is moved to the axis comes back
    rintro ⟨e1, e2⟩
    refine hback ?_
    set M := h * radialFrame R L with hM
    have hS : 0 < Real.sinh (L / 2) := Real.sinh_pos_iff.2 (by linarith)
    have hCh := Real.cosh_pos (L / 2)
    have hσ0 : √(R : ℝ) ≠ 0 := (Real.sqrt_pos.2 R.2).ne'
    have hσ : √(R : ℝ) ^ 2 = R := Real.sq_sqrt R.2.le
    have e1' : p * Real.cosh (L / 2) = R * Real.sinh (L / 2) := by
      rw [← e1, hz1, endLow, div_mul_cancel₀ _ hCh.ne']
    have e2' : r * Real.sinh (L / 2) = R * Real.cosh (L / 2) := by
      rw [← e2, hz2, endHigh, div_mul_cancel₀ _ hS.ne']
    have hM00 : M 0 0 = 0 := by
      rw [hM, Matrix.SpecialLinearGroup.coe_mul, coe_radialFrame]
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
      generalize √(R : ℝ) = σ at hσ hσ0 ⊢
      rw [← hσ] at e2'
      field_simp
      linear_combination Real.sinh (L / 2) * hr - h 0 0 * e2'
    have hM11 : M 1 1 = 0 := by
      rw [hM, Matrix.SpecialLinearGroup.coe_mul, coe_radialFrame]
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
      generalize √(R : ℝ) = σ at hσ hσ0 ⊢
      rw [← hσ] at e1'
      field_simp
      linear_combination Real.cosh (L / 2) * hp - h 1 0 * e1'
    have hd := sl2_det M
    rw [hM00, hM11] at hd
    have hM10 : M 1 0 ≠ 0 := fun e => by rw [e] at hd; simp at hd
    refine ⟨⟨1 / M 1 0 ^ 2, by positivity⟩, fun s _ => ?_⟩
    rw [← hh (radialPoint R (L - s))]
    congr 1
    rw [sub_eq_add_neg, ← radialFrame_smul, ← mul_smul, ← hM]
    have hden : (M 1 0 * (radialPoint ⟨1, one_pos⟩ (-s)).re + M 1 1) ^ 2 +
        (M 1 0 * (radialPoint ⟨1, one_pos⟩ (-s)).im) ^ 2 = M 1 0 ^ 2 := by
      rw [hM11]
      linear_combination M 1 0 ^ 2 * radialPoint_normSq ⟨1, one_pos⟩ (-s)
    refine UpperHalfPlane.ext (Complex.ext ?_ ?_)
    · show (radialPoint _ s).re = (M • radialPoint ⟨1, one_pos⟩ (-s)).re
      rw [re_smul_eq, hden, (radialPoint_coords _ s).1, hM00, hM11,
        (radialPoint_coords _ (-s)).1, Real.tanh_neg]
      field_simp
      linear_combination -Real.tanh s * hd
    · show (radialPoint _ s).im = (M • radialPoint ⟨1, one_pos⟩ (-s)).im
      rw [sl2_smul_im, hden, (radialPoint_coords _ s).2, (radialPoint_coords _ (-s)).2,
        Real.cosh_neg]
      ring

namespace IsSeamPair

variable {h : SL(2, ℝ)} {x₁ x₂ y₁ y₂ : ℝ} (hC : IsSeamChart ι q U t)
  (hP : IsSeamPair ι q U t h x₁ x₂ y₁ y₂)
include hC hP

omit [TopologicalSpace S] hC in
/-- The Möbius map of `h` on the line, in normalised entries. -/
theorem exists_boundaryMob_eq : ∃ β δ : ℝ, pole h = -δ ∧ top h * root h = -β ∧ β < 0 ∧ δ < 0 ∧
    0 < top h * δ - β ∧ x₁ + x₂ = top h - δ ∧ x₁ * x₂ = -β ∧
    (∀ u, boundaryMob h u = (top h * u + β) / (u + δ)) ∧
    (∀ u, u ≠ pole h → h 1 0 * u + h 1 1 ≠ 0) ∧
    (∀ u, boundaryMob h⁻¹ u = (δ * u - β) / (top h - u)) ∧
    ∀ u, u ≠ top h → h⁻¹ 1 0 * u + h⁻¹ 1 1 ≠ 0 := by
  obtain ⟨β, δ, hb, hd, hp, hq, hs, hx, -, -, hκ, hβ, hδ, -, hta⟩ := hP.normalised
  obtain ⟨-, -, hc, -⟩ := hP.entries
  refine ⟨β, δ, hp, hq, hβ, hδ, hκ, hs, hx, fun u => ?_, fun u hu => ?_, fun u => ?_,
    fun u hu => ?_⟩
  · rw [boundaryMob, hta, hb, hd, ← mul_div_mul_left (top h * u + β) (u + δ) hc]
    ring_nf
  · rw [hd, show h 1 0 * u + δ * h 1 0 = h 1 0 * (u + δ) by ring]
    refine mul_ne_zero hc fun e => hu ?_
    rw [hp]
    linarith
  · simp only [boundaryMob, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one]
    rw [hta, hb, hd, ← mul_div_mul_left (δ * u - β) (top h - u) hc]
    ring_nf
  · simp only [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one]
    rw [hta, show -h 1 0 * u + top h * h 1 0 = h 1 0 * (top h - u) by ring]
    exact mul_ne_zero hc (sub_ne_zero.2 hu.symm)

/-- **The line that `h` moves to the axis is outermost.** -/
theorem isBoundaryEnds_pole : IsBoundaryEnds ι q U (pole h) (root h) := by
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := hP.order hC
  obtain ⟨β, δ, hp, hq, hβ, hδ, hκ, hs, hx, hmob, hden, -, -⟩ := hP.exists_boundaryMob_eq
  refine ⟨by linarith, h4.le, fun _ => hP.lineIn_pole hC, fun e => absurd e h4.ne,
    fun u v hu hu1 hv hl => ?_⟩
  have huv : u < v := by linarith
  have hxu : x₂ < u := by
    rcases hP.first.line_cases hC hu huv hl with h' | h' | h' | h'
    · linarith [h'.2, hP.first.le]
    · linarith [hP.first.le]
    · exact h'
    · linarith [h'.2]
  have hl' := hl.smul hP.periodic (hden u hu1.ne) (hden v (by linarith))
  rw [hmob u, hmob v] at hl'
  have hdu : u + δ < 0 := by linarith
  have hdv : 0 < v + δ := by linarith
  have hnum : 0 < top h * v + β := by nlinarith
  refine hP.first.outermost ((top h * v + β) / (v + δ)) ((top h * u + β) / (u + δ))
    (div_pos hnum hdv) ?_ ?_ hl'.symm
  · rw [div_lt_iff₀ hdv]
    nlinarith
  · rw [lt_div_iff_of_neg hdu]
    nlinarith [hP.first.le]

/-- No seam ends left of the line that `h` moves to the axis. -/
theorem false_of_left {R : {R : ℝ // 0 < R}} {z₁ z₂ : ℝ} (hz : IsBoundaryEnds ι q U z₁ z₂)
    (hR : (R : ℝ) ^ 2 = z₁ * z₂) (hl : x₂ < z₁) (hr : z₂ < pole h) {I : Set ℝ}
    (hI : ∀ s, 0 < s → (radialPoint R s).re < 2 * (R : ℝ) ^ 2 / (z₁ + z₂) → s ∈ I)
    (hinj : InjOn (fun s => q (radialPoint R s)) I) : False := by
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := hP.order hC
  obtain ⟨β, δ, hp, hq, hβ, hδ, hκ, hs, hx, hmob, hden, hinv, hden'⟩ :=
    hP.exists_boundaryMob_eq
  have hz0 := hz.pos
  have hz12 := hz.le
  have hzR : z₁ ≤ R ∧ (R : ℝ) ≤ z₂ := by
    have := R.2
    constructor <;> nlinarith
  have hx12 := hP.first.le
  have hx1 := hP.first.pos
  -- the map increases between `x₂` and the pole
  have hgt : ∀ u, x₂ < u → u < pole h → u < boundaryMob h u := fun u hu hu' => by
    rw [hmob, lt_div_iff_of_neg (by linarith)]
    nlinarith [mul_pos (sub_pos.2 hu) (sub_pos.2 (hx12.trans_lt hu))]
  have hmono : ∀ u v, u < v → v < pole h → boundaryMob h u < boundaryMob h v :=
    fun u v huv hv => by
      rw [hmob, hmob, div_lt_iff_of_neg (by linarith), div_mul_eq_mul_div,
        div_lt_iff_of_neg (by linarith)]
      nlinarith [mul_pos (sub_pos.2 huv) hκ]
  have key' : z₂ < boundaryMob h z₁ := by
    rcases eq_or_lt_of_le hz12 with e | e
    · rw [e]
      exact hgt _ (by linarith) hr
    · have g1 := hgt z₁ hl (by linarith)
      have g2 := hgt z₂ (by linarith) hr
      have g12 := hmono z₁ z₂ e hr
      have hline := (hz.line e).smul hP.periodic (hden z₁ (by linarith)) (hden z₂ hr.ne)
      rcases hz.line_cases hC (by linarith) g12 hline with h' | h' | h' | h'
      · linarith [h'.1]
      · linarith
      · exact h'
      · linarith [h'.2]
  have key : z₂ < boundaryMob h R := by
    rcases eq_or_lt_of_le hzR.1 with e | e
    · rwa [← e]
    · exact key'.trans (hmono _ _ e (by linarith [hzR.2]))
  have hR0 := R.2
  have hnegR : -(R : ℝ) < pole h := by linarith
  have hRp : (R : ℝ) < pole h := by linarith [hzR.2]
  refine false_of_moved hP.periodic hP.smul_ne hz12 hR hI hinj (hden _ hRp.ne)
    (hden _ hnegR.ne) (hden' _ (by linarith [hzR.1])) (hden' _ (by linarith)) ?_ ?_
  · refine Or.inr ⟨?_, ?_, key⟩
    · rw [hmob]
      exact div_pos_of_neg_of_neg (by nlinarith) (by linarith)
    · have hxm : boundaryMob h (-(R : ℝ)) < boundaryMob h x₁ := hmono _ _ (by linarith) (by linarith)
      have hfix : boundaryMob h x₁ = x₁ := by
        rw [hmob, div_eq_iff (by linarith)]
        linear_combination x₁ * hs * (-1) + hx
      linarith
  · have hA : x₂ < boundaryMob h⁻¹ R ∧ boundaryMob h⁻¹ R < z₁ := by
      rw [hinv]
      constructor
      · rw [lt_div_iff_of_neg (by linarith [hzR.1])]
        nlinarith [mul_pos (sub_pos.2 (hl.trans_le hzR.1)) hκ]
      · rw [hmob, lt_div_iff_of_neg (by linarith)] at key'
        rw [div_lt_iff_of_neg (by linarith [hzR.1])]
        nlinarith [hzR.2]
    refine Or.inl ⟨by linarith [hA.1], hA.2, ?_⟩
    rw [hinv, lt_div_iff₀ (by linarith)]
    nlinarith

/-- No seam ends right of the line that `h` moves to the axis. -/
theorem false_of_right {R : {R : ℝ // 0 < R}} {z₁ z₂ : ℝ} (hz : IsBoundaryEnds ι q U z₁ z₂)
    (hR : (R : ℝ) ^ 2 = z₁ * z₂) (hl : root h < z₁) (hr : z₂ < y₁) {I : Set ℝ}
    (hI : ∀ s, 0 < s → (radialPoint R s).re < 2 * (R : ℝ) ^ 2 / (z₁ + z₂) → s ∈ I)
    (hinj : InjOn (fun s => q (radialPoint R s)) I) : False := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hP.order hC
  obtain ⟨β, δ, hp, hq, hβ, hδ, hκ, hs, hx, hmob, hden, hinv, hden'⟩ :=
    hP.exists_boundaryMob_eq
  have hy : y₁ * y₂ = -(Real.exp (2 * t) * β) := by
    refine mul_left_cancel₀ hP.entries.2.2.1 ?_
    have hb : h 0 1 = β * h 1 0 := by linarith [hP.prod₁, congrArg (h 1 0 * ·) hx]
    rw [hP.prod₂, hb]
    ring
  have hs' : y₁ + y₂ = Real.exp (2 * t) * top h - δ := by
    obtain ⟨-, -, hc, -⟩ := hP.entries
    refine mul_left_cancel₀ hc ?_
    have hd : h 1 1 = δ * h 1 0 := by
      have : pole h = -δ := hp
      rw [pole, div_eq_iff hc] at this
      linarith
    rw [hP.sum₂, top, hd]
    field_simp
  set k := dil t * h with hk
  set μ := Real.exp (2 * t) with hμdef
  have hμ : 1 < μ := Real.one_lt_exp_iff.2 (by linarith [hC.t_pos])
  have hμ0 : 0 < μ := by linarith
  have hkper : ∀ z, q (k • z) = q z := fun z => by
    rw [hk, mul_smul, hC.periodic, hP.periodic]
  have hkfix : ∀ z : ℍ, k • z ≠ z := fun z e => (hP.next hC).smul_ne z (by
    rw [← hk, inv_smul_eq_iff]
    exact e.symm)
  have hexp : Real.exp t / Real.exp (-t) = μ := by
    rw [← Real.exp_sub, hμdef]; ring_nf
  have hkmob : ∀ u, boundaryMob k u = μ * boundaryMob h u := fun u => by
    rw [← hexp]
    simp only [hk, boundaryMob, Matrix.SpecialLinearGroup.coe_mul, dil_apply, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, zero_mul, add_zero,
      zero_add]
    rw [div_mul_div_comm]
    ring_nf
  have hkden : ∀ u, u ≠ pole h → k 1 0 * u + k 1 1 ≠ 0 := fun u hu => by
    simp only [hk, Matrix.SpecialLinearGroup.coe_mul, dil_apply, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, zero_mul, zero_add]
    rw [mul_assoc, ← mul_add]
    exact mul_ne_zero (Real.exp_ne_zero _) (hden u hu)
  have hkinv : ∀ u, boundaryMob k⁻¹ u = boundaryMob h⁻¹ (u / μ) ∧
      (u / μ ≠ top h → k⁻¹ 1 0 * u + k⁻¹ 1 1 ≠ 0) := fun u => by
    have e : μ = Real.exp t * Real.exp t := by rw [hμdef, two_mul, Real.exp_add]
    have key : k⁻¹ 1 0 * u + k⁻¹ 1 1 = Real.exp t * (h⁻¹ 1 0 * (u / μ) + h⁻¹ 1 1) := by
      rw [e]
      simp [hk, mul_inv_rev, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
        Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, dil_apply, Real.exp_neg]
      field_simp
    refine ⟨?_, fun hu => key ▸ mul_ne_zero (Real.exp_ne_zero _) (hden' _ hu)⟩
    rw [boundaryMob, key, boundaryMob, e]
    simp [hk, mul_inv_rev, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
      Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, dil_apply, Real.exp_neg]
    field_simp
  have hz0 := hz.pos
  have hz12 := hz.le
  have hR0 := R.2
  have hzR : z₁ ≤ R ∧ (R : ℝ) ≤ z₂ := by constructor <;> nlinarith
  have hy12 := hP.second.le
  have hy1 := hP.second.pos
  have hnum : ∀ u, root h < u → 0 < top h * u + β := fun u hu => by nlinarith
  -- the second map decreases between the line and `y₁`
  have hlt : ∀ u, root h < u → u < y₁ → boundaryMob k u < u := fun u hu hu' => by
    rw [hkmob, hmob, mul_div_assoc', div_lt_iff₀ (by linarith)]
    nlinarith [mul_pos (sub_pos.2 hu') (sub_pos.2 (hu'.trans_le hy12))]
  have hmono : ∀ u v, root h < u → u < v → boundaryMob k u < boundaryMob k v :=
    fun u v hu huv => by
      rw [hkmob, hkmob, hmob, hmob]
      refine mul_lt_mul_of_pos_left ?_ hμ0
      rw [div_lt_div_iff₀ (by linarith) (by linarith)]
      nlinarith [mul_pos (sub_pos.2 huv) hκ]
  have key : boundaryMob k z₂ < z₁ := by
    rcases eq_or_lt_of_le hz12 with e | e
    · rw [← e]
      exact hlt _ hl (by linarith)
    · have g1 := hlt z₁ hl (by linarith)
      have g2 := hlt z₂ (by linarith) hr
      have g12 := hmono z₁ z₂ hl e
      have hline := (hz.line e).smul hkper (hkden z₁ (by linarith)) (hkden z₂ (by linarith))
      have gpos : 0 < boundaryMob k z₁ := by
        rw [hkmob, hmob]
        exact mul_pos hμ0 (div_pos (hnum _ hl) (by linarith))
      rcases hz.line_cases hC gpos g12 hline with h' | h' | h' | h'
      · linarith [h'.1]
      · exact h'
      · linarith
      · linarith [h'.1]
  refine false_of_moved hkper hkfix hz12 hR hI hinj (hkden _ (by linarith [hzR.1]))
    (hkden _ (by linarith)) ((hkinv _).2 ?_) ((hkinv _).2 ?_) ?_ ?_
  · refine ne_of_lt ?_
    rw [div_lt_iff₀ hμ0]
    nlinarith [hzR.2]
  · refine ne_of_lt ((div_neg_of_neg_of_pos (by linarith) hμ0).trans h1)
  · refine Or.inl ⟨?_, lt_of_le_of_lt ?_ key, ?_⟩
    · rw [hkmob, hmob]
      exact mul_pos hμ0 (div_pos (hnum _ (by linarith [hzR.1])) (by linarith [hzR.1]))
    · rcases eq_or_lt_of_le hzR.2 with e | e
      · rw [e]
      · exact (hmono _ _ (by linarith [hzR.1]) e).le
    · rw [hkmob, hmob, mul_div_assoc', lt_div_iff_of_neg (by linarith)]
      nlinarith [mul_pos hμ0 hκ]
  · have hRμ : (R : ℝ) / μ < top h := by
      rw [div_lt_iff₀ hμ0]
      nlinarith [hzR.2]
    have hnR : -(R : ℝ) / μ < 0 := div_neg_of_neg_of_pos (by linarith) hμ0
    refine Or.inr ⟨?_, ?_, ?_⟩
    · rw [(hkinv _).1, hinv]
      have := mul_pos_of_neg_of_neg hδ hnR
      exact div_pos (by linarith) (by linarith)
    · rw [(hkinv _).1, hinv, div_lt_iff₀ (by linarith)]
      have hpos : 0 < z₁ + δ := by linarith
      have := mul_neg_of_pos_of_neg hpos hnR
      have := mul_lt_mul_of_pos_left hl h1
      linarith
    · rw [(hkinv _).1, hinv, lt_div_iff₀ (by linarith)]
      have hk2 : top h * z₂ + β < (R : ℝ) / μ * (z₂ + δ) := by
        rw [hkmob, hmob, mul_div_assoc', div_lt_iff₀ (by linarith)] at key
        rw [div_mul_eq_mul_div, lt_div_iff₀ hμ0]
        have := mul_le_mul_of_nonneg_right hzR.1 (by linarith : 0 ≤ z₂ + δ)
        linarith
      linarith

/-- **No seam in between.** -/
theorem not_isSeamFoot {R : {R : ℝ // 0 < R}} (h0 : x₁ * x₂ < (R : ℝ) ^ 2)
    (h1 : (R : ℝ) ^ 2 < y₁ * y₂) : ¬ IsSeamFoot ι q U 1 R := by
  intro hR
  obtain ⟨-, -, h3, h4, h5, -⟩ := hP.order hC
  obtain ⟨-, -, hc, -⟩ := hP.entries
  obtain ⟨z₁, z₂, hz, hRz, hne, I, hI, hinj⟩ := exists_ends_of_isSeamFoot hP.periodic
    (p := pole h) (r := root h) (by rw [pole]; field_simp)
    (by rw [root]; field_simp [hP.entries.1]) h4.ne hR
  have hx1 := hP.first.pos
  have hy1 := hP.second.pos
  rcases hz.eq_or_lt_or_gt hC hP.first with ⟨e1, e2⟩ | h' | h'
  · rw [hRz, e1, e2] at h0
    exact lt_irrefl _ h0
  · have := mul_le_mul (hz.le.trans h'.le) (h'.le.trans hP.first.le)
      (hz.pos.le.trans hz.le) hx1.le
    linarith
  rcases hz.eq_or_lt_or_gt hC hP.second with ⟨e1, e2⟩ | h'' | h''
  · rw [hRz, e1, e2] at h1
    exact lt_irrefl _ h1
  swap
  · have := mul_le_mul (hP.second.le.trans h''.le) (h''.le.trans hz.le)
      (hy1.le.trans hP.second.le) hz.pos.le
    linarith
  rcases hz.eq_or_lt_or_gt hC (hP.isBoundaryEnds_pole hC) with e | h''' | h'''
  · exact hne e
  · exact hP.false_of_left hC hz hRz h' h''' hI hinj
  · exact hP.false_of_right hC hz hRz h''' h'' hI hinj

end IsSeamPair

end Teichmuller
