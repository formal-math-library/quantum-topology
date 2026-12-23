/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Teichmuller.Penner.PantsLinked
import Canon.Lemmas.Teichmuller.Penner.PantsSeamChart
import Canon.Lemmas.Teichmuller.Penner.PantsSeamCusp
import Canon.Lemmas.Teichmuller.Penner.PantsSeams
import Canon.Lemmas.Teichmuller.Penner.RegionSign

/-!
# Partners of a boundary lift of a component

Let `R` be a component over a piece with a boundary lift `L` whose deck element is `N`.  A
partner of `N` is an element `h` that generates with `N` the elements keeping `R` and such that
`h` and `N * h`, or `h` and `N⁻¹ * h`, turn ends of `R`.  In the coordinate of the axis of `L`
the turns give ends of boundary elements, and the stabiliser of `R` separates the nearby points.

## Main definitions and statements

* `Teichmuller.IsBoundaryTurn`, `IsSeamPartner`.
* `Teichmuller.exists_ends_of_turn`: a turn gives the ends of a boundary element.
* `Teichmuller.hasSeamStabilizer`: equivalent points beside the axis differ by the stabiliser.
-/

open UpperHalfPlane Topology Filter Set
open scoped MatrixGroups

noncomputable section

namespace Teichmuller

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] {ι : S → Sbar}
  {Δ : Subgroup SL(2, ℝ)} {p : ℍ → S} {κ : Type*} {c : κ → C(Circle, S)} {R L : Set ℍ}
  {g N h X : SL(2, ℝ)} {G : κ → SL(2, ℝ)} {t : ℝ}

/-- `X` turns an end of `R`: it is parabolic with a horoball in `R`, or it acts as the deck
element, or its inverse, of a lift in the frontier of `R`. -/
def IsBoundaryTurn (Δ : Subgroup SL(2, ℝ)) (p : ℍ → S) (c : κ → C(Circle, S)) (R : Set ℍ)
    (X : SL(2, ℝ)) : Prop :=
  X ∈ Δ ∧
    ((∃ (g' : SL(2, ℝ)) (s : ℝ), s ≠ 0 ∧ (∀ w : ℍ, X • g' • w = g' • trans s • w) ∧
      ∃ Y : ℝ, ∀ w : ℍ, Y < w.im → g' • w ∈ R) ∨
    ∃ (i : κ) (m : C(ℝ, ℍ)) (M : SL(2, ℝ)), (∀ s, p (m s) = turns (c i) s) ∧
      range m ⊆ frontier R ∧ M ∈ Δ ∧ (∀ (n : ℤ) (s : ℝ), m (s + n) = M ^ n • m s) ∧
      ((∀ z : ℍ, X • z = M • z) ∨ ∀ z : ℍ, X • z = M⁻¹ • z))

/-- `h` is a partner of the deck element `N` of the boundary lift `L` of `R`. -/
structure IsSeamPartner (Δ : Subgroup SL(2, ℝ)) (p : ℍ → S) (c : κ → C(Circle, S))
    (R L : Set ℍ) (N h : SL(2, ℝ)) : Prop where
  keep : ∀ z ∈ R, h • z ∈ R
  generate : ∀ γ ∈ Δ, ∀ z ∈ R, γ • z ∈ R →
    ∃ w ∈ Subgroup.closure {N, h}, ∀ z : ℍ, γ • z = w • z
  turn : IsBoundaryTurn Δ p c R h
  turn_mul : IsBoundaryTurn Δ p c R (N * h) ∨ IsBoundaryTurn Δ p c R (N⁻¹ * h)
  moves : (fun z => h • z) '' L ≠ L

omit [TopologicalSpace Sbar] in
/-- The inverse of a turn is a turn. -/
theorem IsBoundaryTurn.inv (hX : IsBoundaryTurn Δ p c R X) : IsBoundaryTurn Δ p c R X⁻¹ := by
  obtain ⟨hmem, ⟨g', s, hs, hg, hY⟩ | ⟨i, m, M, hm, hmR, hM, hMm, h⟩⟩ := hX
  · refine ⟨Δ.inv_mem hmem, Or.inl ⟨g', -s, neg_ne_zero.2 hs, fun w => ?_, hY⟩⟩
    rw [inv_smul_eq_iff, hg, ← mul_smul (trans s), ← trans_add, add_neg_cancel, trans_zero,
      one_smul]
  · refine ⟨Δ.inv_mem hmem, Or.inr ⟨i, m, M, hm, hmR, hM, hMm, ?_⟩⟩
    rcases h with h | h
    · exact Or.inr fun z => by rw [inv_smul_eq_iff, h, smul_inv_smul]
    · exact Or.inl fun z => by rw [inv_smul_eq_iff, h, inv_smul_smul]

omit [TopologicalSpace Sbar] in
/-- A conjugate of a turn by an element keeping the component is a turn. -/
theorem IsBoundaryTurn.conj (hp : IsUniformization Δ p) (hX : IsBoundaryTurn Δ p c R X)
    {σ : SL(2, ℝ)} (hσ : σ ∈ Δ) (hσR : (fun z => σ • z) '' R = R) :
    IsBoundaryTurn Δ p c R (σ * X * σ⁻¹) := by
  obtain ⟨hmem, h⟩ := hX
  refine ⟨Δ.mul_mem (Δ.mul_mem hσ hmem) (Δ.inv_mem hσ), ?_⟩
  rcases h with ⟨g', s, hs, hg, Y, hY⟩ | ⟨i, m, M, hm, hmR, hM, hMm, h⟩
  · exact Or.inl ⟨σ * g', s, hs, fun w => by simp [mul_smul, hg], Y, fun w hw => by
      rw [mul_smul, ← hσR]
      exact mem_image_of_mem _ (hY w hw)⟩
  · obtain ⟨m', hm', hmm'⟩ := exists_lift_smul hp hm hσ
    refine Or.inr ⟨i, m', σ * M * σ⁻¹, hm', ?_, Δ.mul_mem (Δ.mul_mem hσ hM) (Δ.inv_mem hσ),
      fun n u => by rw [hmm', hmm', hMm, conj_zpow]; simp [mul_smul],
      h.imp (fun h z => by simp [mul_smul, h]) fun h z => by simp [mul_smul, mul_inv_rev, h]⟩
    rintro _ ⟨u, rfl⟩
    rw [hmm', ← hσR]
    exact (Homeomorph.smul σ : ℍ ≃ₜ ℍ).image_frontier R ▸ mem_image_of_mem _ (hmR ⟨u, rfl⟩)

/-- The sign of the ends in the frame with given ends. -/
theorem endsFrame_inv_mul_apply {u v : ℝ} (huv : u < v) (M : SL(2, ℝ)) :
    ((endsFrame u v huv)⁻¹ * M) 0 0 = (M 0 0 - u * M 1 0) / √(v - u) ∧
      ((endsFrame u v huv)⁻¹ * M) 1 0 = (v * M 1 0 - M 0 0) / √(v - u) := by
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
    Matrix.adjugate_fin_two, endsFrame, coe_slMk, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one]
  constructor <;> ring

/-- Turning a frame about `i` reverses the sign of an end. -/
theorem flip_inv_mul_apply (a b : SL(2, ℝ)) :
    ((a * axisFlip)⁻¹ * b) 0 0 * ((a * axisFlip)⁻¹ * b) 1 0 =
      -((a⁻¹ * b) 0 0 * (a⁻¹ * b) 1 0) := by
  rw [mul_inv_rev, mul_assoc]
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
    Matrix.adjugate_fin_two, axisFlip, coe_slMk, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one]
  ring

/-- The points of a horoball in a set are a tail of it. -/
theorem hasTail_of_horoball {g' : SL(2, ℝ)} {Y : ℝ} (hY : ∀ w : ℍ, Y < w.im → g' • w ∈ R) :
    HasTail R g' := by
  refine ⟨UpperHalfPlane.I, fun B => ?_⟩
  obtain ⟨s, hs, hsY⟩ : ∃ s, B < s ∧ Y < 2 * s + 1 :=
    ⟨|B| + |Y| + 1, by linarith [le_abs_self B, abs_nonneg Y],
      by linarith [abs_nonneg B, le_abs_self Y, abs_nonneg Y]⟩
  refine ⟨s, hs, subset_closure (hY _ ?_)⟩
  rw [dil_smul_im, UpperHalfPlane.I_im, mul_one]
  exact hsY.trans_le (Real.add_one_le_exp _)

variable [T2Space S] [Finite κ]

section

variable (hp : IsUniformization Δ p) (hc : IsPantsSystem c) (hG : IsFrameSystem p c G)
  (hR : IsOpen R) (hconn : IsPreconnected R) (hfree : ∀ z ∈ R, p z ∉ ⋃ i, range (c i))
  (hfr : ∀ z ∈ frontier R, p z ∈ ⋃ i, range (c i)) (hside : IsRightOf p c R L g)
  (hLR : L ⊆ frontier R)

include hp hc hG hconn hfree hside hLR in
/-- No line over the union encloses an end of the component. -/
theorem not_lineIn_of_enclosing {gm : SL(2, ℝ)} (htail : HasTail R gm)
    (h10 : (g⁻¹ * gm) 1 0 ≠ 0) {u v : ℝ} (hu : u * (g⁻¹ * gm) 1 0 ^ 2 <
      (g⁻¹ * gm) 0 0 * (g⁻¹ * gm) 1 0)
    (hv : (g⁻¹ * gm) 0 0 * (g⁻¹ * gm) 1 0 < v * (g⁻¹ * gm) 1 0 ^ 2) :
    ¬ LineIn (fun z => p (g • z)) (geodesicUnion p G) u v := by
  intro hl
  have hsq := pow_two_pos_of_ne_zero h10
  have huv : u < v := lt_of_mul_lt_mul_right (hu.trans hv) hsq.le
  obtain ⟨M, hM⟩ := exists_axis_of_lineIn hp hG g huv hl
  have hRM : Disjoint R M := by
    obtain ⟨i, l, hl', rfl, -⟩ := hM
    exact disjoint_range_of_free hfree hl'
  have hρ := Real.sqrt_pos.2 (sub_pos.2 huv)
  set a := g * endsFrame u v huv
  have hP1 : (a⁻¹ * g) 0 0 * (a⁻¹ * g) 1 0 < 0 := by
    rw [show a⁻¹ * g = (endsFrame u v huv)⁻¹ * 1 by simp [a]]
    obtain ⟨e0, e1⟩ := endsFrame_inv_mul_apply huv 1
    rw [e0, e1]
    simp only [Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply_eq,
      Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide), mul_zero, sub_zero, zero_sub]
    rw [neg_div, mul_neg, neg_lt_zero]
    positivity
  have hP2 : 0 < (a⁻¹ * gm) 0 0 * (a⁻¹ * gm) 1 0 := by
    rw [show a⁻¹ * gm = (endsFrame u v huv)⁻¹ * (g⁻¹ * gm) by simp [a, mul_assoc]]
    obtain ⟨e0, e1⟩ := endsFrame_inv_mul_apply huv (g⁻¹ * gm)
    rw [e0, e1, div_mul_div_comm]
    refine div_pos ?_ (mul_pos hρ hρ)
    have h1 := mul_pos (sub_pos.2 hu) (sub_pos.2 hv)
    by_contra hle
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hsq.le (not_lt.1 hle)]
  rcases hM.isRightOf_or hp hc hconn hRM with h | h
  · exact hP1.not_gt (h.mul_pos_of_hasTail
      (hside.1.hasTail hp hc fun z hz => (hLR hz).1) hP1.ne)
  · have hne : ((a * axisFlip)⁻¹ * gm) 0 0 * ((a * axisFlip)⁻¹ * gm) 1 0 ≠ 0 := by
      rw [flip_inv_mul_apply]
      exact neg_ne_zero.2 hP2.ne'
    have := h.mul_pos_of_hasTail htail hne
    rw [flip_inv_mul_apply] at this
    linarith

/-- The relations between a conjugate and the matrix of the conjugating map. -/
theorem entries_of_conj {X' M D : SL(2, ℝ)} (hD : D 1 0 = 0)
    (h : X' = M * D * M⁻¹ ∨ X' = -(M * D * M⁻¹)) :
    ∃ σ : ℝ, X' 1 0 = σ * (M 1 0 * M 1 1 * (D 0 0 - D 1 1) - M 1 0 ^ 2 * D 0 1) ∧
      X' 0 0 - X' 1 1 = σ * ((M 0 0 * M 1 1 + M 0 1 * M 1 0) * (D 0 0 - D 1 1) -
        2 * (M 0 0 * M 1 0) * D 0 1) ∧
      X' 0 1 = σ * (M 0 0 ^ 2 * D 0 1 - M 0 0 * M 0 1 * (D 0 0 - D 1 1)) := by
  rcases h with rfl | rfl
  on_goal 1 => use 1
  on_goal 2 => use -1
  all_goals
    simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply,
      Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
      Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
      Matrix.cons_val_fin_one, hD]
    refine ⟨?_, ?_, ?_⟩ <;> ring

include hp hc hG hconn hfree hside hLR in
/-- **A turn gives the ends of a boundary element**, related to its matrix in the frame. -/
theorem exists_ends_of_turn {gg nn : ℕ} (hS : Surface.IsPuncturedSurface ι gg nn)
    (hX : IsBoundaryTurn Δ p c R X) (h10 : (g⁻¹ * X * g) 1 0 ≠ 0)
    (h01 : (g⁻¹ * X * g) 0 1 ≠ 0) :
    ∃ x₁ x₂, IsBoundaryEnds ι (fun z => p (g • z)) (geodesicUnion p G) x₁ x₂ ∧
      (g⁻¹ * X * g) 1 0 * (x₁ + x₂) = (g⁻¹ * X * g) 0 0 - (g⁻¹ * X * g) 1 1 ∧
      (g⁻¹ * X * g) 1 0 * (x₁ * x₂) = -(g⁻¹ * X * g) 0 1 := by
  obtain ⟨hXmem, ⟨g', s, hs, hgX, Y, hY⟩ | ⟨i, m, N', hm, hmR, hN', hNm, hor⟩⟩ := hX
  · -- a puncture
    set M := g⁻¹ * g'
    have hconj := eq_or_eq_neg_of_forall_smul (A := g⁻¹ * X * g) (B := M * trans s * M⁻¹)
      fun w => by
        simp only [M, mul_inv_rev, inv_inv, mul_smul]
        rw [← hgX, smul_inv_smul]
    obtain ⟨σ, e1, e2, e3⟩ := entries_of_conj (D := trans s) (by simp [trans_apply]) hconj
    simp only [trans_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, sub_self, mul_zero,
      zero_sub, sub_zero] at e1 e2 e3
    have hA : M 0 0 ≠ 0 := fun e => h01 (by rw [e3, e]; ring)
    have hC : M 1 0 ≠ 0 := fun e => h10 (by rw [e1, e]; ring)
    have htail := hasTail_of_horoball hY
    have hpos : 0 < M 0 0 * M 1 0 := hside.mul_pos_of_hasTail htail (mul_ne_zero hA hC)
    set x := M 0 0 / M 1 0 with hx
    have hx0 : 0 < x := by
      rw [hx, div_pos_iff]
      exact mul_pos_iff.1 hpos
    refine ⟨x, x, ⟨hx0, le_rfl, fun e => absurd e (lt_irrefl x), fun _ => ?_,
      fun u v _ hu hv => ?_⟩, ?_, ?_⟩
    · obtain ⟨w, hw, hlim⟩ := exists_puncture_of_trans hp hS hXmem hs hgX
      refine ⟨w, hw, ?_⟩
      have key : ∀ r, (g : SL(2, ℝ)) • radialPoint ⟨x, hx0⟩ r =
          g' • M⁻¹ • radialPoint ⟨x, hx0⟩ r := fun r => by
        simp only [M, mul_inv_rev, inv_inv, mul_smul, smul_inv_smul]
      simp only [key]
      refine hlim.comp (tendsto_comap_iff.2 ?_)
      have him : (fun r => (M⁻¹ • radialPoint ⟨x, hx0⟩ r).im) =
          fun r => Real.exp r / (2 * (x * M 1 0 ^ 2)) := funext fun r =>
        (inv_smul_radialPoint_end M hC (R := ⟨x, hx0⟩) (div_mul_cancel₀ _ hC) r).2
      show Tendsto (fun r => (M⁻¹ • radialPoint ⟨x, hx0⟩ r).im) atTop atTop
      rw [him]
      exact Real.tendsto_exp_atTop.atTop_div_const
        (mul_pos two_pos (mul_pos hx0 (pow_two_pos_of_ne_zero hC)))
    · refine not_lineIn_of_enclosing hp hc hG hconn hfree hside hLR htail hC ?_ ?_
      · rw [show M 0 0 * M 1 0 = x * M 1 0 ^ 2 by rw [hx]; field_simp]
        exact mul_lt_mul_of_pos_right hu (pow_two_pos_of_ne_zero hC)
      · rw [show M 0 0 * M 1 0 = x * M 1 0 ^ 2 by rw [hx]; field_simp]
        exact mul_lt_mul_of_pos_right hv (pow_two_pos_of_ne_zero hC)
    · rw [e1, e2, hx]; field_simp; ring
    · rw [e1, e3, hx]; field_simp
  · -- a boundary lift
    obtain ⟨gm, hgm⟩ := exists_isAxisFrame hp hc hm
    obtain ⟨j, l', Nl, s₀, k, hl', hrange, hNl, hNl', hs₀, hNlg, hk⟩ := hgm.exists_dil hp hc
    obtain ⟨s, hs, hgX⟩ : ∃ s, s ≠ 0 ∧ ∀ w : ℍ, X • gm • w = gm • dil s • w := by
      obtain ⟨s', hs', e⟩ := isConeCoordinate_smul Δ gm N' hN' (deck_smul_ne hp hc hm hN' hNm) (m 0) k
        fun n => hk _ ⟨0 + n, hNm n 0⟩
      have e' : ∀ w : ℍ, N' • gm • w = gm • dil s' • w := fun w => by
        have := e (gm • w)
        simp only [Homeomorph.smul_apply, inv_smul_smul] at this
        rw [← this, smul_inv_smul]
      rcases hor with h | h
      · exact ⟨s', hs', fun w => by rw [h, e']⟩
      · refine ⟨-s', neg_ne_zero.2 hs', fun w => ?_⟩
        rw [h, inv_smul_eq_iff, e', ← mul_smul (dil s'), ← dil_add, add_neg_cancel, dil_zero,
          one_smul]
    set M := g⁻¹ * gm
    have hconj := eq_or_eq_neg_of_forall_smul (A := g⁻¹ * X * g) (B := M * dil s * M⁻¹)
      fun w => by
        simp only [M, mul_inv_rev, inv_inv, mul_smul]
        rw [← hgX, smul_inv_smul]
    obtain ⟨σ, e1, e2, e3⟩ := entries_of_conj (D := dil s) (by simp [dil_apply]) hconj
    simp only [dil_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, mul_zero, zero_sub,
      sub_zero] at e1 e2 e3
    have hne : L ≠ range m := by
      rintro rfl
      rcases hside.1.diagonal_or hp hc hgm with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact h10 (by rw [e1, h2]; ring)
      · exact h10 (by rw [e1, h2]; ring)
    have hun : 0 < M 0 0 * M 0 1 * M 1 0 * M 1 1 := hside.1.unlinked hp hc hgm hne
    obtain ⟨⟨⟨hA, hB⟩, hC⟩, hD⟩ : ((M 0 0 ≠ 0 ∧ M 0 1 ≠ 0) ∧ M 1 0 ≠ 0) ∧ M 1 1 ≠ 0 := by
      simpa [mul_eq_zero, not_or] using hun.ne'
    have htail₁ := hgm.hasTail hp hc (R := R) fun z hz => (hmR hz).1
    have htail₂ := hgm.flip.hasTail hp hc (R := R) fun z hz => (hmR hz).1
    have hflip : (g⁻¹ * (gm * axisFlip)) 0 0 = M 0 1 ∧ (g⁻¹ * (gm * axisFlip)) 1 0 = M 1 1 := by
      rw [← mul_assoc, Matrix.SpecialLinearGroup.coe_mul]
      simp [axisFlip, coe_slMk, Matrix.mul_apply, Fin.sum_univ_two, M]
    have hp1 : 0 < M 0 0 * M 1 0 := hside.mul_pos_of_hasTail htail₁ (mul_ne_zero hA hC)
    have hp2 : 0 < M 0 1 * M 1 1 := by
      have := hside.mul_pos_of_hasTail htail₂ (by rw [hflip.1, hflip.2]; exact mul_ne_zero hB hD)
      rwa [hflip.1, hflip.2] at this
    set a := M 0 0 / M 1 0 with ha
    set b := M 0 1 / M 1 1 with hb
    have ha0 : 0 < a := by rw [ha, div_pos_iff]; exact mul_pos_iff.1 hp1
    have hb0 : 0 < b := by rw [hb, div_pos_iff]; exact mul_pos_iff.1 hp2
    have hab : a ≠ b := by
      rw [ha, hb, Ne, div_eq_div_iff hC hD]
      intro e
      have := sl2_det M
      linarith
    have hline : LineIn (fun w => p (g • w)) (geodesicUnion p G) a b := fun w hw => by
      have e : (gm⁻¹ • g • w).re = 0 := by
        have := re_inv_smul_eq M hC hD w
        rw [← ha, ← hb, hw, mul_zero, zero_div] at this
        simpa [M, mul_inv_rev, mul_smul] using this
      show p (g • w) ∈ _
      rw [← smul_inv_smul gm (g • w)]
      exact hgm.mem_geodesicUnion hp hc hG e
    have hout : ∀ u v, u < a → a < v → ¬ LineIn (fun w => p (g • w)) (geodesicUnion p G) u v :=
      fun u v hu hv => by
        refine not_lineIn_of_enclosing hp hc hG hconn hfree hside hLR htail₁ hC ?_ ?_
        · rw [show M 0 0 * M 1 0 = a * M 1 0 ^ 2 by rw [ha]; field_simp]
          exact mul_lt_mul_of_pos_right hu (pow_two_pos_of_ne_zero hC)
        · rw [show M 0 0 * M 1 0 = a * M 1 0 ^ 2 by rw [ha]; field_simp]
          exact mul_lt_mul_of_pos_right hv (pow_two_pos_of_ne_zero hC)
    have r1 : (g⁻¹ * X * g) 1 0 * (a + b) = (g⁻¹ * X * g) 0 0 - (g⁻¹ * X * g) 1 1 := by
      rw [e1, e2, ha, hb]; field_simp
    have r2 : (g⁻¹ * X * g) 1 0 * (a * b) = -(g⁻¹ * X * g) 0 1 := by
      rw [e1, e3, ha, hb]; field_simp
    rcases lt_or_gt_of_ne hab with hlt | hlt
    · exact ⟨a, b, ⟨ha0, hlt.le, fun _ => hline, fun e => absurd e hlt.ne,
        fun u v _ hu hv => hout u v hu (hlt.trans hv)⟩, r1, r2⟩
    · refine ⟨b, a, ⟨hb0, hlt.le, fun _ => hline.symm, fun e => absurd e hlt.ne,
        fun u v _ hu hv => hout u v (hu.trans hlt) hv⟩, ?_, ?_⟩
      · rw [add_comm, r1]
      · rw [mul_comm b, r2]

include hp hc hG hside hLR in
/-- A point joined to the axis from the right is on the right of every axis with the component
on its right. -/
theorem re_pos_of_attached {n : Set ℍ} {gn : SL(2, ℝ)} (hn : IsRightOf p c R n gn)
    (hne : R.Nonempty) {r : {r : ℝ // 0 < r}} {s : ℝ} (hs : 0 < s)
    (hatt : ∀ u ∈ Ioc 0 s, p (g • radialPoint r u) ∉ geodesicUnion p G) :
    0 < (gn⁻¹ • g • radialPoint r s).re := by
  by_cases hL : n = L
  · subst hL
    obtain ⟨h01, h10⟩ := hn.diagonal hp hc hne hside
    have hd := sl2_det (gn⁻¹ * g)
    rw [h01, zero_mul, sub_zero] at hd
    rw [← mul_smul, re_smul_eq]
    have hD := denom_sq_pos (gn⁻¹ * g) (radialPoint r s)
    refine div_pos ?_ hD
    rw [h01, h10]
    nlinarith [(radialPoint_re_pos r hs).1]
  · have hun := hn.1.unlinked hp hc hside.1 hL
    set K := gn⁻¹ * g with hK
    obtain ⟨⟨⟨hA, hB⟩, hC⟩, hD⟩ : ((K 0 0 ≠ 0 ∧ K 0 1 ≠ 0) ∧ K 1 0 ≠ 0) ∧ K 1 1 ≠ 0 := by
      simpa [mul_eq_zero, not_or] using hun.ne'
    have hflip : (gn⁻¹ * (g * axisFlip)) 0 0 = K 0 1 ∧ (gn⁻¹ * (g * axisFlip)) 1 0 = K 1 1 := by
      rw [← mul_assoc, Matrix.SpecialLinearGroup.coe_mul]
      simp [axisFlip, coe_slMk, Matrix.mul_apply, Fin.sum_univ_two, K]
    have hac : 0 < K 0 0 * K 1 0 :=
      hn.mul_pos_of_hasTail (hside.1.hasTail hp hc fun z hz => (hLR hz).1) (mul_ne_zero hA hC)
    have hbd : 0 < K 0 1 * K 1 1 := by
      have := hn.mul_pos_of_hasTail (hside.1.flip.hasTail hp hc fun z hz => (hLR hz).1)
        (by rw [hflip.1, hflip.2]; exact mul_ne_zero hB hD)
      rwa [hflip.1, hflip.2] at this
    let f : ℝ → ℝ := fun u => (gn⁻¹ • g • radialPoint r u).re
    have hf : Continuous f := UpperHalfPlane.continuous_re.comp ((continuous_const_smul _).comp
      ((continuous_const_smul _).comp (continuous_radialPoint r)))
    have h0 : 0 < f 0 := by
      show 0 < (gn⁻¹ • g • radialPoint r 0).re
      rw [← mul_smul, re_smul_eq]
      refine div_pos ?_ (denom_sq_pos _ _)
      have e : (radialPoint r 0).re = 0 := by simp [radialPoint]
      rw [e, mul_zero, add_zero]
      have := mul_pos hac (pow_pos (radialPoint r 0).im_pos 2)
      linarith
    by_contra hle
    obtain ⟨u, hu, he⟩ : ∃ u ∈ Icc (0 : ℝ) s, f u = 0 :=
      intermediate_value_Icc' hs.le hf.continuousOn ⟨not_lt.1 hle, h0.le⟩
    have hu0 : 0 < u := lt_of_le_of_ne hu.1 fun e => by rw [← e] at he; exact h0.ne' he
    refine hatt u ⟨hu0, hu.2⟩ ?_
    rw [← smul_inv_smul gn (g • radialPoint r u)]
    exact hn.1.mem_geodesicUnion hp hc hG he

include hp hc hG hR hconn hfree hfr hside hLR in
/-- **Equivalent points beside the axis differ by an element that keeps the component.** -/
theorem smul_mem_of_attached (hne : R.Nonempty) {δ : SL(2, ℝ)} (hδ : δ ∈ Δ)
    {r r' : {r : ℝ // 0 < r}} {s s' : ℝ} (hs : 0 < s) (hs' : 0 < s')
    (hatt : ∀ u ∈ Ioc 0 s, p (g • radialPoint r u) ∉ geodesicUnion p G)
    (hatt' : ∀ u ∈ Ioc 0 s', p (g • radialPoint r' u) ∉ geodesicUnion p G)
    (e : δ • g • radialPoint r s = g • radialPoint r' s') : ∃ z ∈ R, δ • z ∈ R := by
  by_contra hno
  push Not at hno
  set R' := (fun z => δ • z) '' R
  have hR' : IsOpen R' := isOpenMap_smul δ R hR
  have hconn' : IsPreconnected R' := hconn.image _ (continuous_const_smul δ).continuousOn
  have hdisj : Disjoint R' R := disjoint_left.2 fun w ⟨z, hz, hzw⟩ hw => by
    subst hzw
    exact hno z hz hw
  obtain ⟨w, hw⟩ : R'.Nonempty := hne.image _
  have hwcl : w ∉ closure R := disjoint_left.1 (hdisj.closure_right hR') hw
  have hline := fun (j : κ) (m : C(ℝ, ℍ)) (hm : ∀ s, p (m s) = turns (c j) s) =>
    isLine_range_lift hp hc hm
  obtain ⟨i, l, hl, hlR, hbey⟩ :=
    exists_beyond_of_notMem_closure hp hc hline hR hconn hfree hfr hne hwcl
  obtain ⟨gl, hgl⟩ := exists_isAxisFrame hp hc hl
  obtain ⟨gn, hgn⟩ : ∃ gn, IsRightOf p c R (range l) gn :=
    (hgl.isRightOf_or hp hc hconn (disjoint_range_of_free hfree hl)).elim
      (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩
  obtain ⟨hF, V, W, k, hV, hW, hVp, hWp, hd, hVW, hRV, hr, hll⟩ := id hgn
  have hwW : w ∈ W := beyond_eq_of_sides hV hW hVp hd hVW hne hRV ▸ hbey
  have hR'l : Disjoint R' (range l) := by
    refine disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩ ⟨u, hu⟩
    refine hfree z hz ?_
    change l u = δ • z at hu
    rw [← hp.apply_smul hδ z, ← hu, hl]
    exact mem_iUnion.2 ⟨i, ⟨_, rfl⟩⟩
  have hR'W : R' ⊆ W := (subset_or_subset_of_sides hV hW hd hVW hconn' hR'l).resolve_left
    fun hsub => disjoint_left.1 hd (hsub hw) hwW
  have hback := (hF.isRightOf_flip hV hW hVp hWp hd hVW hr hll hR'W).smul hp (Δ.inv_mem hδ)
  have hRR : (fun z => δ⁻¹ • z) '' R' = R := by
    simp [R', ← image_comp]
  rw [hRR] at hback
  have h1 := re_pos_of_attached hp hc hG hside hLR hback hne hs hatt
  have h2 := re_pos_of_attached hp hc hG hside hLR hgn hne hs' hatt'
  rw [mul_inv_rev, inv_inv, mul_smul, e, mul_axisFlip_inv_smul, (axisFlip_smul_re _).1,
    div_pos_iff] at h1
  rcases h1 with ⟨h1, -⟩ | ⟨-, h1⟩
  · linarith
  · nlinarith [(gn⁻¹ • g • radialPoint r' s').im_pos,
      sq_nonneg (gn⁻¹ • g • radialPoint r' s').re]

omit [T2Space S] [Finite κ] [TopologicalSpace S] in
/-- Conjugating the group of `N` and `h` into the frame. -/
theorem exists_conj_mem_closure (hNg : ∀ w : ℍ, N • g • w = g • dil t • w) {δ : SL(2, ℝ)}
    (hδ : δ ∈ Subgroup.closure {N, h}) :
    ∃ δ' ∈ Subgroup.closure {dil t, g⁻¹ * h * g}, ∀ w : ℍ, g⁻¹ • δ • g • w = δ' • w := by
  induction hδ using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · exact ⟨dil t, Subgroup.subset_closure (mem_insert _ _), fun w => by
        rw [hNg, inv_smul_smul]⟩
    · exact ⟨g⁻¹ * x * g, Subgroup.subset_closure (mem_insert_of_mem _ rfl),
        fun w => by simp [mul_smul]⟩
  | one => exact ⟨1, one_mem _, fun w => by simp⟩
  | mul x y _ _ hx hy =>
    obtain ⟨x', hx', ex⟩ := hx
    obtain ⟨y', hy', ey⟩ := hy
    refine ⟨x' * y', mul_mem hx' hy', fun w => ?_⟩
    rw [mul_smul, mul_smul, ← ex, ← ey, smul_inv_smul]
  | inv x _ hx =>
    obtain ⟨x', hx', ex⟩ := hx
    refine ⟨x'⁻¹, inv_mem hx', fun w => ?_⟩
    rw [eq_inv_smul_iff, ← ex, smul_inv_smul, smul_inv_smul, inv_smul_smul]

include hp hc hG hR hconn hfree hfr hside hLR in
/-- **The stabiliser beside the axis.** -/
theorem hasSeamStabilizer (hne : R.Nonempty) (hNg : ∀ w : ℍ, N • g • w = g • dil t • w)
    (hgen : ∀ γ ∈ Δ, ∀ z ∈ R, γ • z ∈ R →
      ∃ w ∈ Subgroup.closure {N, h}, ∀ z : ℍ, γ • z = w • z) :
    HasSeamStabilizer (fun z => p (g • z)) (geodesicUnion p G) t (g⁻¹ * h * g) := by
  intro r r' s s' hs hs' hatt hatt' e
  obtain ⟨δ, hδ, hδe⟩ := (hp.2.2.2 _ _).1 e
  obtain ⟨z, hz, hδz⟩ :=
    smul_mem_of_attached hp hc hG hR hconn hfree hfr hside hLR hne hδ hs hs' hatt hatt' hδe
  obtain ⟨w, hw, hwe⟩ := hgen δ hδ z hz hδz
  obtain ⟨δ', hδ', e'⟩ := exists_conj_mem_closure hNg hw
  exact ⟨δ', hδ', by rw [← e', ← hwe, hδe, inv_smul_smul]⟩

end

end Teichmuller
