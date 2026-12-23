import Canon.Other.Proofs.Lemmas.Knot.Tie.CircleWindow
import Canon.Other.Proofs.Lemmas.Knot.Tie.Squeeze

/-!
# Squeezing a plane sum in normal form between two planes

The halves of a plane sum in normal form are moved into `-1 < x` and `x < 1`, keeping the arcs of
the round circle near the plane `x = 0`.
-/

noncomputable section

open scoped ContDiff
open Set Real

namespace Canon.Tie

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- `A`, `B`, `L` are a plane sum in normal form with margin `δ`: outside their halves `A` and `B`
follow the round circle, and `L` follows `B` on `‖t‖ ≤ 1/4` and `A` on `1/4 ≤ ‖t‖`. -/
structure IsNormalForm (A B L : Knot) (δ : ℝ) : Prop where
  pos : 0 < δ
  le_eighth : δ ≤ 1 / 8
  left_circle : ∀ t : ℝ, ‖(t : UnitAddCircle)‖ ≤ 1 / 4 + δ → A.curve t = Knot.unknot.curve t
  left_neg : ∀ t : ℝ, 1 / 4 < ‖(t : UnitAddCircle)‖ → A.curve t 0 < 0
  right_circle : ∀ t : ℝ, 1 / 4 - δ ≤ ‖(t : UnitAddCircle)‖ → B.curve t = Knot.unknot.curve t
  right_pos : ∀ t : ℝ, ‖(t : UnitAddCircle)‖ < 1 / 4 → 0 < B.curve t 0
  eq_right : ∀ t : ℝ, ‖(t : UnitAddCircle)‖ ≤ 1 / 4 → L.curve t = B.curve t
  eq_left : ∀ t : ℝ, 1 / 4 ≤ ‖(t : UnitAddCircle)‖ → L.curve t = A.curve t

/-- A plane sum in normal form is squeezed to one with `A` in `x > -1`, `B` in `x < 1` and `L`
in `x > -1`. -/
theorem IsNormalForm.exists_squeezed {A B L : Knot} {δ : ℝ} (h : IsNormalForm A B L δ) :
    ∃ A' B' L' : Knot, A.type = A'.type ∧ B.type = B'.type ∧ L.type = L'.type ∧
      IsNormalForm A' B' L' δ ∧ (∀ t, -1 < A'.curve t 0) ∧ (∀ t, B'.curve t 0 < 1) ∧
      ∀ t, -1 < L'.curve t 0 := by
  have hδ := h.pos
  have hδ8 := h.le_eighth
  have hη0 : 0 < sin (2 * π * δ) :=
    sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [pi_pos])
  have hη1 : sin (2 * π * δ) < 1 := by
    rw [← sin_pi_div_two]
    exact sin_lt_sin_of_lt_of_le_pi_div_two (by nlinarith [pi_pos]) le_rfl (by nlinarith [pi_pos])
  obtain ⟨g, hg, hgd, hgid, hggt, hgneg⟩ := exists_squeeze hη0 hη1
  set g' : ℝ → ℝ := fun x => -g (-x) with hg'
  have hg's : ContDiff ℝ ∞ g' := (hg.comp contDiff_neg).neg
  have hg'd : ∀ x, 0 < deriv g' x := fun x => by
    have h := ((hg.differentiable (by simp) (-x)).hasDerivAt.comp x (hasDerivAt_neg x)).neg
    rw [show g' = -(g ∘ fun x => -x) from rfl, h.deriv]
    simpa using hgd (-x)
  have hg'id : ∀ x, x ≤ sin (2 * π * δ) → g' x = x := fun x hx => by
    simp [g', hgid (-x) (by linarith)]
  obtain ⟨A₀, hA₀, eA⟩ := exists_firstCoord A hg hgd
  obtain ⟨B₀, hB₀, eB⟩ := exists_firstCoord B hg's hg'd
  obtain ⟨L₀, hL₀, eL⟩ := exists_firstCoord L hg hgd
  obtain ⟨L₁, hL₁, eL'⟩ := exists_firstCoord L₀ hg's hg'd
  have ext3 : ∀ {p : E} {a : ℝ}, a = p 0 → !₂[a, p 1, p 2] = p := fun {p a} h => by
    subst h; ext j; fin_cases j <;> simp
  have hn : ∀ t : ℝ, ‖(t : UnitAddCircle)‖ ≤ 1 / 2 := fun t => by
    simpa using AddCircle.norm_le_half_period (1 : ℝ) one_ne_zero (x := (t : UnitAddCircle))
  have hnn : ∀ t : ℝ, 0 ≤ ‖(t : UnitAddCircle)‖ := fun t => norm_nonneg _
  have hcA : ∀ t : ℝ, ‖(t : UnitAddCircle)‖ ≤ 1 / 4 + δ →
      g (Knot.unknot.curve t 0) = Knot.unknot.curve t 0 := fun t ht => by
    refine hgid _ ?_
    have h1 : cos (2 * π * (1 / 4 + δ)) = -sin (2 * π * δ) := by
      rw [show 2 * π * (1 / 4 + δ) = 2 * π * δ + π / 2 by ring, cos_add_pi_div_two]
    rw [← h1, unknot_zero_eq_cos_norm]
    exact cos_le_cos_of_nonneg_of_le_pi (mul_nonneg (by positivity) (hnn t))
      (by nlinarith [pi_pos]) (by nlinarith [pi_pos])
  have hcB : ∀ t : ℝ, 1 / 4 - δ ≤ ‖(t : UnitAddCircle)‖ →
      g' (Knot.unknot.curve t 0) = Knot.unknot.curve t 0 := fun t ht => by
    refine hg'id _ ?_
    have h2 : cos (2 * π * (1 / 4 - δ)) = sin (2 * π * δ) := by
      rw [show 2 * π * (1 / 4 - δ) = π / 2 - 2 * π * δ by ring, cos_pi_div_two_sub]
    rw [← h2, unknot_zero_eq_cos_norm]
    exact cos_le_cos_of_nonneg_of_le_pi (by nlinarith [pi_pos])
      (by nlinarith [pi_pos, hn t]) (by nlinarith [pi_pos])
  have hquarter : ∀ t : ℝ, ‖(t : UnitAddCircle)‖ = 1 / 4 → Knot.unknot.curve t 0 = 0 :=
    fun t ht => by
      rw [unknot_zero_eq_cos_norm, ht, show 2 * π * (1 / 4) = π / 2 by ring, cos_pi_div_two]
  have hA₀neg : ∀ t : ℝ, 1 / 4 < ‖(t : UnitAddCircle)‖ → A₀.curve t 0 < 0 := fun t ht => by
    simpa [hA₀] using hgneg _ (h.left_neg t ht)
  have hB₀pos : ∀ t : ℝ, ‖(t : UnitAddCircle)‖ < 1 / 4 → 0 < B₀.curve t 0 := fun t ht => by
    have := hgneg (-B.curve t 0) (by linarith [h.right_pos t ht])
    simp only [hB₀, g']
    simp
    linarith
  have hB₀c : ∀ t : ℝ, 1 / 4 - δ ≤ ‖(t : UnitAddCircle)‖ → B₀.curve t = Knot.unknot.curve t :=
    fun t ht => by simp only [hB₀, h.right_circle t ht]; exact ext3 (hcB t ht)
  have hA₀c : ∀ t : ℝ, ‖(t : UnitAddCircle)‖ ≤ 1 / 4 + δ → A₀.curve t = Knot.unknot.curve t :=
    fun t ht => by simp only [hA₀, h.left_circle t ht]; exact ext3 (hcA t ht)
  have hL₁B : ∀ t : ℝ, ‖(t : UnitAddCircle)‖ ≤ 1 / 4 → L₁.curve t = B₀.curve t := fun t ht => by
    simp only [hL₁, hL₀, hB₀, h.eq_right t ht]
    have hge : 0 ≤ B.curve t 0 := by
      rcases eq_or_lt_of_le ht with e | e
      · rw [h.right_circle t (by rw [e]; linarith), hquarter t e]
      · exact (h.right_pos t e).le
    simp [hgid (B.curve t 0) (by linarith)]
  have hL₁A : ∀ t : ℝ, 1 / 4 ≤ ‖(t : UnitAddCircle)‖ → L₁.curve t = A₀.curve t := fun t ht => by
    simp only [hL₁, hL₀, hA₀, h.eq_left t ht]
    have hle : g (A.curve t 0) ≤ 0 := by
      rcases eq_or_lt_of_le ht with e | e
      · rw [h.left_circle t (by rw [← e]; linarith), hquarter t e.symm, hgid 0 (by linarith)]
      · exact (hgneg _ (h.left_neg t e)).le
    simp [hg'id (g (A.curve t 0)) (by linarith)]
  have hA₀gt : ∀ t, -1 < A₀.curve t 0 := fun t => by simpa [hA₀] using hggt _
  refine ⟨A₀, B₀, L₁, eA, eB, eL.trans eL',
    ⟨hδ, hδ8, hA₀c, hA₀neg, hB₀c, hB₀pos, hL₁B, hL₁A⟩, hA₀gt, fun t => ?_, fun t => ?_⟩
  · have := hggt (-B.curve t 0)
    simp only [hB₀, g']
    simp
    linarith
  · rcases le_total ‖(t : UnitAddCircle)‖ (1 / 4) with h' | h'
    · rw [hL₁B t h']
      rcases eq_or_lt_of_le h' with e | e
      · rw [hB₀c t (by rw [e]; linarith), hquarter t e]; norm_num
      · linarith [hB₀pos t e]
    · rw [hL₁A t h']; exact hA₀gt t

end Canon.Tie
