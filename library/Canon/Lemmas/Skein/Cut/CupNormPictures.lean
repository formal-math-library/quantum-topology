/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Cut.CupNormDefs
import Canon.Lemmas.Skein.Wall.Moves
import Canon.Lemmas.Skein.Wall.RibbonTube

/-!
# The normalisation of the cup move at a wall: the pictures of the strand

The strand and the finger of a cup move at a wall (`Skein.wallStrand`, `Skein.wallFinger`) are
the ribbons over the graphs `s ↦ (-1, s)` and `s ↦ (cupFingerX s, s)`, the straight-line
homotopies of `Skein.cupNormCurve` at the time `0`, and they coincide on the faces of the box
`[-3, 3]³`.  At the time `1` the ribbon of the strand is, in the new chart
`Skein.cupNormChart g`, the cap of the normal form (`Skein.wallCap`).

## Main statements

* `Skein.wallStrand_eq_ribbon`, `Skein.wallFinger_eq_ribbon`: the old pictures are ribbons.
* `Skein.wallStrand_diff_cupNormBox`: off the open box the old strand and the old finger
  coincide.
* `Skein.ribbon_strand_inter`: in the new box the new strand is the cap of the normal form.
-/

open Set

noncomputable section

namespace Skein

variable {ε : ℝ} {g : ℝ → ℝ} {Q : ℝ → ℝ}

/-- A point of the plane is `!₂[a, b]` exactly when its coordinates are `a` and `b`. -/
private theorem eq_vec_iff (x : EuclideanSpace ℝ (Fin 2)) (a b : ℝ) :
    x = !₂[a, b] ↔ x 0 = a ∧ x 1 = b := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    ext k
    fin_cases k <;> rfl

/-- The old strand is the ribbon at the time `0`. -/
theorem wallStrand_eq_ribbon (ε : ℝ) (X₁ Y₁ M₁ : ℝ → ℝ) :
    wallStrand ε = ribbon (cupNormCurve (fun _ => -1) X₁ Y₁ 0) (cupNormLevel ε M₁ 0) := by
  ext z
  simp only [ribbon, mem_ofPred_eq, cupNormCurve_zero, cupNormLevel_zero, eq_vec_iff]
  constructor
  · rintro ⟨h0, h⟩
    exact ⟨z.1 1, ⟨h0, rfl⟩, h⟩
  · rintro ⟨τ, ⟨h0, rfl⟩, h⟩
    exact ⟨h0, h⟩

/-- The old finger is the ribbon at the time `0`. -/
theorem wallFinger_eq_ribbon (ε : ℝ) (X₁ Y₁ M₁ : ℝ → ℝ) :
    wallFinger ε = ribbon (cupNormCurve cupFingerX X₁ Y₁ 0) (cupNormLevel ε M₁ 0) := by
  ext z
  simp only [ribbon, mem_ofPred_eq, cupNormCurve_zero, cupNormLevel_zero, eq_vec_iff, cupFingerX,
    sq]
  constructor
  · rintro ⟨h0, h⟩
    exact ⟨z.1 1, ⟨h0, rfl⟩, h⟩
  · rintro ⟨τ, ⟨h0, rfl⟩, h⟩
    exact ⟨h0, h⟩

/-- On the faces of the box, at the heights of the ribbons, the curve of the old finger is the
line of the old strand. -/
private theorem strand_iff_finger (hε : ε = 1 ∨ ε = -1) {p : EuclideanSpace ℝ (Fin 2) × ℝ}
    (hbox : p ∉ cupNormBox) (hh : |p.2 - ε * p.1 1 / 2| ≤ 1 / 4) :
    p.1 0 = -1 ↔ p.1 0 = 2 * Real.smoothTransition (1 - p.1 1 * p.1 1) - 1 := by
  by_cases h0 : |p.1 0| < 3
  · -- on the other faces the second coordinate is large
    have h1 : 1 ≤ p.1 1 * p.1 1 := by
      by_cases h1 : |p.1 1| < 3
      · have h2 : 3 ≤ |p.2| := by
          by_contra h2
          exact hbox ⟨Fin.forall_fin_two.2 ⟨h0, h1⟩, not_le.1 h2⟩
        rw [abs_le] at hh
        rcases hε with rfl | rfl <;> rcases le_abs'.1 h2 with h3 | h3 <;> nlinarith
      · rcases le_abs'.1 (not_lt.1 h1) with h3 | h3 <;> nlinarith
    rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
    norm_num
  · -- on the faces `x₀ = ± 3` there is neither
    have h3 := not_lt.1 h0
    have hs0 := Real.smoothTransition.nonneg (1 - p.1 1 * p.1 1)
    have hs1 := Real.smoothTransition.le_one (1 - p.1 1 * p.1 1)
    constructor
    · intro h
      rw [h] at h3
      norm_num at h3
    · intro h
      rw [h, le_abs'] at h3
      rcases h3 with h3 | h3 <;> linarith

/-- On the faces of the box the old strand and the old finger coincide. -/
theorem wallStrand_diff_cupNormBox (hε : ε = 1 ∨ ε = -1) :
    (wallStrand ε ∩ wallBall) \ cupNormBox = (wallFinger ε ∩ wallBall) \ cupNormBox := by
  ext p
  constructor
  · rintro ⟨⟨⟨h0, h⟩, hp⟩, hbox⟩
    exact ⟨⟨⟨(strand_iff_finger hε hbox h).1 h0, h⟩, hp⟩, hbox⟩
  · rintro ⟨⟨⟨h0, h⟩, hp⟩, hbox⟩
    exact ⟨⟨⟨(strand_iff_finger hε hbox h).2 h0, h⟩, hp⟩, hbox⟩

/-- The cap coordinate of a parameter `P` is `x`, when its square is the profile of `P ^ 2` and
`P` has the sign of `x`. -/
private theorem capCoord_eq_of_sq {P x : ℝ} (hsq : capProfile (P ^ 2) = x * x)
    (hpos : 0 ≤ x → 0 ≤ P) (hneg : x ≤ 0 → P ≤ 0) : capCoord P = x := by
  have h1 : capCoord P ^ 2 = x ^ 2 := by rw [capCoord_sq, hsq, sq]
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h1 with h | h
  · exact h
  · rcases le_total 0 x with hx | hx
    · have h2 : 0 ≤ capCoord P := mul_nonneg (hpos hx) (Real.sqrt_nonneg _)
      linarith
    · have h2 : capCoord P ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (hneg hx) (Real.sqrt_nonneg _)
      linarith

/-- In the new box the new strand is the cap of the normal form. -/
theorem ribbon_strand_inter (hQ : IsCupNormInner (-(3 / 2)) Q) (hg : StrictMono g)
    (hgw : ∀ h ∈ Icc (-(1 / 4) : ℝ) (5 / 4), g h = h - 1 / 2) :
    ribbon (cupNormCurve (fun _ => -1) (cupNormX (-(3 / 2)) Q) (cupNormY Q) 1)
        (cupNormLevel ε (cupNormHeight ε fun _ => 0) 1) ∩ cupNormChart g '' wallBall =
      cupNormChart g '' (wallCap ∩ wallBall) := by
  ext z
  simp only [ribbon, mem_inter_iff, mem_ofPred_eq, cupNormCurve_one, cupNormLevel_one, eq_vec_iff]
  constructor
  · rintro ⟨⟨τ, ⟨hX, hY⟩, hM⟩, p, hp, rfl⟩
    refine ⟨p, ⟨?_, hp⟩, rfl⟩
    have hX' : p.1 0 = 8 * cupNormX (-(3 / 2)) Q τ := by
      have h : (cupNormChart g p).1 0 = 1 / 8 * p.1 0 := rfl
      linarith
    have hY' : p.1 1 = 8 * cupNormY Q τ := by
      have h : (cupNormChart g p).1 1 = 1 / 8 * p.1 1 := rfl
      linarith
    -- inside the new box the parameter is in the inner part
    have hτ : τ ^ 2 ≤ 4 := by
      by_contra hτ
      rw [not_le] at hτ
      have hQ2 : Q τ ^ 2 = τ ^ 2 - 2 := by
        rcases le_total 0 τ with h0 | h0
        · rw [hQ.eq_of_le τ (by nlinarith), Real.sq_sqrt (by linarith)]
          ring
        · rw [hQ.eq_of_ge τ (by nlinarith), neg_sq, Real.sq_sqrt (by linarith)]
          ring
      have hη0 := Real.smoothTransition.nonneg (τ ^ 2 - 4)
      have hη1 := Real.smoothTransition.le_one (τ ^ 2 - 4)
      have hlt : cupNormX (-(3 / 2)) Q τ < -(3 / 8) := by
        rw [cupNormX, cupNormBlend, hQ2]
        nlinarith [mul_nonneg (sub_nonneg.2 hη1) (sub_nonneg.2 hτ.le)]
      have hp0 := (abs_le.1 (hp.1 0)).1
      linarith
    have hη : cupNormBlend τ = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    rw [cupNormX, hη] at hX'
    rw [cupNormY, hη] at hY'
    rw [cupNormHeight, hη] at hM
    constructor
    · -- the curve of the cap
      have hsq := capCoord_sq (Q τ)
      rw [capProfile] at hsq
      have e : (2 : ℝ) + p.1 0 = 1 / 2 - Q τ ^ 2 := by
        rw [hX']
        ring
      rw [e, hY']
      linarith
    · -- the heights
      dsimp only [cupNormChart] at hM
      rw [abs_le] at hM ⊢
      have h1 : g (-(1 / 4)) = -(1 / 4) - 1 / 2 := hgw _ ⟨le_rfl, by norm_num⟩
      have h2 : g (1 / 4) = 1 / 4 - 1 / 2 := hgw _ ⟨by norm_num, by norm_num⟩
      exact ⟨hg.le_iff_le.1 (by linarith), hg.le_iff_le.1 (by linarith)⟩
  · rintro ⟨p, ⟨⟨hc, hh⟩, hp⟩, rfl⟩
    refine ⟨?_, p, hp, rfl⟩
    -- the square of the parameter of the cap
    obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = -(3 / 2) - p.1 0 := ⟨_, rfl⟩
    have hprof : capProfile δ = p.1 1 * p.1 1 := by
      have e : (1 : ℝ) / 2 - δ = 2 + p.1 0 := by
        rw [hδ]
        ring
      rw [capProfile, e]
      linarith
    have hδ0 : 0 ≤ δ := by
      by_contra h
      have := capProfile_neg (not_le.1 h)
      nlinarith [mul_self_nonneg (p.1 1)]
    have hδ1 : δ ≤ 3 / 2 := by
      have := (abs_le.1 (hp.1 0)).1
      linarith
    -- the parameter of the cap, with the sign of the second coordinate
    obtain ⟨P, hP2, hPpos, hPneg⟩ :
        ∃ P : ℝ, P ^ 2 = δ ∧ (0 ≤ p.1 1 → 0 ≤ P) ∧ (p.1 1 ≤ 0 → P ≤ 0) := by
      rcases lt_trichotomy (p.1 1) 0 with h | h | h
      · exact ⟨-√δ, by rw [neg_sq, Real.sq_sqrt hδ0], fun h' => absurd h (not_lt.2 h'),
          fun _ => neg_nonpos.2 (Real.sqrt_nonneg _)⟩
      · have h0 : δ = 0 := by
          by_contra hne
          have := capProfile_pos (lt_of_le_of_ne hδ0 (Ne.symm hne))
          rw [hprof, h] at this
          simp at this
        exact ⟨0, by rw [h0]; norm_num, fun _ => le_rfl, fun _ => le_rfl⟩
      · exact ⟨√δ, Real.sq_sqrt hδ0, fun _ => Real.sqrt_nonneg _,
          fun h' => absurd h (not_lt.2 h')⟩
    have hcap : capCoord P = p.1 1 := capCoord_eq_of_sq (by rw [hP2]; exact hprof) hPpos hPneg
    -- the inner parameter takes the value `P` on `[-2, 2]`
    have hQ2 : Q 2 = √2 := by
      rw [hQ.eq_of_le 2 (by norm_num)]
      norm_num
    have hQm2 : Q (-2) = -√2 := by
      rw [hQ.eq_of_ge (-2) (by norm_num)]
      norm_num
    have hP : P ∈ Icc (Q (-2)) (Q 2) := by
      rw [hQ2, hQm2]
      have h2 : P ^ 2 ≤ √2 ^ 2 := by
        rw [Real.sq_sqrt (by norm_num), hP2]
        linarith
      exact abs_le_of_sq_le_sq' h2 (Real.sqrt_nonneg 2)
    obtain ⟨τ, hτ, hτP⟩ := intermediate_value_Icc (by norm_num : (-2 : ℝ) ≤ 2)
      hQ.contDiff.continuous.continuousOn hP
    have hη : cupNormBlend τ = 0 :=
      Real.smoothTransition.zero_of_nonpos (by nlinarith [hτ.1, hτ.2])
    refine ⟨τ, ⟨?_, ?_⟩, ?_⟩
    · change (1 / 8 : ℝ) * p.1 0 = cupNormX (-(3 / 2)) Q τ
      rw [cupNormX, hη, hτP, hP2, hδ]
      ring
    · change (1 / 8 : ℝ) * p.1 1 = cupNormY Q τ
      rw [cupNormY, hη, hτP, hcap]
      ring
    · change |g p.2 - cupNormHeight ε (fun _ => 0) τ| ≤ 1 / 4
      rw [cupNormHeight, hη, hgw p.2 ⟨(abs_le.1 hh).1, by linarith [(abs_le.1 hh).2]⟩]
      have e : p.2 - 1 / 2 - ((1 - 0) * (0 - 1 / 2) + 0 * (ε * τ / 2)) = p.2 := by ring
      rw [e]
      exact hh

end Skein
