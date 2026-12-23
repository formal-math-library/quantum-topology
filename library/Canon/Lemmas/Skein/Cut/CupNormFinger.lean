/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Cut.CupNormCurve
import Canon.Lemmas.Skein.Wall.Moves
import Canon.Lemmas.Skein.Wall.RibbonTube

/-!
# The normalisation of the cup move at a wall: the picture of the finger

At the time `1` of the straight-line homotopy `Skein.cupNormCurve` the ribbon of the finger of
a cup move at a wall is, in the new chart `Skein.cupNormChart g`, the finger of the normal form
(`Skein.wallCapFinger`): inside the new box its curve is `s ↦ (1/2 - s², capCoord s)` and its
middle line is at the height `smoothTransition (3/2 - s²) * smoothTransition (1/2 + ε capCoord s)`.

Outside the new box the new strand and the new finger coincide: where `|s| ≥ 9/5` the two curves
and the two heights are the same, parameter by parameter, and where `|s| < 9/5` both ribbons are
inside the new box.

## Main statements

* `Skein.ribbon_finger_inter`: in the new box the new finger is the finger of the normal form.
* `Skein.ribbon_strand_diff`: outside the new box the new strand and the new finger coincide.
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

/-- The middle height of the finger of the normal form lies in `[0, 1]`. -/
private theorem finger_height_mem (a b : ℝ) :
    Real.smoothTransition a * Real.smoothTransition b ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)⟩

/-- In the new box the new finger is the finger of the normal form. -/
theorem ribbon_finger_inter (hg : StrictMono g)
    (hgw : ∀ h ∈ Icc (-(1 / 4) : ℝ) (5 / 4), g h = h - 1 / 2) :
    ribbon (cupNormCurve cupFingerX (cupNormX (1 / 2) fun s => s) (cupNormY fun s => s) 1)
        (cupNormLevel ε (cupNormHeight ε (cupNormFingerHeight ε)) 1) ∩
        cupNormChart g '' wallBall =
      cupNormChart g '' (wallCapFinger ε ∩ wallBall) := by
  ext z
  simp only [ribbon, mem_inter_iff, mem_ofPred_eq, cupNormCurve_one, cupNormLevel_one, eq_vec_iff]
  constructor
  · rintro ⟨⟨τ, ⟨hX, hY⟩, hM⟩, p, hp, rfl⟩
    refine ⟨p, ⟨?_, hp⟩, rfl⟩
    have hX' : p.1 0 = 8 * cupNormX (1 / 2) (fun s => s) τ := by
      have h : (cupNormChart g p).1 0 = 1 / 8 * p.1 0 := rfl
      linarith
    have hY' : p.1 1 = 8 * cupNormY (fun s => s) τ := by
      have h : (cupNormChart g p).1 1 = 1 / 8 * p.1 1 := rfl
      linarith
    -- inside the new box the parameter is in the inner part
    have hτ : τ ^ 2 ≤ 4 := by
      by_contra hτ
      rw [not_le] at hτ
      have hη0 := Real.smoothTransition.nonneg (τ ^ 2 - 4)
      have hη1 := Real.smoothTransition.le_one (τ ^ 2 - 4)
      have hlt : cupNormX (1 / 2) (fun s => s) τ < -(3 / 8) := by
        rw [cupNormX, cupNormBlend]
        nlinarith [mul_nonneg (sub_nonneg.2 hη1) (sub_nonneg.2 hτ.le)]
      have hp0 := (abs_le.1 (hp.1 0)).1
      linarith
    have hη : cupNormBlend τ = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    rw [cupNormX, hη] at hX'
    rw [cupNormY, hη] at hY'
    rw [cupNormHeight, hη] at hM
    have e0 : p.1 0 = 1 / 2 - τ ^ 2 := by
      rw [hX']
      ring
    have e1 : p.1 1 = capCoord τ := by
      rw [hY']
      ring
    constructor
    · -- the curve of the finger
      have hsq := capCoord_sq τ
      rw [capProfile] at hsq
      rw [e0, e1]
      linarith
    · -- the heights
      dsimp only [cupNormChart] at hM
      have hμ : Real.smoothTransition (1 + p.1 0) * Real.smoothTransition (1 / 2 + ε * p.1 1) =
          cupNormFingerHeight ε τ := by
        rw [cupNormFingerHeight, e0, e1]
        congr 2
        ring
      rw [hμ]
      have hμm := finger_height_mem (3 / 2 - τ ^ 2) (1 / 2 + ε * capCoord τ)
      rw [← cupNormFingerHeight] at hμm
      rw [abs_le] at hM ⊢
      have h1 : g (cupNormFingerHeight ε τ - 1 / 4) = cupNormFingerHeight ε τ - 1 / 4 - 1 / 2 :=
        hgw _ ⟨by linarith [hμm.1], by linarith [hμm.2]⟩
      have h2 : g (cupNormFingerHeight ε τ + 1 / 4) = cupNormFingerHeight ε τ + 1 / 4 - 1 / 2 :=
        hgw _ ⟨by linarith [hμm.1], by linarith [hμm.2]⟩
      have h3 : cupNormFingerHeight ε τ - 1 / 4 ≤ p.2 := hg.le_iff_le.1 (by linarith)
      have h4 : p.2 ≤ cupNormFingerHeight ε τ + 1 / 4 := hg.le_iff_le.1 (by linarith)
      exact ⟨by linarith, by linarith⟩
  · rintro ⟨p, ⟨⟨hc, hh⟩, hp⟩, rfl⟩
    refine ⟨?_, p, hp, rfl⟩
    -- the square of the parameter of the finger
    obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = 1 / 2 - p.1 0 := ⟨_, rfl⟩
    have hprof : capProfile δ = p.1 1 * p.1 1 := by
      have e : (1 : ℝ) / 2 - δ = p.1 0 := by
        rw [hδ]
        ring
      rw [capProfile, e]
      linarith
    have hδ0 : 0 ≤ δ := by
      by_contra h
      have := capProfile_neg (not_le.1 h)
      nlinarith [mul_self_nonneg (p.1 1)]
    have hδ1 : δ ≤ 7 / 2 := by
      have := (abs_le.1 (hp.1 0)).1
      linarith
    -- the parameter of the finger, with the sign of the second coordinate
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
    have hη : cupNormBlend P = 0 :=
      Real.smoothTransition.zero_of_nonpos (by rw [hP2]; linarith)
    refine ⟨P, ⟨?_, ?_⟩, ?_⟩
    · change (1 / 8 : ℝ) * p.1 0 = cupNormX (1 / 2) (fun s => s) P
      rw [cupNormX, hη, hP2, hδ]
      ring
    · change (1 / 8 : ℝ) * p.1 1 = cupNormY (fun s => s) P
      rw [cupNormY, hη, hcap]
      ring
    · change |g p.2 - cupNormHeight ε (cupNormFingerHeight ε) P| ≤ 1 / 4
      have hμ : cupNormFingerHeight ε P =
          Real.smoothTransition (1 + p.1 0) * Real.smoothTransition (1 / 2 + ε * p.1 1) := by
        rw [cupNormFingerHeight, hcap, hP2, hδ]
        congr 2
        ring
      have hμm := finger_height_mem (1 + p.1 0) (1 / 2 + ε * p.1 1)
      have hh' := abs_le.1 hh
      rw [cupNormHeight, hη, hμ, hgw p.2 ⟨by linarith [hμm.1], by linarith [hμm.2]⟩]
      have e : p.2 - 1 / 2 - ((1 - 0) * (Real.smoothTransition (1 + p.1 0) *
          Real.smoothTransition (1 / 2 + ε * p.1 1) - 1 / 2) + 0 * (ε * P / 2)) =
          p.2 - Real.smoothTransition (1 + p.1 0) *
            Real.smoothTransition (1 / 2 + ε * p.1 1) := by ring
      rw [e]
      exact hh

/-- Over an inner parameter, where the blending function vanishes, a new ribbon whose curve
stays in the square of the new chart lies in the new box. -/
private theorem mem_image_cupNormChart_of_blend_eq_zero
    (hgw : ∀ h ∈ Icc (-(1 / 4) : ℝ) (5 / 4), g h = h - 1 / 2) {d : ℝ} {q μ : ℝ → ℝ} {τ : ℝ}
    (hη : cupNormBlend τ = 0) (hd : |d - q τ ^ 2| ≤ 3) (hμ : μ τ ∈ Icc (0 : ℝ) 1)
    {z : EuclideanSpace ℝ (Fin 2) × ℝ} (hX : z.1 0 = cupNormX d q τ)
    (hY : z.1 1 = cupNormY q τ) (hM : |z.2 - cupNormHeight ε μ τ| ≤ 1 / 4) :
    z ∈ cupNormChart g '' wallBall := by
  rw [cupNormX, hη] at hX
  rw [cupNormY, hη] at hY
  rw [cupNormHeight, hη, abs_le] at hM
  obtain ⟨hμ0, hμ1⟩ := hμ
  have hc : |capCoord (q τ)| ≤ 1 := by
    rw [← sq_le_one_iff_abs_le_one, capCoord_sq]
    exact capProfile_le_one _
  refine ⟨((8 : ℝ) • z.1, z.2 + 1 / 2), ⟨?_, ?_⟩, ?_⟩
  · intro k
    fin_cases k
    · have e : ((8 : ℝ) • z.1) 0 = d - q τ ^ 2 := by
        change (8 : ℝ) * z.1 0 = d - q τ ^ 2
        rw [hX]
        ring
      change |((8 : ℝ) • z.1) 0| ≤ 3
      rw [e]
      exact hd
    · have e : ((8 : ℝ) • z.1) 1 = capCoord (q τ) := by
        change (8 : ℝ) * z.1 1 = capCoord (q τ)
        rw [hY]
        ring
      change |((8 : ℝ) • z.1) 1| ≤ 3
      rw [e]
      linarith
  · exact ⟨by linarith, by linarith⟩
  · refine Prod.ext ?_ ?_
    · change (1 / 8 : ℝ) • ((8 : ℝ) • z.1) = z.1
      rw [smul_smul]
      norm_num
    · change g (z.2 + 1 / 2) = z.2
      rw [hgw _ ⟨by linarith, by linarith⟩]
      ring

/-- Where `|s| ≥ 9/5` the middle line of the new finger is at the height of that of the new
strand. -/
private theorem cupNormHeight_finger_of_le_abs {τ : ℝ} (hτ : 9 / 5 ≤ |τ|) :
    cupNormHeight ε (cupNormFingerHeight ε) τ = cupNormHeight ε (fun _ => 0) τ := by
  have h2 : (9 / 5 : ℝ) ^ 2 ≤ τ ^ 2 := by
    rw [← sq_abs τ]
    exact pow_le_pow_left₀ (by norm_num) hτ 2
  rw [cupNormHeight, cupNormHeight, cupNormFingerHeight,
    Real.smoothTransition.zero_of_nonpos (by norm_num at h2 ⊢; linarith), zero_mul]

/-- Where `|s| < 9/5` the blending function vanishes. -/
private theorem cupNormBlend_of_abs_lt {τ : ℝ} (hτ : |τ| < 9 / 5) : cupNormBlend τ = 0 := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hτ
  exact cupNormBlend_of_sq_le (by nlinarith)

/-- Outside the new box the new strand and the new finger coincide. -/
theorem ribbon_strand_diff (hQ : IsCupNormInner (-(3 / 2)) Q)
    (hgw : ∀ h ∈ Icc (-(1 / 4) : ℝ) (5 / 4), g h = h - 1 / 2) :
    ribbon (cupNormCurve (fun _ => -1) (cupNormX (-(3 / 2)) Q) (cupNormY Q) 1)
        (cupNormLevel ε (cupNormHeight ε fun _ => 0) 1) \ cupNormChart g '' wallBall =
      ribbon (cupNormCurve cupFingerX (cupNormX (1 / 2) fun s => s) (cupNormY fun s => s) 1)
        (cupNormLevel ε (cupNormHeight ε (cupNormFingerHeight ε)) 1) \
        cupNormChart g '' wallBall := by
  ext z
  simp only [ribbon, mem_sdiff, mem_ofPred_eq, cupNormCurve_one, cupNormLevel_one, eq_vec_iff]
  refine and_congr_left fun hz => ?_
  constructor
  · rintro ⟨τ, ⟨hX, hY⟩, hM⟩
    have hτ : 9 / 5 ≤ |τ| := by
      by_contra hτ
      rw [not_le] at hτ
      -- over the inner parameters the new strand is in the new box
      obtain ⟨hτ1, hτ2⟩ := abs_lt.1 hτ
      have hmono : Monotone Q := (strictMono_of_deriv_pos hQ.deriv_pos).monotone
      have hr : (0 : ℝ) ≤ (9 / 5 : ℝ) ^ 2 + -(3 / 2) - 1 / 2 := by norm_num
      have hq1 : Q τ ≤ √((9 / 5 : ℝ) ^ 2 + -(3 / 2) - 1 / 2) :=
        (hmono hτ2.le).trans (hQ.eq_of_le _ le_rfl).le
      have hq2 : -√((9 / 5 : ℝ) ^ 2 + -(3 / 2) - 1 / 2) ≤ Q τ := by
        have h1 := hQ.eq_of_ge (-(9 / 5)) le_rfl
        rw [neg_sq] at h1
        exact h1.ge.trans (hmono hτ1.le)
      have hq : Q τ ^ 2 ≤ (9 / 5 : ℝ) ^ 2 + -(3 / 2) - 1 / 2 := by
        have h1 := sq_le_sq' hq2 hq1
        rwa [Real.sq_sqrt hr] at h1
      refine hz (mem_image_cupNormChart_of_blend_eq_zero hgw (cupNormBlend_of_abs_lt hτ)
        ?_ (μ := fun _ => 0) ⟨le_rfl, zero_le_one⟩ hX hY hM)
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (Q τ)]
    obtain ⟨eX, eY⟩ := hQ.cupNorm_eq (Or.inr rfl) hτ
    exact ⟨τ, ⟨hX.trans eX, hY.trans eY⟩, by rwa [cupNormHeight_finger_of_le_abs hτ]⟩
  · rintro ⟨τ, ⟨hX, hY⟩, hM⟩
    have hτ : 9 / 5 ≤ |τ| := by
      by_contra hτ
      rw [not_le] at hτ
      -- over the inner parameters the new finger is in the new box
      obtain ⟨hτ1, hτ2⟩ := abs_lt.1 hτ
      refine hz (mem_image_cupNormChart_of_blend_eq_zero hgw (cupNormBlend_of_abs_lt hτ)
        ?_ (cupNormFingerHeight_mem ε τ) hX hY hM)
      rw [abs_le]
      constructor <;> nlinarith
    obtain ⟨eX, eY⟩ := hQ.cupNorm_eq (Or.inr rfl) hτ
    exact ⟨τ, ⟨hX.trans eX.symm, hY.trans eY.symm⟩, by rwa [← cupNormHeight_finger_of_le_abs hτ]⟩

end Skein
