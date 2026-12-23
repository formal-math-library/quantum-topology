/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.BigonWallExchange.Zone
import Canon.Lemmas.Skein.BigonWallPicture.Legs
import Canon.Lemmas.Skein.BigonRules.CollarPt

/-!
# The zone of the picture of an exchange, in the strip and in the box

The squeeze `Skein.Bigon.collarPt` of the thickened strip onto its middle third, followed by the
map `Skein.Bigon.boxMap` to the box, sends the segment orthogonal to the walls over a point `e`
of a wall to the leg over `e`, and the level `x` to the level `(x + 1) / 3`, away from the faces
of the box.  Hence it matches the zone of the picture of an exchange in the strip
(`Skein.Bigon.exchangeZone`) with the zone of the picture in the box
(`Skein.Bigon.exchangeBoxZone`):

* `Skein.Bigon.boxMap_collarPt_mem_exchangeBoxZone_iff`: the squeeze of a point lies, in the box,
  in the zone with the turning level `(ξ + 1) / 3` and the feet at `(ξ + 1) / 3 + m / 3` exactly
  when the point lies in the zone of the strip with the turning level `ξ` and the feet at
  `ξ + m`.
-/

open Set Skein Skein.KRel

noncomputable section

namespace Skein.Bigon

/-- The image in the box of the squeeze of a point `((x, y), h)` of the thickened strip is the
point `(boxSigmoid y, -boxTanh h, (x + 1) / 3)`. -/
private theorem boxMap_collarPt_eq (g : (Icc (0 : ℝ) 1 × ℝ) × ℝ) :
    boxMap (collarPt g) = (boxSigmoid g.1.2, -boxTanh g.2, ((g.1.1 : ℝ) + 1) / 3) := by
  have h : ((collarPt g).1.1 : ℝ) = ((g.1.1 : ℝ) + 1) / 3 := coords_collarPt_fst g
  rw [← boxStd_collarPt, boxStd, h]
  rfl

/-- The squeeze of a point of the thickened strip is, in the box, the point of the leg over `e`
at its level exactly when the point lies on the segment orthogonal to the walls over `e`. -/
private theorem boxMap_collarPt_eq_legPt_iff (g : (Icc (0 : ℝ) 1 × ℝ) × ℝ) (e : ℝ × ℝ) :
    boxMap (collarPt g) = legPt e (((g.1.1 : ℝ) + 1) / 3) ↔ g = segPt e g.1.1 := by
  have hx : (g.1.1 : ℝ) ∈ Icc (0 : ℝ) 1 := g.1.1.2
  have hz : ((g.1.1 : ℝ) + 1) / 3 ∈ Icc (1 / 9 : ℝ) (8 / 9) :=
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hseg : coords (segPt e g.1.1) = ((g.1.1 : ℝ), e.1, e.2) := coords_stripPt hx e.1 e.2
  rw [boxMap_collarPt_eq, legPt_of_mem hz]
  constructor
  · intro h
    have h1 : g.1.2 = e.1 := strictMono_boxSigmoid.injective (congrArg Prod.fst h)
    have h2 : g.2 = e.2 := strictMono_boxTanh.injective
      (neg_injective (congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h))
    apply coords_injective
    rw [hseg, ← h1, ← h2]
    rfl
  · intro h
    have h' : coords g = ((g.1.1 : ℝ), e.1, e.2) := (congrArg coords h).trans hseg
    have h1 : g.1.2 = e.1 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h'
    have h2 : g.2 = e.2 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h'
    rw [h1, h2]

/-- **The zone of the picture in the strip and in the box.**  Let the turn of the strip with
the turning level `ξ` and the feet at the level `ξ + m` lie in the zone of the straight legs of
the wall `r`, its tip towards the wall.  The squeeze of a point of the thickened strip lies, in
the box, in the zone of the picture of an exchange with the turning level `(ξ + 1) / 3` and the
feet at the level `(ξ + 1) / 3 + m / 3` exactly when the point lies in the zone of the picture in
the strip. -/
theorem boxMap_collarPt_mem_exchangeBoxZone_iff {r : Bool} {e₀ e₁ : ℝ × ℝ} {ξ m : ℝ}
    (hl : cond r (m < 0 ∧ 5 / 6 < ξ + m ∧ ξ < 1) (0 < m ∧ ξ + m < 1 / 6 ∧ 0 < ξ))
    (g : (Icc (0 : ℝ) 1 × ℝ) × ℝ) :
    boxMap (collarPt g) ∈ exchangeBoxZone r e₀ e₁ ((ξ + 1) / 3) (m / 3) ↔
      g ∈ exchangeZone r e₀ e₁ ξ m := by
  have hbox := boxMap_collarPt_eq g
  have hz : (boxMap (collarPt g)).2.2 = ((g.1.1 : ℝ) + 1) / 3 := by rw [hbox]
  -- the levels of the feet
  have hlev : cond r ((ξ + 1) / 3 + m / 3 ≤ (boxMap (collarPt g)).2.2)
      ((boxMap (collarPt g)).2.2 ≤ (ξ + 1) / 3 + m / 3) ↔
      cond r (ξ + m ≤ (g.1.1 : ℝ)) ((g.1.1 : ℝ) ≤ ξ + m) := by
    rw [hz]
    cases r
    · simp only [cond_false]
      constructor <;> intro h <;> linarith
    · simp only [cond_true]
      constructor <;> intro h <;> linarith
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨hlev.1 h1, ?_⟩
    rcases h2 with ⟨e, he, h3⟩ | ⟨τ, hτ⟩
    · rw [hz] at h3
      have h5 := (boxMap_collarPt_eq_legPt_iff g e).1 h3
      rcases List.mem_cons.1 he with rfl | he
      · exact Or.inl h5
      · rw [List.mem_singleton] at he
        subst he
        exact Or.inr (Or.inl h5)
    · refine Or.inr (Or.inr ⟨τ, ?_⟩)
      have h4 : (ξ + 1) / 3 + m / 3 * τ ^ 2 = ((g.1.1 : ℝ) + 1) / 3 := by
        rw [← hz, ← hτ]
        rfl
      have h5 : ξ + m * τ ^ 2 = (g.1.1 : ℝ) := by linarith
      have h6 : boxMap (collarPt g) =
          legPt (e₀ + Real.smoothTransition ((τ + 1) / 2) • (e₁ - e₀))
            (((g.1.1 : ℝ) + 1) / 3) := by
        rw [← hτ, turnPt, h4]
      rw [stripTurnPt, h5]
      exact ((boxMap_collarPt_eq_legPt_iff g _).1 h6).symm
  · rintro ⟨h1, h2⟩
    refine ⟨hlev.2 h1, ?_⟩
    rcases h2 with h2 | h2 | ⟨τ, hτ⟩
    · rw [(boxMap_collarPt_eq_legPt_iff g e₀).2 h2]
      exact Or.inl (legPt_mem_legs (List.mem_cons_self ..) _)
    · rw [(boxMap_collarPt_eq_legPt_iff g e₁).2 h2]
      exact Or.inl (legPt_mem_legs (List.mem_cons_of_mem _ (List.mem_cons_self ..)) _)
    · refine Or.inr ⟨τ, ?_⟩
      -- the level of the point of the turn is not clamped
      have hg1 : (g.1.1 : ℝ) = max 0 (min 1 (ξ + m * τ ^ 2)) := by
        rw [← hτ]
        rfl
      have hsq : 0 ≤ τ ^ 2 := sq_nonneg τ
      have h5 : ξ + m * τ ^ 2 = (g.1.1 : ℝ) := by
        cases r
        · obtain ⟨hm, h2, h3⟩ := hl
          simp only [cond_false] at h1
          have h8 : 0 ≤ ξ + m * τ ^ 2 := by nlinarith
          have h9 : ξ + m * τ ^ 2 ≤ 1 := by
            by_contra hc
            rw [min_eq_left (not_le.1 hc).le, max_eq_right zero_le_one] at hg1
            linarith
          rw [hg1, min_eq_right h9, max_eq_right h8]
        · obtain ⟨hm, h2, h3⟩ := hl
          simp only [cond_true] at h1
          have h9 : ξ + m * τ ^ 2 ≤ 1 := by nlinarith
          have h8 : 0 ≤ ξ + m * τ ^ 2 := by
            by_contra hc
            rw [min_eq_right h9, max_eq_left (not_le.1 hc).le] at hg1
            linarith
          rw [hg1, min_eq_right h9, max_eq_right h8]
      have h6 : g = segPt (e₀ + Real.smoothTransition ((τ + 1) / 2) • (e₁ - e₀)) g.1.1 := by
        rw [← h5]
        exact hτ.symm
      rw [(boxMap_collarPt_eq_legPt_iff g _).2 h6, turnPt]
      congr 1
      linarith

end Skein.Bigon
