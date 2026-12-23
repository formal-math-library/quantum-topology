/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.RelKauffman.BaseArcs

/-!
# The points of an arc over the windows

A parameter of an arc of a gated family which lies in a window or a collar piece of its band lies
near one of the two ends of the arc.
-/

open scoped Manifold ContDiff

open Set Diagram

noncomputable section

namespace Skein

namespace RelKauffmanCylinder

open KauffmanSphere (E3 coreLink)

variable {n : ℕ} {θ : Fin (2 * n) → ℝ} {w : ℝ} {σ : Fin n → ℝ × ℝ → E3}

/-- The strip parameters at the distance `d ≤ 3/8` from the two ends of a window, on either side,
are parameters of the extended window. -/
private theorem zone_param_mem {e d : ℝ} (he : |e| = 1) (hd0 : 0 ≤ d) (hd : d ≤ 3 / 8) :
    (-(1 / 8) ≤ 1 / 2 + e * (1 / 4 + d) ∧ 1 / 2 + e * (1 / 4 + d) ≤ 9 / 8) ∧
      -(1 / 8) ≤ 1 / 2 - e * (1 / 4 + d) ∧ 1 / 2 - e * (1 / 4 + d) ≤ 9 / 8 := by
  rcases (abs_eq zero_le_one).1 he with h | h <;> rw [h] <;>
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- A strip parameter in `[-1/16, 17/16]` of a window is a parameter of the open middle part of
the window, or lies at the distance at most `5/16` after the entry or before the exit of the
window. -/
private theorem zone_param_cases {k : ℕ} {Ψ : Fin k → ℝ × ℝ → E3} {iW : Fin n → Fin k}
    {tW cW eW : Fin n → ℝ} (hg : IsGated σ Ψ iW tW cW eW) (l : Fin n) {x : ℝ}
    (hx0 : -(1 / 16) ≤ x) (hx1 : x ≤ 17 / 16) :
    (1 / 4 < x ∧ x < 3 / 4) ∨
      (∃ d ∈ Icc (0 : ℝ) (5 / 16), tW l + cW l * x = entryAt tW cW l + |cW l| * d) ∨
        ∃ d ∈ Icc (0 : ℝ) (5 / 16), tW l + cW l * x = exitAt tW cW l - |cW l| * d := by
  rcases lt_or_ge (1 / 4) x with h1 | h1
  · rcases lt_or_ge x (3 / 4) with h2 | h2
    · exact Or.inl ⟨h1, h2⟩
    · rcases hg.sign_cases l with ⟨h, -⟩ | ⟨h, -⟩
      · refine Or.inr (Or.inl ⟨x - 3 / 4, ⟨by linarith, by linarith⟩, ?_⟩)
        rw [entryAt, if_pos h, abs_of_pos h]
        ring
      · refine Or.inr (Or.inr ⟨x - 3 / 4, ⟨by linarith, by linarith⟩, ?_⟩)
        rw [exitAt, if_neg h.not_gt, abs_of_neg h]
        ring
  · rcases hg.sign_cases l with ⟨h, -⟩ | ⟨h, -⟩
    · refine Or.inr (Or.inr ⟨1 / 4 - x, ⟨by linarith, by linarith⟩, ?_⟩)
      rw [exitAt, if_pos h, abs_of_pos h]
      ring
    · refine Or.inr (Or.inl ⟨1 / 4 - x, ⟨by linarith, by linarith⟩, ?_⟩)
      rw [entryAt, if_neg h.not_gt, abs_of_neg h]
      ring

/-- **The points of an arc over the windows.**  A parameter of the arc from the window
`j` to the window `j'` which lies, modulo `1`, in a window or a collar piece of the band lies at
the distance at most `5/16` from the lateral surface at one of the two ends of the arc. -/
theorem IsGated.arc_inWindow_cases (hθ : IsStdAngles θ w) (hσ : IsOuterStrips θ w σ) {k : ℕ}
    {Ψ : Fin k → ℝ × ℝ → E3} {iW : Fin n → Fin k} {tW cW eW : Fin n → ℝ}
    (hg : IsGated σ Ψ iW tW cW eW) {j j' : Fin n} {m : ℤ} (harc : IsArc iW tW cW j j' m)
    {s : ℝ} (hs : s ∈ Icc (entryAt tW cW j)
      (entryAt tW cW j + arcLen iW (entryAt tW cW) (exitAt tW cW) j))
    (hW : InWindow iW tW cW (-(1 / 16)) (17 / 16) (iW j) s) :
    (∃ d ∈ Icc (0 : ℝ) (5 / 16), s = entryAt tW cW j + |cW j| * d) ∨
      ∃ d ∈ Icc (0 : ℝ) (5 / 16),
        s = entryAt tW cW j + arcLen iW (entryAt tW cW) (exitAt tW cW) j - |cW j'| * d := by
  have hgap := hg.isGapFamily hσ
  obtain ⟨l, m₁, x, hl, hx0, hx1, hsx⟩ := hW
  have hc : 0 < |cW l| := abs_pos.2 (hg.cW_ne_zero l)
  have harc2 := harc.2
  rcases zone_param_cases hg l hx0 hx1 with hmid | ⟨d, hd, hxd⟩ | ⟨d, hd, hxd⟩
  · -- the open middle part of a window is a gap
    have h := (hg.exitAt_lt_iff l x).mpr hmid
    exact (hgap.not_gap_lt hl m₁ (by linarith [hs.2, h.1]) (by linarith [hs.1, h.2])).elim
  · -- after the entry of the window `l`
    rcases lt_or_ge (entryAt tW cW l + m₁) (entryAt tW cW j) with hlt | hge
    · -- the entry of `j` would lie in the extended window of `l`, after its entry
      exfalso
      set d₀ := (entryAt tW cW j - (entryAt tW cW l + m₁)) / |cW l| with hd₀
      have hd₀pos : 0 < d₀ := div_pos (by linarith) hc
      have hd₀le : d₀ ≤ d := by
        rw [hd₀, div_le_iff₀ hc]
        nlinarith [hs.1, hd.1]
      have hmul : |cW l| * d₀ = entryAt tW cW j - (entryAt tW cW l + m₁) := by
        rw [hd₀, mul_div_cancel₀ _ hc.ne']
      have e1 := hg.entryAt_add_abs_mul l d₀
      have e2 := hg.entryAt_add_abs_mul j 0
      rw [mul_zero, add_zero] at e2
      have hp := zone_param_mem (hg.sign l).2 hd₀pos.le (by linarith [hd.2])
      have hp' := zone_param_mem (hg.sign j).2 le_rfl (by norm_num)
      have heq : tW l + cW l * (1 / 2 + eW l * (1 / 4 + d₀)) + m₁ =
          tW j + cW j * (1 / 2 + eW j * (1 / 4 + 0)) + ((0 : ℤ) : ℝ) := by
        rw [← e1, ← e2, hmul, Int.cast_zero, add_zero]
        ring
      obtain ⟨rfl, hxx⟩ := hg.extWindow_unique hθ hσ hl hp.1.1 hp.1.2 hp'.1.1 hp'.1.2 heq
      rcases (abs_eq zero_le_one).1 (hg.sign l).2 with h | h <;> rw [h] at hxx <;> linarith
    · -- the entry of `l` lies on the arc of `j`: the two windows agree
      obtain ⟨rfl, hm⟩ := hgap.arc_disjoint (u := entryAt tW cW l + m₁) (m := -m₁) hl.symm hge
        (by nlinarith [hs.2, hd.1]) (by push_cast; linarith)
        (by push_cast; linarith [hgap.arcLen_pos l])
      have hm0 : (m₁ : ℝ) = 0 := by exact_mod_cast neg_eq_zero.mp hm
      exact Or.inl ⟨d, hd, by rw [hsx, hxd, hm0, add_zero]⟩
  · -- before the exit of the window `l`
    set ℓ := arcLen iW (entryAt tW cW) (exitAt tW cW) j with hℓ
    rcases lt_trichotomy (exitAt tW cW l + m₁) (entryAt tW cW j + ℓ) with hlt | heq | hgt
    · -- the gap of `l` would meet the inside of the arc
      exact (hgap.not_gap_lt hl m₁ hlt (by nlinarith [hs.1, hd.1, hgap.lt l])).elim
    · -- the exit of `l` is the end of the arc: the window `l` is the window `j'`
      have e1 := hg.exitAt_sub_abs_mul l 0
      have e2 := hg.exitAt_sub_abs_mul j' 0
      rw [mul_zero, sub_zero] at e1 e2
      have hp := zone_param_mem (hg.sign l).2 le_rfl (by norm_num)
      have hp' := zone_param_mem (hg.sign j').2 le_rfl (by norm_num)
      have heq' : tW l + cW l * (1 / 2 - eW l * (1 / 4 + 0)) + m₁ =
          tW j' + cW j' * (1 / 2 - eW j' * (1 / 4 + 0)) + m := by
        rw [← e1, ← e2, heq, harc2]
      obtain ⟨rfl, -⟩ := hg.extWindow_unique hθ hσ (hl.trans harc.1.symm) hp.2.1 hp.2.2 hp'.2.1
        hp'.2.2 heq'
      exact Or.inr ⟨d, hd, by rw [hsx, hxd, ← heq]; ring⟩
    · -- the end of the arc would lie in the extended window of `l`, before its exit
      exfalso
      set d₀ := (exitAt tW cW l + m₁ - (entryAt tW cW j + ℓ)) / |cW l| with hd₀
      have hd₀pos : 0 < d₀ := div_pos (by linarith) hc
      have hd₀le : d₀ ≤ d := by
        rw [hd₀, div_le_iff₀ hc]
        nlinarith [hs.2, hd.1]
      have hmul : |cW l| * d₀ = exitAt tW cW l + m₁ - (entryAt tW cW j + ℓ) := by
        rw [hd₀, mul_div_cancel₀ _ hc.ne']
      have e1 := hg.exitAt_sub_abs_mul l d₀
      have e2 := hg.exitAt_sub_abs_mul j' 0
      rw [mul_zero, sub_zero] at e2
      have hp := zone_param_mem (hg.sign l).2 hd₀pos.le (by linarith [hd.2])
      have hp' := zone_param_mem (hg.sign j').2 le_rfl (by norm_num)
      have heq' : tW l + cW l * (1 / 2 - eW l * (1 / 4 + d₀)) + m₁ =
          tW j' + cW j' * (1 / 2 - eW j' * (1 / 4 + 0)) + m := by
        rw [← e1, ← e2, hmul, ← harc2]
        ring
      obtain ⟨rfl, hxx⟩ := hg.extWindow_unique hθ hσ (hl.trans harc.1.symm) hp.2.1 hp.2.2
        hp'.2.1 hp'.2.2 heq'
      rcases (abs_eq zero_le_one).1 (hg.sign l).2 with h | h <;> rw [h] at hxx <;> linarith

end RelKauffmanCylinder

end Skein
