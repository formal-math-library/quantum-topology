/-
Simple closed curves of the once-punctured torus which cross once: the two curves crossing both.
-/
import Canon.Lemmas.Skein.Punctured.CrossTransverse
import Canon.Lemmas.Skein.Punctured.Push.Window
import Canon.Lemmas.Skein.Punctured.Push.Setup
import Canon.Lemmas.Skein.Punctured.Push.Track
import Canon.Lemmas.Skein.Punctured.Push.Sum
import Canon.Lemmas.Skein.Punctured.Push.Diff

/-!
# The two curves crossing a pair of curves which cross once

Let two simple closed curves of the once-punctured torus cross once.  Near the crossing point
one of them is a graph over the other, and away from it each has a tube.  Inside the tubes run
two closed curves, one following both curves in the same direction and one following the second
curve backwards; each of them crosses both curves once, and they advance by the sum and by the
difference of the advances of the two curves.

## Main results

* `Skein.Punctured.exists_isPLoop_crossOnce`: the two curves crossing a pair of curves which
  cross once.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein.Punctured

/-- Two lifted simple closed curves with exactly one common point modulo the lattice and
independent velocities there have images which cross once. -/
theorem IsCrossing.crossOnce {c c' : ℝ → ℝ × ℝ} {w w' : ℤ × ℤ} (h : IsCrossing c c')
    (hc : IsPLoop c w) (hc' : IsPLoop c' w') : Surface.CrossOnce (pSet ![c]) (pSet ![c']) := by
  obtain ⟨s₀, t₀, h₀, hd, hu⟩ := h
  exact crossOnce_pSet_of_transverse hc hc' h₀ hu hd

/-- In the window and the tubes of two lifted curves which cross once there is, for each
direction `ε = ±1`, a lifted simple closed curve advancing by `w₁ + ε • w₂` whose image crosses
the images of both curves once. -/
theorem IsPushSetup.exists_isPLoop_crossOnce {c₁ c₂ ν₁ ν₂ : ℝ → ℝ × ℝ} {w₁ w₂ : ℤ × ℤ}
    {e : ℝ × ℝ} {f : ℝ → ℝ} {δ ρ : ℝ} (hS : IsPushSetup c₁ c₂ w₁ w₂ e f ν₁ ν₂ δ ρ) {ε : ℤ}
    (hε : ε = 1 ∨ ε = -1) :
    ∃ Γ : ℝ → ℝ × ℝ, IsPLoop Γ (w₁ + ε • w₂) ∧ Surface.CrossOnce (pSet ![Γ]) (pSet ![c₁]) ∧
      Surface.CrossOnce (pSet ![Γ]) (pSet ![c₂]) := by
  obtain ⟨η, S, Y, a, b, d, hT⟩ : ∃ (η : ℝ) (S Y : ℝ → ℝ) (a b d : ℝ),
      IsTrack f δ ρ η (ε : ℝ) S Y a b d := by
    rcases hε with rfl | rfl
    · simpa using exists_isTrack_one hS.contDiff_f hS.δ_pos hS.δ_lt hS.ρ_pos hS.zero hS.neg hS.pos
    · simpa using
        exists_isTrack_neg_one hS.contDiff_f hS.δ_pos hS.δ_lt hS.ρ_pos hS.zero hS.neg hS.pos
  obtain ⟨Γ, hΓ, h1, h2⟩ := hS.exists_isPLoop_of_isTrack hε hT
  exact ⟨Γ, hΓ, h1.crossOnce hΓ hS.loop₁, h2.crossOnce hΓ hS.loop₂⟩

/-- **The two curves crossing a pair of curves which cross once.**  If two simple closed curves
of the punctured torus cross once, there are simple closed curves advancing by the sum and by
the difference of their advances which cross each of them once. -/
theorem exists_isPLoop_crossOnce {c₁ c₂ : ℝ → ℝ × ℝ} {w₁ w₂ : ℤ × ℤ}
    (hc₁ : IsPLoop c₁ w₁) (hc₂ : IsPLoop c₂ w₂)
    (h : Surface.CrossOnce (pSet ![c₁]) (pSet ![c₂])) :
    ∃ c₃ c₄ : ℝ → ℝ × ℝ, IsPLoop c₃ (w₁ + w₂) ∧ IsPLoop c₄ (w₁ - w₂) ∧
      Surface.CrossOnce (pSet ![c₃]) (pSet ![c₁]) ∧ Surface.CrossOnce (pSet ![c₃]) (pSet ![c₂]) ∧
      Surface.CrossOnce (pSet ![c₄]) (pSet ![c₁]) ∧
      Surface.CrossOnce (pSet ![c₄]) (pSet ![c₂]) := by
  obtain ⟨d₁, d₂, σ, e, f, δ₀, hσ, hd₁, hd₂, e₁, e₂, hW⟩ := exists_isWindow hc₁ hc₂ h
  obtain ⟨ν₁, ν₂, δ, ρ, hS⟩ := exists_isPushSetup_of_isWindow hd₁ hd₂ hW
  obtain ⟨Γ, hΓ, hΓ1, hΓ2⟩ := hS.exists_isPLoop_crossOnce (ε := 1) (Or.inl rfl)
  obtain ⟨Γ', hΓ', hΓ'1, hΓ'2⟩ := hS.exists_isPLoop_crossOnce (ε := -1) (Or.inr rfl)
  rw [e₁] at hΓ1 hΓ'1
  rw [e₂] at hΓ2 hΓ'2
  rw [one_smul] at hΓ
  rw [neg_one_smul, ← sub_eq_add_neg] at hΓ'
  rcases hσ with rfl | rfl
  · rw [one_smul] at hΓ hΓ'
    exact ⟨Γ, Γ', hΓ, hΓ', hΓ1, hΓ2, hΓ'1, hΓ'2⟩
  · rw [neg_one_smul] at hΓ hΓ'
    rw [← sub_eq_add_neg] at hΓ
    rw [sub_neg_eq_add] at hΓ'
    exact ⟨Γ', Γ, hΓ', hΓ, hΓ'1, hΓ'2, hΓ1, hΓ2⟩

end Skein.Punctured
