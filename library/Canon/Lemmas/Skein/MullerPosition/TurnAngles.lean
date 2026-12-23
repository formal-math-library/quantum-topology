/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.MullerPosition.TurnBand

/-!
# Full turns in windows of the parameters

An angle making one full turn in the window `[s₀ - 2 ℓ, s₀ + 2 ℓ]` of a core and none outside,
and sums of them, one for each of the prescribed turns of every core.

## Main definitions and results

* `Skein.KRel.rampTurn`: the model angle, from `0` to `2 π` on `[-2, 2]`.
* `Skein.KRel.windowTurn k s₀ ℓ`: one turn about the parameter `s₀` of the core `k`.
* `Skein.KRel.TurnIndex N`: one index for each turn of the system `N`.
* `Skein.KRel.windowTurns N σ ℓ`: the angles with the turns in the windows about `σ i`.
* `Skein.KRel.isTurn_windowTurns`, `Skein.KRel.windowTurns_mem_window`,
  `Skein.KRel.windowTurns_off_windows`.
-/

open scoped Manifold ContDiff Topology
open Set Function Real

noncomputable section

namespace Skein.KRel

/-- An angle which grows from `0` to `2 π` on `[-2, 2]`. -/
def rampTurn (x : ℝ) : ℝ :=
  2 * π * smoothTransition ((x + 2) / 4)

theorem contDiff_rampTurn : ContDiff ℝ ∞ rampTurn :=
  contDiff_const.mul (smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const 4))

theorem rampTurn_of_le {x : ℝ} (hx : x ≤ -2) : rampTurn x = 0 := by
  rw [rampTurn, smoothTransition.zero_of_nonpos (by linarith), mul_zero]

theorem rampTurn_of_ge {x : ℝ} (hx : 2 ≤ x) : rampTurn x = 2 * π := by
  rw [rampTurn, smoothTransition.one_of_one_le (by linarith), mul_one]

variable {n m : ℕ}

/-- One full turn about the parameter `s₀` of the core `k`, within `2 ℓ`; along a closed core
the angle grows by `2 π` over every period. -/
def windowTurn (k : Fin n ⊕ Fin m) (s₀ ℓ : ℝ) (s : ℝ) : ℝ :=
  Sum.elim (fun _ => rampTurn ((s - round (s - s₀) - s₀) / ℓ) + 2 * π * round (s - s₀))
    (fun _ => rampTurn ((s - s₀) / ℓ)) k

variable {k : Fin n ⊕ Fin m} {s₀ ℓ : ℝ}

/-- Near a period's translate of the window the turn of a closed core is the translated one. -/
theorem windowTurn_loop_eq (hℓ : 0 < ℓ) (hℓ4 : 4 * ℓ < 1) (i : Fin n) {s : ℝ} {z : ℤ}
    (hs : |s - z - s₀| < 1 - 2 * ℓ) :
    windowTurn (Sum.inl i : Fin n ⊕ Fin m) s₀ ℓ s =
      rampTurn ((s - z - s₀) / ℓ) + 2 * π * z := by
  show rampTurn ((s - round (s - s₀) - s₀) / ℓ) + 2 * π * round (s - s₀) = _
  have hk := abs_sub_round (s - s₀)
  generalize round (s - s₀) = k' at hk ⊢
  have hlt : |(k' : ℝ) - z| < 2 := by
    rw [abs_lt] at hs ⊢
    rw [abs_le] at hk
    constructor <;> linarith
  have hz : |k' - z| < 2 := by exact_mod_cast hlt
  rw [abs_lt] at hz hs
  rw [abs_le] at hk
  rcases (by omega : k' = z ∨ k' = z + 1 ∨ k' = z - 1) with h | h | h
  · rw [h]
  · subst h
    push_cast at hk ⊢
    rw [rampTurn_of_le, rampTurn_of_ge]
    · ring
    · rw [le_div_iff₀ hℓ]; linarith
    · rw [div_le_iff₀ hℓ]; linarith
  · subst h
    push_cast at hk ⊢
    rw [rampTurn_of_ge, rampTurn_of_le]
    · ring
    · rw [div_le_iff₀ hℓ]; linarith
    · rw [le_div_iff₀ hℓ]; linarith

/-- One turn is smooth. -/
theorem contDiff_windowTurn (hℓ : 0 < ℓ) (hℓ4 : 4 * ℓ < 1) (k : Fin n ⊕ Fin m) :
    ContDiff ℝ ∞ (windowTurn k s₀ ℓ) := by
  have hsm : ∀ z : ℤ, ContDiff ℝ ∞ fun s : ℝ => rampTurn ((s - z - s₀) / ℓ) + 2 * π * z :=
    fun z => (contDiff_rampTurn.comp
      (((contDiff_id.sub contDiff_const).sub contDiff_const).div_const ℓ)).add contDiff_const
  cases k with
  | inr j => exact contDiff_rampTurn.comp ((contDiff_id.sub contDiff_const).div_const ℓ)
  | inl i =>
    refine contDiff_iff_contDiffAt.2 fun s => ?_
    refine (hsm (round (s - s₀))).contDiffAt.congr_of_eventuallyEq ?_
    have hO : IsOpen {r : ℝ | |r - round (s - s₀) - s₀| < 1 - 2 * ℓ} :=
      isOpen_lt (by fun_prop) continuous_const
    have hmem : s ∈ {r : ℝ | |r - round (s - s₀) - s₀| < 1 - 2 * ℓ} := by
      have h := abs_sub_round (s - s₀)
      rw [show s - s₀ - round (s - s₀) = s - round (s - s₀) - s₀ by ring] at h
      show |s - round (s - s₀) - s₀| < 1 - 2 * ℓ
      linarith
    filter_upwards [hO.mem_nhds hmem] with r hr
    exact windowTurn_loop_eq hℓ hℓ4 i hr

/-- Over a period of a closed core one turn is made. -/
theorem windowTurn_add_one (i : Fin n) (s : ℝ) :
    windowTurn (Sum.inl i : Fin n ⊕ Fin m) s₀ ℓ (s + 1) =
      windowTurn (Sum.inl i : Fin n ⊕ Fin m) s₀ ℓ s + 2 * π := by
  simp only [windowTurn, Sum.elim_inl]
  rw [show s + 1 - s₀ = s - s₀ + 1 by ring, round_add_one]
  push_cast
  rw [show s + 1 - ((round (s - s₀) : ℝ) + 1) = s - round (s - s₀) by ring]
  ring

/-- In the window the turn is the model angle. -/
theorem windowTurn_mem_window (hℓ : 0 < ℓ) (hℓ8 : 8 * ℓ < 1) (k : Fin n ⊕ Fin m) {x : ℝ}
    (hx : x ∈ Icc (-4 : ℝ) 4) : windowTurn k s₀ ℓ (s₀ + ℓ * x) = rampTurn x := by
  cases k with
  | inr j => simp [windowTurn, hℓ.ne']
  | inl i =>
    rw [windowTurn_loop_eq hℓ (by linarith) i (z := 0)]
    · simp [hℓ.ne']
    · rw [Int.cast_zero, sub_zero, add_sub_cancel_left, abs_lt]
      constructor <;> nlinarith [mul_le_mul_of_nonneg_left hx.1 hℓ.le,
        mul_le_mul_of_nonneg_left hx.2 hℓ.le]

/-- Off the window and its translates the turn is a multiple of a full one. -/
theorem windowTurn_off_window (hℓ : 0 < ℓ) (k : Fin n ⊕ Fin m) {s : ℝ}
    (hs : ∀ s' ∈ Icc (s₀ - 2 * ℓ) (s₀ + 2 * ℓ), ¬SameParam k k s s') :
    ∃ z : ℤ, windowTurn k s₀ ℓ s = z * (2 * π) := by
  have key : ∀ r : ℝ, r ∉ Icc (s₀ - 2 * ℓ) (s₀ + 2 * ℓ) →
      ∃ z : ℤ, rampTurn ((r - s₀) / ℓ) = z * (2 * π) := fun r hr => by
    rcases not_and_or.1 hr with h | h
    · exact ⟨0, by rw [rampTurn_of_le (by rw [div_le_iff₀ hℓ]; linarith [not_le.1 h])]; simp⟩
    · exact ⟨1, by rw [rampTurn_of_ge (by rw [le_div_iff₀ hℓ]; linarith [not_le.1 h])]; simp⟩
  cases k with
  | inr j => exact key s fun h => hs s h ⟨rfl, Or.inl rfl⟩
  | inl i =>
    obtain ⟨z, hz⟩ := key (s - round (s - s₀)) fun h =>
      hs _ h ⟨rfl, Or.inr ⟨rfl, -round (s - s₀), by push_cast; ring⟩⟩
    refine ⟨z + round (s - s₀), ?_⟩
    simp only [windowTurn, Sum.elim_inl, hz]
    push_cast
    ring

/-- One index for each turn of a system of numbers of turns. -/
abbrev TurnIndex (N : Fin n ⊕ Fin m → ℤ) : Type :=
  Σ k, Fin (N k).natAbs

/-- The angles which make, along every core, its turns in the windows about `σ i` of scales
`ℓ i`. -/
def windowTurns (N : Fin n ⊕ Fin m → ℤ) (σ ℓ : TurnIndex N → ℝ) (k : Fin n ⊕ Fin m) (s : ℝ) :
    ℝ :=
  (N k).sign * ∑ l, windowTurn k (σ ⟨k, l⟩) (ℓ ⟨k, l⟩) s

variable {N : Fin n ⊕ Fin m → ℤ} {σ ℓs : TurnIndex N → ℝ}

/-- Turns in windows away from the ends are turns in the middle. -/
theorem isTurn_windowTurns (hℓ : ∀ i, 0 < ℓs i) {δ : ℝ} (hδ : δ ≤ 1 / 8)
    (hσ : ∀ i, 1 / 4 ≤ σ i - 2 * ℓs i ∧ σ i + 2 * ℓs i ≤ 3 / 4) :
    IsTurn δ (windowTurns N σ ℓs) N where
  contDiff k := contDiff_const.mul (ContDiff.sum fun l _ => contDiff_windowTurn (hℓ _)
    (by have := hσ ⟨k, l⟩; linarith [hℓ ⟨k, l⟩]) k)
  periodic i s := by
    simp only [windowTurns, windowTurn_add_one, Finset.sum_add_distrib, mul_add,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h : ((N (Sum.inl i)).sign : ℝ) * ((N (Sum.inl i)).natAbs : ℝ) = N (Sum.inl i) := by
      rw [← Int.cast_natCast, ← Int.cast_mul, Int.sign_mul_natAbs]
    rw [← mul_assoc ((N (Sum.inl i)).sign : ℝ), h]
  left j s hs := by
    rw [windowTurns, Finset.sum_eq_zero, mul_zero]
    intro l _
    simp only [windowTurn, Sum.elim_inr]
    refine rampTurn_of_le ?_
    rw [div_le_iff₀ (hℓ _)]
    linarith [(hσ ⟨Sum.inr j, l⟩).1]
  right j s hs := by
    have h : ∀ l, windowTurn (Sum.inr j : Fin n ⊕ Fin m) (σ ⟨Sum.inr j, l⟩)
        (ℓs ⟨Sum.inr j, l⟩) s = 2 * π := fun l => by
      simp only [windowTurn, Sum.elim_inr]
      refine rampTurn_of_ge ?_
      rw [le_div_iff₀ (hℓ _)]
      linarith [(hσ ⟨Sum.inr j, l⟩).2]
    simp only [windowTurns, h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h' : ((N (Sum.inr j)).sign : ℝ) * ((N (Sum.inr j)).natAbs : ℝ) = N (Sum.inr j) := by
      rw [← Int.cast_natCast, ← Int.cast_mul, Int.sign_mul_natAbs]
    rw [← mul_assoc, h']

/-- Off all windows the transversal of these angles is vertical. -/
theorem windowTurns_off_windows (hℓ : ∀ i, 0 < ℓs i) {k : Fin n ⊕ Fin m} {s : ℝ}
    (hs : ∀ l, ∀ s' ∈ Icc (σ ⟨k, l⟩ - 2 * ℓs ⟨k, l⟩) (σ ⟨k, l⟩ + 2 * ℓs ⟨k, l⟩),
      ¬SameParam k k s s') :
    sin (windowTurns N σ ℓs k s) = 0 ∧ cos (windowTurns N σ ℓs k s) = 1 := by
  choose z hz using fun l => windowTurn_off_window (hℓ ⟨k, l⟩) k (hs l)
  obtain ⟨Z, h⟩ : ∃ Z : ℤ, windowTurns N σ ℓs k s = 0 + (Z : ℝ) * (2 * π) := by
    refine ⟨(N k).sign * ∑ l, z l, ?_⟩
    simp only [windowTurns, hz, ← Finset.sum_mul]
    push_cast
    ring
  rw [h, sin_add_int_mul_two_pi, cos_add_int_mul_two_pi]
  exact ⟨sin_zero, cos_zero⟩

/-- In a window away from the others the transversal of these angles makes the model turn in
the sense of the turns of the core. -/
theorem windowTurns_mem_window (hℓ : ∀ i, 0 < ℓs i) (hℓ8 : ∀ i, 8 * ℓs i < 1)
    (i : TurnIndex N) {x : ℝ} (hx : x ∈ Icc (-4 : ℝ) 4)
    (hs : ∀ l, l ≠ i.2 → ∀ s' ∈ Icc (σ ⟨i.1, l⟩ - 2 * ℓs ⟨i.1, l⟩)
      (σ ⟨i.1, l⟩ + 2 * ℓs ⟨i.1, l⟩), ¬SameParam i.1 i.1 (σ i + ℓs i * x) s') :
    sin (windowTurns N σ ℓs i.1 (σ i + ℓs i * x)) = (N i.1).sign * sin (rampTurn x) ∧
      cos (windowTurns N σ ℓs i.1 (σ i + ℓs i * x)) = cos (rampTurn x) := by
  obtain ⟨k, l₀⟩ := i
  have hz : ∀ l, ∃ z : ℤ, windowTurn k (σ ⟨k, l⟩) (ℓs ⟨k, l⟩) (σ ⟨k, l₀⟩ + ℓs ⟨k, l₀⟩ * x) =
      (if l = l₀ then rampTurn x else 0) + z * (2 * π) := by
    intro l
    by_cases h : l = l₀
    · subst h
      refine ⟨0, ?_⟩
      rw [if_pos rfl, windowTurn_mem_window (hℓ _) (hℓ8 _) k hx]
      simp
    · obtain ⟨z, hz⟩ := windowTurn_off_window (hℓ ⟨k, l⟩) k (hs l h)
      exact ⟨z, by rw [if_neg h, hz, zero_add]⟩
  choose z hz using hz
  have h : windowTurns N σ ℓs k (σ ⟨k, l₀⟩ + ℓs ⟨k, l₀⟩ * x) =
      ((N k).sign : ℝ) * rampTurn x + (((N k).sign * ∑ l, z l : ℤ) : ℝ) * (2 * π) := by
    simp only [windowTurns, hz, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
      if_true, ← Finset.sum_mul]
    push_cast
    ring
  have hN : (N k).sign = 1 ∨ (N k).sign = -1 := by
    have h0 : N k ≠ 0 := fun h0 => by
      have h2 := l₀.isLt
      simp [h0] at h2
    rcases lt_or_gt_of_ne h0 with h1 | h1
    · exact Or.inr (Int.sign_eq_neg_one_of_neg h1)
    · exact Or.inl (Int.sign_eq_one_of_pos h1)
  show sin (windowTurns N σ ℓs k _) = _ ∧ cos (windowTurns N σ ℓs k _) = _
  rw [h, sin_add_int_mul_two_pi, cos_add_int_mul_two_pi]
  rcases hN with h1 | h1 <;> simp [h1]

end Skein.KRel
