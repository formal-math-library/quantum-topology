/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.NormalSurfaces.Pattern.Points
import Canon.Lemmas.Topology.TriangleCrossingSide
import Mathlib.Tactic.LinearCombination

/-!
# Paths between crossing chords of a face meet

The numbers round the rim of a triangle are places on its boundary.  Two paths of the triangle
that join the ends of two crossing chords have a common point.

* `NormalSurfaces.Haken.rimWeights`: the weights of the place with a given number.
* `NormalSurfaces.Haken.exists_eq_of_not_sameSide`: paths of crossing chords meet.

This file contains lemmas and auxiliary definitions only.
-/

open Set
open scoped unitInterval

namespace NormalSurfaces.Haken

/-- The weights of the place with the number `k` on the rim of a triangle of order `M`. -/
def rimWeights (M k : ℕ) : Fin 3 → ℝ :=
  if k ≤ M then ![(M : ℝ) - k, k, 0]
  else if k ≤ 2 * M then ![0, 2 * (M : ℝ) - k, (k : ℝ) - M]
  else ![(k : ℝ) - 2 * M, 0, 3 * (M : ℝ) - k]

/-- The weights of a triple are those of its number. -/
theorem rimWeights_rimNumber {M : ℕ} {u : Fin 3 → ℕ} (hs : u 0 + u 1 + u 2 = M)
    (hz : u 0 = 0 ∨ u 1 = 0 ∨ u 2 = 0) (i : Fin 3) :
    rimWeights M (Point.rimNumber M u) i = u i := by
  have hs' : (u 0 : ℝ) + u 1 + u 2 = M := by exact_mod_cast hs
  unfold Point.rimNumber rimWeights
  split_ifs
  all_goals first
    | omega
    | (have : u 2 = 0 := by omega
       fin_cases i <;> simp_all; linarith)
    | (have : u 0 = 0 := by omega
       fin_cases i <;> simp_all; linarith)
    | (have : u 1 = 0 := by omega
       fin_cases i <;> simp_all; linarith)

/-- Three increasing numbers not on one side turn positively. -/
theorem det_rimWeights_pos {M a b c : ℕ} (hab : a < b) (hbc : b < c) (hc : c < 3 * M)
    (hside : ¬ (c ≤ M ∨ (M ≤ a ∧ c ≤ 2 * M) ∨ 2 * M ≤ a ∨ (a = 0 ∧ 2 * M ≤ b))) :
    0 < (Matrix.of ![rimWeights M a, rimWeights M b, rimWeights M c]).det := by
  simp only [not_or, not_and, not_le] at hside
  obtain ⟨hs0, hs1, hs2, hs3⟩ := hside
  rw [Matrix.det_fin_three]
  simp only [rimWeights, Matrix.of_apply]
  have hab' : (a : ℝ) < b := by exact_mod_cast hab
  have hbc' : (b : ℝ) < c := by exact_mod_cast hbc
  have hc' : (c : ℝ) < 3 * M := by exact_mod_cast hc
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hM : (0 : ℝ) < M := by
    have : 0 < M := by omega
    exact_mod_cast this
  split_ifs
  all_goals try omega
  all_goals
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
  · have : (M : ℝ) < c := by exact_mod_cast hs0
    linear_combination mul_pos hM (mul_pos (sub_pos.2 hab') (sub_pos.2 this))
  · linear_combination mul_pos hM (mul_pos (sub_pos.2 hab') (sub_pos.2 hc'))
  · have : (a : ℝ) < M := by exact_mod_cast (show a < M by omega)
    linear_combination mul_pos hM (mul_pos (sub_pos.2 this) (sub_pos.2 hbc'))
  · have h1 : (M : ℝ) < b := by exact_mod_cast (show M < b by omega)
    have h2 : (2 : ℝ) * M < c := by exact_mod_cast (show 2 * M < c by omega)
    have h3 : (a : ℝ) ≤ M := by exact_mod_cast (show a ≤ M by omega)
    have h4 : (b : ℝ) ≤ 2 * M := by exact_mod_cast (show b ≤ 2 * M by omega)
    have e : 0 < ((M : ℝ) - a) * (2 * M - b) * (3 * M - c) + a * (b - M) * (c - 2 * M) := by
      rcases Nat.eq_zero_or_pos a with h0 | h0
      · subst h0
        have : (b : ℝ) < 2 * M := by exact_mod_cast (hs3 rfl)
        have : (0 : ℝ) < (M : ℝ) * (2 * M - b) * (3 * M - c) :=
          mul_pos (mul_pos hM (by linarith)) (by linarith)
        simpa using this
      · refine add_pos_of_nonneg_of_pos (mul_nonneg (mul_nonneg ?_ ?_) ?_)
          (mul_pos (mul_pos (by exact_mod_cast h0) ?_) ?_) <;> linarith
    linear_combination e
  · have : (0 : ℝ) < a := by
      have : 0 < a := by
        rcases Nat.eq_zero_or_pos a with h0 | h0
        · have := hs3 h0
          omega
        · exact h0
      exact_mod_cast this
    linear_combination mul_pos hM (mul_pos this (sub_pos.2 hbc'))
  · have : (2 : ℝ) * M < c := by exact_mod_cast (show 2 * M < c by omega)
    linear_combination mul_pos hM (mul_pos (sub_pos.2 hab') (sub_pos.2 this))
  · have : (a : ℝ) < 2 * M := by exact_mod_cast hs2
    linear_combination mul_pos hM (mul_pos (sub_pos.2 this) (sub_pos.2 hbc'))

/-- The three sides of the rim, by the numbers on them. -/
theorem rimWeights_eq_zero_iff {M k : ℕ} (hk : k < 3 * M) :
    (rimWeights M k 2 = 0 ↔ k ≤ M) ∧ (rimWeights M k 0 = 0 ↔ M ≤ k ∧ k ≤ 2 * M) ∧
      (rimWeights M k 1 = 0 ↔ 2 * M ≤ k ∨ k = 0) := by
  have h3 : (k : ℝ) < 3 * M := by exact_mod_cast hk
  unfold rimWeights
  split_ifs with h1 h2 <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, true_iff, sub_eq_zero,
    Nat.cast_eq_zero]
  · refine ⟨h1, ⟨fun e => ?_, fun e => ?_⟩, ⟨fun e => Or.inr e, fun e => by omega⟩⟩
    · have : M = k := by exact_mod_cast e
      omega
    · exact_mod_cast (show M = k by omega)
  · refine ⟨⟨fun e => ?_, fun e => absurd e h1⟩, ⟨by omega, h2⟩, ⟨fun e => ?_, fun e => ?_⟩⟩
    · have : k = M := by exact_mod_cast e
      omega
    · have : 2 * M = k := by exact_mod_cast e
      omega
    · exact_mod_cast (show 2 * M = k by omega)
  · refine ⟨⟨fun e => ?_, fun e => absurd e h1⟩, ⟨fun e => ?_, fun e => absurd e.2 h2⟩,
      Or.inl (by omega)⟩
    · linarith
    · have : k = 2 * M := by exact_mod_cast e
      omega

/-- The position along each side. -/
theorem rimWeights_of_side {M k : ℕ} :
    (k ≤ M → rimWeights M k 1 = (k : ℝ)) ∧ (M ≤ k → k ≤ 2 * M → rimWeights M k 2 = (k : ℝ) - M) ∧
      (2 * M ≤ k → rimWeights M k 0 = (k : ℝ) - 2 * M) ∧ rimWeights M 0 0 = (M : ℝ) := by
  refine ⟨fun h => ?_, fun h h' => ?_, fun h => ?_, ?_⟩ <;> unfold rimWeights <;>
    split_ifs <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, CharP.cast_eq_zero, sub_zero]
  all_goals first
    | omega
    | (have : M = 0 ∧ k = 0 := by omega
       simp [this.1, this.2])
    | (have : k = M := by omega
       simp [this])
    | (have : k = 2 * M := by omega
       simp [this])

/-- A point of the rim has a coordinate that vanishes. -/
private theorem exists_rimWeights_smul_eq_zero {M k : ℕ} (hk : k < 3 * M) :
    ∃ i, ((M : ℝ)⁻¹ • rimWeights M k) i = 0 := by
  obtain ⟨h2, h0, h1⟩ := rimWeights_eq_zero_iff hk
  rcases le_or_gt k M with e | e
  · exact ⟨2, by simp [h2.2 e]⟩
  rcases le_or_gt k (2 * M) with e' | e'
  · exact ⟨0, by simp [h0.2 ⟨e.le, e'⟩]⟩
  · exact ⟨1, by simp [h1.2 (Or.inl e'.le)]⟩

/-- Paths of crossing chords meet, one chord along a side. -/
private theorem exists_eq_of_between_side {M p q r s : ℕ} (hpq : q < 3 * M) (hr : p < r ∧ r < q)
    (hs : s < p ∨ q < s) (hs' : s < 3 * M)
    (hside : q ≤ M ∨ (M ≤ p ∧ q ≤ 2 * M) ∨ 2 * M ≤ p)
    {γ δ : ℝ → Fin 3 → ℝ}
    (hγ : ContinuousOn γ (Icc 0 1)) (hδ : ContinuousOn δ (Icc 0 1))
    (hγm : MapsTo γ (Icc 0 1) (stdSimplex ℝ (Fin 3)))
    (hδm : MapsTo δ (Icc 0 1) (stdSimplex ℝ (Fin 3)))
    (ea : γ 0 = (M : ℝ)⁻¹ • rimWeights M p) (eb : γ 1 = (M : ℝ)⁻¹ • rimWeights M q)
    (ec : δ 0 = (M : ℝ)⁻¹ • rimWeights M r) (ed : δ 1 = (M : ℝ)⁻¹ • rimWeights M s) :
    ∃ a ∈ Icc (0 : ℝ) 1, ∃ b ∈ Icc (0 : ℝ) 1, γ a = δ b := by
  obtain ⟨hpr, hrq⟩ := hr
  have hp : p < 3 * M := by omega
  have hr3 : r < 3 * M := by omega
  have hM : (0 : ℝ) < (M : ℝ)⁻¹ := inv_pos.2 (by exact_mod_cast (show 0 < M by omega))
  obtain ⟨p2, p0, p1⟩ := rimWeights_eq_zero_iff hp
  obtain ⟨q2, q0, q1⟩ := rimWeights_eq_zero_iff hpq
  obtain ⟨r2, r0, r1⟩ := rimWeights_eq_zero_iff hr3
  obtain ⟨s2, s0, s1⟩ := rimWeights_eq_zero_iff hs'
  have hpR : (p : ℝ) < r := by exact_mod_cast hpr
  have hqR : (r : ℝ) < q := by exact_mod_cast hrq
  rcases hside with h | ⟨h, h'⟩ | h
  · have v := fun (k : ℕ) (hk : k ≤ M) => (rimWeights_of_side (M := M) (k := k)).1 hk
    refine stdSimplex.exists_eq_of_interlaced_side (k := 0) hγ hδ hγm hδm ?_ ?_ ?_ ?_ ?_
      (ed ▸ exists_rimWeights_smul_eq_zero hs') ?_
    all_goals simp only [ea, eb, ec, ed, zero_add, Pi.smul_apply, smul_eq_mul, mul_eq_zero,
      hM.ne', false_or]
    · exact p2.2 (by omega)
    · exact q2.2 h
    · exact r2.2 (by omega)
    · rw [v p (by omega), v r (by omega), v q h]
      exact min_lt_of_left_lt (mul_lt_mul_of_pos_left hpR hM)
    · rw [v p (by omega), v r (by omega), v q h]
      exact lt_max_of_lt_right (mul_lt_mul_of_pos_left hqR hM)
    · intro e
      rw [v p (by omega), v s (s2.1 e), v q h]
      rcases hs with hs | hs
      · refine Or.inl (le_min ?_ ?_) <;> (gcongr <;> omega)
      · refine Or.inr (max_le ?_ ?_) <;> (gcongr <;> omega)
  · have v := fun (k : ℕ) (hk : M ≤ k) (hk' : k ≤ 2 * M) =>
      (rimWeights_of_side (M := M) (k := k)).2.1 hk hk'
    refine stdSimplex.exists_eq_of_interlaced_side (k := 1) hγ hδ hγm hδm ?_ ?_ ?_ ?_ ?_
      (ed ▸ exists_rimWeights_smul_eq_zero hs') ?_
    all_goals simp only [ea, eb, ec, ed, show (1 : Fin 3) + 1 = 2 from rfl,
      show (1 : Fin 3) + 2 = 0 from rfl, Pi.smul_apply, smul_eq_mul, mul_eq_zero,
      hM.ne', false_or]
    · exact p0.2 ⟨h, by omega⟩
    · exact q0.2 ⟨by omega, h'⟩
    · exact r0.2 ⟨by omega, by omega⟩
    · rw [v p h (by omega), v r (by omega) (by omega), v q (by omega) h']
      exact min_lt_of_left_lt (mul_lt_mul_of_pos_left (by linarith) hM)
    · rw [v p h (by omega), v r (by omega) (by omega), v q (by omega) h']
      exact lt_max_of_lt_right (mul_lt_mul_of_pos_left (by linarith) hM)
    · intro e
      rw [v p h (by omega), v s (s0.1 e).1 (s0.1 e).2, v q (by omega) h']
      rcases hs with hs | hs
      · refine Or.inl (le_min ?_ ?_) <;> (gcongr <;> omega)
      · refine Or.inr (max_le ?_ ?_) <;> (gcongr <;> omega)
  · have v := fun (k : ℕ) (hk : 2 * M ≤ k) => (rimWeights_of_side (M := M) (k := k)).2.2.1 hk
    refine stdSimplex.exists_eq_of_interlaced_side (k := 2) hγ hδ hγm hδm ?_ ?_ ?_ ?_ ?_
      (ed ▸ exists_rimWeights_smul_eq_zero hs') ?_
    all_goals simp only [ea, eb, ec, ed, show (2 : Fin 3) + 1 = 0 from rfl,
      show (2 : Fin 3) + 2 = 1 from rfl, Pi.smul_apply, smul_eq_mul, mul_eq_zero,
      hM.ne', false_or]
    · exact p1.2 (Or.inl h)
    · exact q1.2 (Or.inl (by omega))
    · exact r1.2 (Or.inl (by omega))
    · rw [v p h, v r (by omega), v q (by omega)]
      exact min_lt_of_left_lt (mul_lt_mul_of_pos_left (by linarith) hM)
    · rw [v p h, v r (by omega), v q (by omega)]
      exact lt_max_of_lt_right (mul_lt_mul_of_pos_left (by linarith) hM)
    · intro e
      rcases s1.1 e with e | rfl
      · rw [v p h, v s e, v q (by omega)]
        rcases hs with hs | hs
        · refine Or.inl (le_min ?_ ?_) <;> (gcongr <;> omega)
        · refine Or.inr (max_le ?_ ?_) <;> (gcongr <;> omega)
      · rw [v p h, (rimWeights_of_side (M := M) (k := 0)).2.2.2, v q (by omega)]
        have : (q : ℝ) < 3 * M := by exact_mod_cast hpq
        exact Or.inr (max_le (mul_le_mul_of_nonneg_left (by linarith) hM.le)
          (mul_le_mul_of_nonneg_left (by linarith) hM.le))

/-- Paths of crossing chords meet, one chord from the first corner to the last side. -/
private theorem exists_eq_of_between_wrap {M q r s : ℕ} (hpq : q < 3 * M) (hr : 0 < r ∧ r < q)
    (hq : 2 * M ≤ q) (hs : q < s) (hs' : s < 3 * M) {γ δ : ℝ → Fin 3 → ℝ}
    (hγ : ContinuousOn γ (Icc 0 1)) (hδ : ContinuousOn δ (Icc 0 1))
    (hγm : MapsTo γ (Icc 0 1) (stdSimplex ℝ (Fin 3)))
    (hδm : MapsTo δ (Icc 0 1) (stdSimplex ℝ (Fin 3)))
    (ea : γ 0 = (M : ℝ)⁻¹ • rimWeights M 0) (eb : γ 1 = (M : ℝ)⁻¹ • rimWeights M q)
    (ec : δ 0 = (M : ℝ)⁻¹ • rimWeights M r) (ed : δ 1 = (M : ℝ)⁻¹ • rimWeights M s) :
    ∃ a ∈ Icc (0 : ℝ) 1, ∃ b ∈ Icc (0 : ℝ) 1, γ a = δ b := by
  obtain ⟨hpr, hrq⟩ := hr
  have hr3 : r < 3 * M := by omega
  have hM : (0 : ℝ) < (M : ℝ)⁻¹ := inv_pos.2 (by exact_mod_cast (show 0 < M by omega))
  obtain ⟨-, -, p1⟩ := rimWeights_eq_zero_iff (show 0 < 3 * M by omega)
  obtain ⟨-, -, q1⟩ := rimWeights_eq_zero_iff hpq
  obtain ⟨-, -, r1⟩ := rimWeights_eq_zero_iff hr3
  obtain ⟨-, -, s1⟩ := rimWeights_eq_zero_iff hs'
  have hqR : (r : ℝ) < q := by exact_mod_cast hrq
  have hsq : (q : ℝ) < s := by exact_mod_cast hs
  have hs3 : (s : ℝ) < 3 * M := by exact_mod_cast hs'
  have v := fun (k : ℕ) (hk : 2 * M ≤ k) => (rimWeights_of_side (M := M) (k := k)).2.2.1 hk
  have v0 : rimWeights M 0 0 = (M : ℝ) := (rimWeights_of_side (M := M) (k := 0)).2.2.2
  obtain ⟨a, ha, b, hb, e⟩ := stdSimplex.exists_eq_of_interlaced_side (k := 2)
    (δ := fun t => δ (1 - t)) hγ (hδ.comp (by fun_prop) fun t ht => by
      constructor <;> linarith [ht.1, ht.2]) hγm
    (fun t ht => hδm (by constructor <;> linarith [ht.1, ht.2]))
    (by simp [ea, p1]) (by simp [eb, q1.2 (Or.inl hq)])
    (by simp [ed, s1.2 (Or.inl (by omega))])
    (by
      simp [ea, eb, ed, v0, v q hq, v s (by omega)]
      right
      exact mul_lt_mul_of_pos_left (by linarith) hM)
    (by
      simp [ea, eb, ed, v0, v q hq, v s (by omega)]
      left
      exact mul_lt_mul_of_pos_left (by linarith) hM)
    (by simpa [ec] using exists_rimWeights_smul_eq_zero hr3)
    (by
      intro e
      have e' : rimWeights M r 1 = 0 := by simpa [ec, hM.ne'] using e
      have hr' : 2 * M ≤ r := by have := r1.1 e'; omega
      simp [ea, eb, ec, v0, v q hq, v r hr']
      refine Or.inl ⟨mul_le_mul_of_nonneg_left ?_ hM.le, mul_le_mul_of_nonneg_left ?_ hM.le⟩
      · linarith
      · linarith)
  exact ⟨a, ha, 1 - b, by constructor <;> linarith [hb.1, hb.2], e⟩

/-- Paths of crossing chords meet, one chord in standard position. -/
private theorem exists_eq_of_between {M p q r s : ℕ} (hpq : q < 3 * M) (hr : p < r ∧ r < q)
    (hs : s < p ∨ q < s) (hs' : s < 3 * M) {γ δ : ℝ → Fin 3 → ℝ}
    (hγ : ContinuousOn γ (Icc 0 1)) (hδ : ContinuousOn δ (Icc 0 1))
    (hγm : MapsTo γ (Icc 0 1) (stdSimplex ℝ (Fin 3)))
    (hδm : MapsTo δ (Icc 0 1) (stdSimplex ℝ (Fin 3)))
    (ea : γ 0 = (M : ℝ)⁻¹ • rimWeights M p) (eb : γ 1 = (M : ℝ)⁻¹ • rimWeights M q)
    (ec : δ 0 = (M : ℝ)⁻¹ • rimWeights M r) (ed : δ 1 = (M : ℝ)⁻¹ • rimWeights M s) :
    ∃ a ∈ Icc (0 : ℝ) 1, ∃ b ∈ Icc (0 : ℝ) 1, γ a = δ b := by
  by_cases hside : q ≤ M ∨ (M ≤ p ∧ q ≤ 2 * M) ∨ 2 * M ≤ p
  · exact exists_eq_of_between_side hpq hr hs hs' hside hγ hδ hγm hδm ea eb ec ed
  by_cases hwrap : p = 0 ∧ 2 * M ≤ q
  · obtain ⟨rfl, hq⟩ := hwrap
    exact exists_eq_of_between_wrap hpq hr hq (by omega) hs' hγ hδ hγm hδm ea eb ec ed
  obtain ⟨hpr, hrq⟩ := hr
  have hp : p < 3 * M := by omega
  have hr3 : r < 3 * M := by omega
  have hM : (0 : ℝ) < (M : ℝ)⁻¹ := inv_pos.2 (by exact_mod_cast (show 0 < M by omega))
  have scale : ∀ (a b c : Fin 3 → ℝ), (Matrix.of ![(M : ℝ)⁻¹ • a, (M : ℝ)⁻¹ • b,
      (M : ℝ)⁻¹ • c]).det = (M : ℝ)⁻¹ ^ 3 * (Matrix.of ![a, b, c]).det := fun a b c => by
    simp [Matrix.det_fin_three]
    ring
  refine stdSimplex.exists_eq_of_interlaced hγ hδ hγm hδm
    (ea ▸ exists_rimWeights_smul_eq_zero hp) (eb ▸ exists_rimWeights_smul_eq_zero hpq)
    (ec ▸ exists_rimWeights_smul_eq_zero hr3) (ed ▸ exists_rimWeights_smul_eq_zero hs') ?_ ?_
  · rw [ea, eb, ec, scale]
    have h := det_rimWeights_pos hpr hrq hpq (by omega)
    refine mul_neg_of_pos_of_neg (by positivity) ?_
    simp [Matrix.det_fin_three] at h ⊢
    linarith
  · rw [ea, eb, ed, scale]
    refine mul_pos (by positivity) ?_
    rcases hs with hs | hs
    · have h := det_rimWeights_pos hs (show p < q by omega) hpq (by omega)
      simp [Matrix.det_fin_three] at h ⊢
      linarith
    · exact det_rimWeights_pos (show p < q by omega) hs hs' (by omega)

/-- **Paths that join the ends of two crossing chords of a triangle meet.** -/
theorem exists_eq_of_not_sameSide {M p q r s : ℕ} (hp : p < 3 * M) (hq : q < 3 * M)
    (hr : r < 3 * M) (hs : s < 3 * M) (h : ¬ SameSide p q r s) {γ δ : I → Fin 3 → ℝ}
    (hγ : Continuous γ) (hδ : Continuous δ) (hγm : ∀ t, γ t ∈ stdSimplex ℝ (Fin 3))
    (hδm : ∀ t, δ t ∈ stdSimplex ℝ (Fin 3))
    (ea : γ 0 = (M : ℝ)⁻¹ • rimWeights M p) (eb : γ 1 = (M : ℝ)⁻¹ • rimWeights M q)
    (ec : δ 0 = (M : ℝ)⁻¹ • rimWeights M r) (ed : δ 1 = (M : ℝ)⁻¹ • rimWeights M s) :
    ∃ a b, γ a = δ b := by
  wlog hpq : p ≤ q generalizing p q γ
  · obtain ⟨a, b, e⟩ := this (γ := fun t => γ (σ t)) hq hp
      (fun e => h e.swap) (hγ.comp unitInterval.continuous_symm) (fun t => hγm _)
      (by simpa using eb) (by simpa using ea) (by omega)
    exact ⟨σ a, b, e⟩
  wlog hrs : p < r ∧ r ≤ q generalizing r s δ
  · obtain ⟨a, b, e⟩ := this (δ := fun t => δ (σ t)) hs hr
      (hδ.comp unitInterval.continuous_symm) (fun t => hδm _) (by simpa using ed)
      (by simpa using ec) (fun e => h e.symm) (by unfold SameSide at h; omega)
    exact ⟨a, σ b, e⟩
  rcases hrs.2.eq_or_lt with hrq | hrq
  · exact ⟨1, 0, by rw [eb, ec, hrq]⟩
  rcases eq_or_ne s p with hsp | hsp
  · exact ⟨0, 1, by rw [ea, ed, hsp]⟩
  rcases eq_or_ne s q with hsq | hsq
  · exact ⟨1, 1, by rw [eb, ed, hsq]⟩
  have h0 : projIcc (0 : ℝ) 1 zero_le_one 0 = 0 := projIcc_left _
  have h1 : projIcc (0 : ℝ) 1 zero_le_one 1 = 1 := projIcc_right _
  obtain ⟨a, -, b, -, e⟩ := exists_eq_of_between (γ := fun t => γ (projIcc 0 1 zero_le_one t))
    (δ := fun t => δ (projIcc 0 1 zero_le_one t)) hq ⟨hrs.1, hrq⟩
    (by unfold SameSide at h; omega) hs (hγ.comp continuous_projIcc).continuousOn
    (hδ.comp continuous_projIcc).continuousOn (fun t _ => hγm _) (fun t _ => hδm _)
    (by rw [h0, ea]) (by rw [h1, eb]) (by rw [h0, ec]) (by rw [h1, ed])
  exact ⟨_, _, e⟩

end NormalSurfaces.Haken
