/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.ParabolicLocus

/-!
# The factor of the potential dual to the equation of a crossing

For `a` in the parabolic of two neighbours `i, i'` and `Y` strictly upper triangular the matrix
`a * Y * a⁻¹` has, on and below the diagonal, only multiples of `p = -(Y * a⁻¹) i i`. So it is
strictly upper triangular where `p` vanishes, and where `X̃` is upper triangular the potential is
`p` times the equation of the crossing.

## Main definitions

* `OblomkovRozansky.crossingDual`: the function `p` on `𝒳_2`.

## Main results

* `OblomkovRozansky.potential_eq_crossingDual_mul`: `W = p * f`.
* `OblomkovRozansky.crossingDual_eq_zero_iff`: the meaning of `p = 0`.
* `OblomkovRozansky.crossingDual_smul`, `OblomkovRozansky.crossingEquation_smul`: the weights.
-/

noncomputable section

open Matrix MatrixFactorization

namespace OblomkovRozansky

section Ring

variable {A : Type*} [CommRing A] {n : Type*} [Fintype n] [LinearOrder n] {i i' : n}
  {a a' Y : Matrix n n A} (hii : i ⋖ i') (hlow : ∀ k l, l < k → (k, l) ≠ (i', i) → a k l = 0)
  (hY : ∀ k l, l ≤ k → Y k l = 0) (ha : a' * a = 1)

include hii hlow ha in
/-- The inverse of an element of the parabolic lies in it. -/
theorem parabolic_inv_low {k l : n} (h : l < k) (hne : (k, l) ≠ (i', i)) : a' k l = 0 := by
  have : Invertible a := invertibleOfLeftInverse a a' ha
  have hb := blockTriangular_inv_of_blockTriangular (blockTriangular_pairBlock hii hlow)
  rw [Matrix.inv_eq_left_inv ha] at hb
  exact apply_eq_zero_of_pairBlock hii hb h hne

include hii hlow hY ha in
/-- The product with the inverse, in the rows from `i` on and the columns up to `i`. -/
theorem mul_parabolic_inv_apply {k l : n} (hk : i ≤ k) (hl : l ≤ i) :
    (Y * a') k l = if k = i ∧ l = i then Y i i' * a' i' i else 0 := by
  rw [Matrix.mul_apply]
  by_cases hkl : k = i ∧ l = i
  · rw [if_pos hkl, hkl.1, hkl.2]
    refine Finset.sum_eq_single_of_mem i' (Finset.mem_univ _) fun r _ hr => ?_
    rcases le_or_gt r i with h | h
    · rw [hY _ _ h, zero_mul]
    · rw [parabolic_inv_low hii hlow ha h fun e => hr (congrArg Prod.fst e), mul_zero]
  · rw [if_neg hkl]
    refine Finset.sum_eq_zero fun r _ => ?_
    rcases le_or_gt r k with h | h
    · rw [hY _ _ h, zero_mul]
    · refine mul_eq_zero_of_right _ (parabolic_inv_low hii hlow ha
        (lt_of_le_of_lt (hl.trans hk) h) fun e => hkl ⟨le_antisymm ?_ hk, congrArg Prod.snd e⟩)
      obtain ⟨rfl, -⟩ := Prod.mk.inj e
      exact not_lt.1 fun h' => hii.2 h' h

include hii hlow hY ha in
/-- On and below the diagonal the conjugate has one term. -/
theorem parabolic_conj_apply {k l : n} (h : l ≤ k) :
    (a * Y * a') k l = a k i * Y i i' * a' i' l := by
  rw [Matrix.mul_assoc, Matrix.mul_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ _),
    Matrix.mul_apply, Finset.mul_sum, Finset.sum_eq_single_of_mem i' (Finset.mem_univ _), mul_assoc]
  · intro r _ hr
    rcases le_or_gt r i with h' | h'
    · rw [hY _ _ h', zero_mul, mul_zero]
    by_cases hrl : r ≤ l
    · have hi'r : i' < r := lt_of_le_of_ne (not_lt.1 fun e => hii.2 h' e) (Ne.symm hr)
      rw [hlow k i (hii.1.trans (hi'r.trans_le (hrl.trans h)))
        fun e => ((hi'r.trans_le hrl).trans_le h).ne' (congrArg Prod.fst e), zero_mul]
    · rw [parabolic_inv_low hii hlow ha (not_le.1 hrl) fun e => hr (congrArg Prod.fst e), mul_zero,
        mul_zero]
  · intro q _ hq
    rw [Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_eq_zero fun r _ => ?_
    by_cases hqk : q < k
    · rw [hlow k q hqk fun e => hq (congrArg Prod.snd e), zero_mul]
    rcases le_or_gt r q with h' | h'
    · rw [hY _ _ h', zero_mul, mul_zero]
    · rw [parabolic_inv_low hii hlow ha (lt_of_le_of_lt (h.trans (not_lt.1 hqk)) h'), mul_zero,
        mul_zero]
      intro e
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      exact hq (le_antisymm (not_lt.1 fun e => hii.2 e h') (h.trans (not_lt.1 hqk)))

include hii hlow hY ha in
/-- The entries of the conjugate on and below the diagonal. -/
theorem parabolic_conj_eq {k l : n} (h : l ≤ k) :
    (a * Y * a') k l = (Y * a') i i *
      (if k = i ∧ l = i then a i i else if k = i' ∧ l = i' then -a i i
        else if k = i' ∧ l = i then a i' i else 0) := by
  rw [parabolic_conj_apply hii hlow hY ha h, mul_parabolic_inv_apply hii hlow hY ha le_rfl le_rfl,
    if_pos ⟨rfl, rfl⟩]
  split_ifs with h₁ h₂ h₃
  · obtain ⟨rfl, rfl⟩ := h₁
    ring
  · obtain ⟨rfl, rfl⟩ := h₂
    have e := congrFun (congrFun ha l) i
    rw [Matrix.mul_apply, Matrix.one_apply_ne hii.1.ne',
      Finset.sum_eq_add_of_mem i l (Finset.mem_univ _) (Finset.mem_univ _) hii.1.ne] at e
    · linear_combination Y i l * e
    · intro c _ hc
      rcases lt_trichotomy c i with h' | h' | h'
      · rw [parabolic_inv_low hii hlow ha (h'.trans hii.1) fun e => hc.1 (congrArg Prod.snd e),
          zero_mul]
      · exact absurd h' hc.1
      · rw [hlow c i h' fun e => hc.2 (congrArg Prod.fst e), mul_zero]
  · obtain ⟨rfl, rfl⟩ := h₃
    ring
  · rcases lt_trichotomy k i with hk | rfl | hk
    · rw [parabolic_inv_low hii hlow ha ((h.trans_lt hk).trans hii.1)
        fun e => (h.trans_lt hk).ne (congrArg Prod.snd e), mul_zero, mul_zero]
    · have hl : l < k := lt_of_le_of_ne h fun e => h₁ ⟨rfl, e⟩
      rw [parabolic_inv_low hii hlow ha (hl.trans hii.1) fun e => hl.ne (congrArg Prod.snd e),
        mul_zero, mul_zero]
    · by_cases hki : k = i'
      · subst hki
        have hl : l < k := lt_of_le_of_ne h fun e => h₂ ⟨rfl, e⟩
        rw [parabolic_inv_low hii hlow ha hl fun e => h₃ ⟨rfl, congrArg Prod.snd e⟩, mul_zero,
          mul_zero]
      · rw [hlow k i hk fun e => hki (congrArg Prod.fst e), zero_mul, zero_mul, mul_zero]

include hii hlow hY ha in
/-- The conjugate is strictly upper triangular exactly where the dual factor vanishes. -/
theorem parabolic_conj_strict_iff :
    (∀ k l, l ≤ k → (a * Y * a') k l = 0) ↔ (Y * a') i i = 0 := by
  refine ⟨fun h => ?_, fun h k l hkl => by
    rw [parabolic_conj_eq hii hlow hY ha hkl, h, zero_mul]⟩
  have h₁ := h i i le_rfl
  have h₂ := h i' i hii.1.le
  rw [parabolic_conj_eq hii hlow hY ha le_rfl, if_pos ⟨rfl, rfl⟩] at h₁
  rw [parabolic_conj_eq hii hlow hY ha hii.1.le, if_neg fun e => hii.1.ne' e.1,
    if_neg fun e => hii.1.ne e.2, if_pos ⟨rfl, rfl⟩] at h₂
  have e := congrFun (congrFun ha i) i
  rw [Matrix.mul_apply, Matrix.one_apply_eq,
    Finset.sum_eq_add_of_mem i i' (Finset.mem_univ _) (Finset.mem_univ _) hii.1.ne] at e
  · linear_combination a' i i * h₁ + a' i i' * h₂ - (Y * a') i i * e
  · intro c _ hc
    rcases lt_trichotomy c i with h' | h' | h'
    · rw [parabolic_inv_low hii hlow ha h' fun e => hii.1.ne (congrArg Prod.fst e), zero_mul]
    · exact absurd h' hc.1
    · rw [hlow c i h' fun e => hc.2 (congrArg Prod.fst e), mul_zero]

include hii hlow hY ha in
/-- The trace against an upper triangular matrix is the dual factor times the equation. -/
theorem trace_parabolic_conj {X : Matrix n n A} (hX : ∀ k l, l < k → X k l = 0) :
    (X * (a * Y * a')).trace =
      (Y * a') i i * (a i i * (X i i - X i' i') + a i' i * X i i') := by
  have key : ∀ k l, X k l * (a * Y * a') l k = (Y * a') i i * X k l *
      (if l = i ∧ k = i then a i i else if l = i' ∧ k = i' then -a i i
        else if l = i' ∧ k = i then a i' i else 0) := fun k l => by
    rcases le_or_gt k l with h | h
    · rw [parabolic_conj_eq hii hlow hY ha h]
      ring
    · rw [hX k l h]
      ring
  rw [Matrix.trace]
  simp only [Matrix.diag, Matrix.mul_apply (M := X), key]
  rw [Finset.sum_eq_add_of_mem i i' (Finset.mem_univ _) (Finset.mem_univ _) hii.1.ne,
    Finset.sum_eq_add_of_mem i i' (Finset.mem_univ _) (Finset.mem_univ _) hii.1.ne,
    Finset.sum_eq_single_of_mem i' (Finset.mem_univ _)]
  · simp [hii.1.ne, hii.1.ne']
    ring
  · intro l _ hl
    simp [hl, hii.1.ne']
  · intro l _ hl
    simp [hl.1, hl.2]
  · intro k _ hk
    exact Finset.sum_eq_zero fun l _ => by simp [hk.1, hk.2]

end Ring

variable {n : ℕ} {i : Fin (n - 1)}

/-- The factor of the potential dual to the equation of a crossing: `p = -(Y₂ u⁻¹)_ii`. -/
def crossingDual (i : Fin (n - 1)) (z : (configurationSpace n 2).Point) : ℂ :=
  -((z.Y 1 * (((z.g 0)⁻¹ * z.g 1)⁻¹).val) (leftStrand i) (leftStrand i))

theorem crossingDual_mem (i : Fin (n - 1)) :
    crossingDual i ∈ (configurationSpace n 2).leftInvariants := by
  refine BorelSpace.mem_leftInvariants.2 ⟨?_, fun g z => ?_⟩
  · refine neg_mem ?_
    show (fun z : ConfigPoint n 2 => (z.Y 1 * (((z.g 0)⁻¹ * z.g 1)⁻¹).val) (leftStrand i)
      (leftStrand i)) ∈ configRing n 2
    simp only [_root_.mul_inv_rev, inv_inv, Units.val_mul]
    exact matrixMul_mem (Y_mem_configRing 1)
      (matrixMul_mem (gInv_mem_configRing 1) (g_mem_configRing 0)) _ _
  · have hg : ∀ k, (((g, 1, 1) : EquivGroup (GL (Fin n) ℂ) n 2) • z).g k = g * z.g k := fun k =>
      (smul_g ((g, 1, 1) : EquivGroup (GL (Fin n) ℂ) n 2) z k).trans (by simp)
    have hY : (((g, 1, 1) : EquivGroup (GL (Fin n) ℂ) n 2) • z).Y 1 = z.Y 1 :=
      (smul_Y ((g, 1, 1) : EquivGroup (GL (Fin n) ℂ) n 2) z 1).trans (by simp)
    simp [crossingDual, hg, hY, mul_assoc]

variable {z : (configurationSpace n 2).Point}

/-- Where `X̃` is upper triangular and `u` is in the parabolic, the potential is `p * f`. -/
theorem potential_eq_crossingDual_mul (hz : z ∈ parabolicLocus i)
    (hX : ∀ k l : Fin n, l < k → framedX z k l = 0) :
    potential n z = crossingDual i z * crossingRow i (crossingRoot i) z := by
  have h₀ : (framedX z * z.Y 0).trace = 0 := by
    show ∑ k, (framedX z * z.Y 0) k k = 0
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    rcases le_or_gt k l with h | h
    · simp [z.Y_strict 0 l k h]
    · simp [hX k l h]
  have e₀ : potential n z = (framedX z * z.Y 0).trace -
      (framedX z * (transition z * z.Y 1 * (((z.g 0)⁻¹ * z.g 1)⁻¹).val)).trace := by
    have hcyc : ∀ M : Matrix (Fin n) (Fin n) ℂ, (framedX z * M).trace =
        (z.X * ((z.g 0).val * M * ((z.g 0)⁻¹).val)).trace := fun M => by
      rw [framedX, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm,
        Matrix.mul_assoc]
    rw [hcyc, hcyc, potential, ← Matrix.trace_sub, ← Matrix.mul_sub]
    simp only [transition, _root_.mul_inv_rev, inv_inv, Units.val_mul, Matrix.mul_assoc,
      Units.mul_inv_cancel_left, Units.mul_inv, Matrix.mul_one]
  rw [e₀, h₀, zero_sub, trace_parabolic_conj (leftStrand_covBy_rightStrand i)
    (mem_parabolicLocus.1 hz) (z.Y_strict 1) (Units.inv_mul _) hX]
  simp [crossingDual, crossingRow, transition]

/-- The dual factor vanishes exactly where `u Y₂ u⁻¹` is strictly upper triangular. -/
theorem crossingDual_eq_zero_iff (hz : z ∈ parabolicLocus i) :
    crossingDual i z = 0 ↔ ∀ k l : Fin n, l ≤ k →
      (transition z * z.Y 1 * (((z.g 0)⁻¹ * z.g 1)⁻¹).val) k l = 0 := by
  rw [crossingDual, neg_eq_zero, parabolic_conj_strict_iff (leftStrand_covBy_rightStrand i)
    (mem_parabolicLocus.1 hz) (z.Y_strict 1) (Units.inv_mul _)]

/-- The weight of the dual factor on the parabolic. -/
theorem crossingDual_smul (hz : z ∈ parabolicLocus i) (s : EquivGroup (GL (Fin n) ℂ) n 2) :
    crossingDual i (s • z) = ((s.2.2.1 ^ 2 * s.2.2.2 ^ 2 : ℂˣ) : ℂ) *
      ((s.2.1 1 : GL (Fin n) ℂ).val (leftStrand i) (leftStrand i) *
        ((s.2.1 0 : GL (Fin n) ℂ)⁻¹).val (leftStrand i) (leftStrand i)) * crossingDual i z := by
  have hg : ∀ k, (s • z).g k = s.1 * z.g k * (s.2.1 k : GL (Fin n) ℂ)⁻¹ := smul_g s z
  have hY : (s • z).Y 1 = ((s.2.2.1 ^ 2 * s.2.2.2 ^ 2 : ℂˣ) : ℂ) •
      ((s.2.1 1 : GL (Fin n) ℂ).val * z.Y 1 * ((s.2.1 1 : GL (Fin n) ℂ)⁻¹).val) := smul_Y s z 1
  have e : (((s • z).g 0)⁻¹ * (s • z).g 1)⁻¹ =
      (s.2.1 1 : GL (Fin n) ℂ) * (((z.g 0)⁻¹ * z.g 1)⁻¹) * (s.2.1 0 : GL (Fin n) ℂ)⁻¹ := by
    rw [hg, hg]
    group
  have key := sandwich_apply (b := (s.2.1 1 : GL (Fin n) ℂ).val)
    (c := ((s.2.1 0 : GL (Fin n) ℂ)⁻¹).val)
    (M := z.Y 1 * (((z.g 0)⁻¹ * z.g 1)⁻¹).val) (fun k l hk hl hne => by
      rw [mul_parabolic_inv_apply (leftStrand_covBy_rightStrand i) (mem_parabolicLocus.1 hz)
        (z.Y_strict 1) (Units.inv_mul _) hk hl, if_neg hne])
    (borel_apply_eq_zero (s.2.1 1)).1 (borel_apply_eq_zero (s.2.1 0)).2
  rw [crossingDual, crossingDual, hY, e]
  simp only [Units.val_mul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, Matrix.mul_assoc,
    Units.inv_mul_cancel_left] at key ⊢
  rw [key]
  ring

/-- The weight of the equation of a crossing where `X̃` is upper triangular, on the parabolic. -/
theorem crossingEquation_smul (hz : z ∈ parabolicLocus i)
    (hX : ∀ k l : Fin n, l < k → framedX z k l = 0) (s : EquivGroup (GL (Fin n) ℂ) n 2) :
    crossingRow i (crossingRoot i) (s • z) = ((s.2.2.1⁻¹ ^ 2 : ℂˣ) : ℂ) *
      ((s.2.1 0 : GL (Fin n) ℂ).val (leftStrand i) (leftStrand i) *
        ((s.2.1 1 : GL (Fin n) ℂ)⁻¹).val (leftStrand i) (leftStrand i)) *
      crossingRow i (crossingRoot i) z := by
  simp only [crossingRow, if_pos, transition_smul, framedX_smul, Matrix.smul_apply, smul_eq_mul]
  have h := crossing_conj_row (leftStrand_covBy_rightStrand i) hX (mem_parabolicLocus.1 hz)
    (borel_apply_eq_zero (s.2.1 0)).1 (borel_apply_eq_zero (s.2.1 0)).2 (Units.inv_mul _)
    (borel_apply_eq_zero (s.2.1 1)).2
  linear_combination ((s.2.2.1⁻¹ ^ 2 : ℂˣ) : ℂ) * h

end OblomkovRozansky
