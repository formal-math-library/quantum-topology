import Canon.Other.Proofs.Braid.Basic

/-!
# Straight strands added on the right

Adding straight strands keeps pure braids pure, and on words it keeps or shifts the letters.
-/

namespace Canon.BraidGroup

variable {n : ℕ}

/-- A word read on more strands gives the braid with straight strands added. -/
theorem ofWord_map_inclusion {m : ℕ} (h : m ≤ n) (w : BraidWord m)
    (f : Fin (m - 1) → Fin (n - 1)) (hf : ∀ i, (f i : ℕ) = i) :
    ofWord (w.map fun l => (f l.1, l.2)) = inclusion h (ofWord w) := by
  induction w with
  | nil => simp [ofWord]
  | cons l w ih =>
    obtain ⟨i, b⟩ := l
    have hi : f i = ⟨i, by omega⟩ := Fin.ext (hf i)
    cases b <;> simp [ih, hi, map_inv]

/-- A word read on later positions gives the braid with straight strands added before it. -/
theorem ofWord_map_shift {k m : ℕ} (h : k + m ≤ n) (w : BraidWord m)
    (f : Fin (m - 1) → Fin (n - 1)) (hf : ∀ i, (f i : ℕ) = k + i) :
    ofWord (w.map fun l => (f l.1, l.2)) = shift k h (ofWord w) := by
  induction w with
  | nil => simp [ofWord]
  | cons l w ih =>
    obtain ⟨i, b⟩ := l
    have hi : f i = ⟨k + i, by omega⟩ := Fin.ext (hf i)
    cases b <;> simp [ih, hi, map_inv]

/-- Straight strands added on the right permute the first positions as the braid does and fix the
others. -/
theorem toPerm_inclusion_apply {m : ℕ} (h : m ≤ n) (β : BraidGroup m) :
    (∀ p : Fin m, toPerm (inclusion h β) (Fin.castLE h p) = Fin.castLE h (toPerm β p)) ∧
      ∀ p : Fin n, m ≤ (p : ℕ) → toPerm (inclusion h β) p = p := by
  induction β using BraidGroup.induction_on with
  | one => simp
  | σ_mul i β ih =>
    refine ⟨fun p => ?_, fun p hp => ?_⟩
    · simp only [map_mul, inclusion_σ, toPerm_σ, Equiv.Perm.mul_apply, ih.1]
      simp [Equiv.swap_apply_def, left, right, Fin.ext_iff]
      split_ifs <;> simp_all
    · simp only [map_mul, inclusion_σ, toPerm_σ, Equiv.Perm.mul_apply, ih.2 p hp]
      apply Equiv.swap_apply_of_ne_of_ne <;> simp [left, right, Fin.ext_iff] <;> omega
  | inv_σ_mul i β ih =>
    refine ⟨fun p => ?_, fun p hp => ?_⟩
    · simp only [map_mul, map_inv, inclusion_σ, toPerm_σ, Equiv.swap_inv, Equiv.Perm.mul_apply,
        ih.1]
      simp [Equiv.swap_apply_def, left, right, Fin.ext_iff]
      split_ifs <;> simp_all
    · simp only [map_mul, map_inv, inclusion_σ, toPerm_σ, Equiv.swap_inv, Equiv.Perm.mul_apply,
        ih.2 p hp]
      apply Equiv.swap_apply_of_ne_of_ne <;> simp [left, right, Fin.ext_iff] <;> omega

/-- Straight strands leave the permutation trivial. -/
theorem toPerm_inclusion {m : ℕ} (h : m ≤ n) (β : BraidGroup m) (hβ : toPerm β = 1) :
    toPerm (inclusion h β) = 1 := by
  refine Equiv.ext fun p => ?_
  rcases lt_or_ge (p : ℕ) m with hp | hp
  · have := (toPerm_inclusion_apply h β).1 ⟨p, hp⟩
    simpa [hβ] using this
  · simpa using (toPerm_inclusion_apply h β).2 p hp

/-- Straight strands keep a pure braid pure. -/
theorem inclusion_mem_pure {m : ℕ} (h : m ≤ n) {β : BraidGroup m} (hβ : β ∈ pureBraidGroup m) :
    inclusion h β ∈ pureBraidGroup n :=
  toPerm_inclusion h β hβ

/-- Straight strands added twice are added at once. -/
theorem inclusion_inclusion {l m N : ℕ} (h : l ≤ m) (h' : m ≤ N) (g : BraidGroup l) :
    inclusion h' (inclusion h g) = inclusion (h.trans h') g := by
  induction g using induction_on with
  | one => simp
  | σ_mul i g ih => simp [ih]
  | inv_σ_mul i g ih => simp [ih]

/-- No strands added. -/
theorem inclusion_le_refl {N : ℕ} (h : N ≤ N) (g : BraidGroup N) : inclusion h g = g := by
  induction g using induction_on with
  | one => simp
  | σ_mul i g ih => simp [ih]
  | inv_σ_mul i g ih => simp [ih]

end Canon.BraidGroup
