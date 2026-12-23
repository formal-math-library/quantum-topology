/-
The arithmetic of the sporadic configurations.
-/
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination

/-!
# The arithmetic of the sporadic configurations

A level cut in `n = α (2 m)` spanning arcs has the shifts `S = τ + 2 m e` on the side with discs,
of order `q` modulo `n`, and `sh = τ + 2 m e'` on the other. When `e - e'` is prime to `α`, either
every cycle of `sh` is one arc, with `(α, q, m) = (3, 3, 1)`, or there are two cycles of `α m`
arcs. In the second case a turn of `D` arcs that moves two positions forward and winds zero times
occurs in three configurations only, and some choice of caps at the two saddles makes the corners
meet, after a slide in the last configuration.

## Main results

* `Manifold3.SeifertIsotopy.sporadic_shift`
* `Manifold3.SeifertIsotopy.sporadic_turn`
* `Manifold3.SeifertIsotopy.sporadic_coverage`
* `Manifold3.SeifertIsotopy.sporadic_choice`
-/

namespace Manifold3.SeifertIsotopy

/-- **The cycles of the other side**: one arc each, or two of `α m` arcs. -/
theorem sporadic_shift {α q m : ℕ} {τ e e' : ℤ}
    (hcfg : (α = 4 ∧ q = 2 ∧ m = 1) ∨ (α = 3 ∧ q = 2 ∧ m = 2) ∨ (α = 3 ∧ q = 3 ∧ m = 1))
    (hτ : Even τ) (he : IsCoprime (e - e') α)
    (hS : ∀ i : ℤ, ((α * (2 * m) : ℕ) : ℤ) ∣ i * (τ + (2 * m : ℕ) * e) ↔ (q : ℤ) ∣ i) :
    (α = 3 ∧ q = 3 ∧ m = 1 ∧ ((α * (2 * m) : ℕ) : ℤ) ∣ τ + (2 * m : ℕ) * e') ∨
      ((∀ i : ℤ, ((α * (2 * m) : ℕ) : ℤ) ∣ i * (τ + (2 * m : ℕ) * e') ↔ ((α * m : ℕ) : ℤ) ∣ i) ∧
        Even (τ + (2 * m : ℕ) * e')) := by
  have hprime : ∀ p : ℤ, 1 < p → p ∣ α → ¬p ∣ e - e' := fun p hp hα hd => by
    rcases Int.isUnit_iff.1 (he.isUnit_of_dvd' hd hα) with h | h <;> omega
  obtain ⟨r, rfl⟩ := hτ
  have h1 := hS 1
  have h2 := hS 2
  have h3 := hS 3
  rcases hcfg with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    norm_num at h1 h2 h3 hprime ⊢
  · clear hS
    have hd : (e - e') % 2 = 1 := by
      have := hprime 2 (by norm_num) (by norm_num)
      omega
    obtain ⟨a, ha⟩ : ∃ a, r + r + 2 * e' = 8 * a + 2 ∨ r + r + 2 * e' = 8 * a + 6 :=
      ⟨(r + r + 2 * e') / 8, by omega⟩
    refine ⟨fun i => ?_, ⟨r + e', by ring⟩⟩
    rcases ha with ha | ha <;> norm_num at * <;> rw [ha]
    · rw [show i * (8 * a + 2) = 8 * (i * a) + 2 * i by ring]
      omega
    · rw [show i * (8 * a + 6) = 8 * (i * a) + 6 * i by ring]
      omega
  · clear hS
    have hd : (e - e') % 3 ≠ 0 := by
      have := hprime 3 (by norm_num) (by norm_num)
      omega
    obtain ⟨a, ha⟩ : ∃ a, r + r + 4 * e' = 12 * a + 2 ∨ r + r + 4 * e' = 12 * a + 10 :=
      ⟨(r + r + 4 * e') / 12, by omega⟩
    refine ⟨fun i => ?_, ⟨r + 2 * e', by ring⟩⟩
    rcases ha with ha | ha <;> norm_num at * <;> rw [ha]
    · rw [show i * (12 * a + 2) = 12 * (i * a) + 2 * i by ring]
      omega
    · rw [show i * (12 * a + 10) = 12 * (i * a) + 10 * i by ring]
      omega
  · rcases eq_or_ne ((r + r + 2 * e') % 6) 0 with h0 | h0
    · exact Or.inl (by omega)
    right
    obtain ⟨a, ha⟩ : ∃ a, r + r + 2 * e' = 6 * a + 2 ∨ r + r + 2 * e' = 6 * a + 4 :=
      ⟨(r + r + 2 * e') / 6, by omega⟩
    refine ⟨fun i => ?_, ⟨r + e', by ring⟩⟩
    rcases ha with ha | ha <;> norm_num at * <;> rw [ha]
    · rw [show i * (6 * a + 2) = 6 * (i * a) + 2 * i by ring]
      omega
    · rw [show i * (6 * a + 4) = 6 * (i * a) + 4 * i by ring]
      omega

/-- **The turn**: `D` arcs that move two positions forward and wind zero times. -/
theorem sporadic_turn {α q m q' : ℕ} {sh t' D j : ℤ}
    (hcfg : (α = 4 ∧ q = 2 ∧ m = 1 ∧ (q' = 3 ∨ q' = 4)) ∨
      (α = 3 ∧ q = 2 ∧ m = 2 ∧ (q' = 3 ∨ q' = 5)) ∨ (α = 3 ∧ q = 3 ∧ m = 1 ∧ (q' = 2 ∨ q' = 3)))
    (hsh : Even sh) (hqt : IsCoprime (q' : ℤ) t')
    (hD : D * sh = 2 + ((α * (2 * m) : ℕ) : ℤ) * j) (hwind : D * t' + (q' : ℤ) * j = 0) :
    D.natAbs = q' ∧ q' < α * m ∧
      ((α = 3 ∧ q = 3 ∧ m = 1 ∧ q' = 2) ∨ (α = 4 ∧ q = 2 ∧ m = 1 ∧ q' = 3) ∨
        (α = 3 ∧ q = 2 ∧ m = 2 ∧ q' = 5 ∧
          ((D = 5 ∧ (12 : ℤ) ∣ sh + 2) ∨ (D = -5 ∧ (12 : ℤ) ∣ sh - 2)))) := by
  obtain ⟨u, rfl⟩ := hsh
  obtain ⟨c, rfl⟩ : (q' : ℤ) ∣ D :=
    hqt.dvd_of_dvd_mul_right ⟨-j, by linear_combination hwind⟩
  have hq0 : (q' : ℤ) ≠ 0 := by
    rcases hcfg with h | h | h <;> obtain ⟨-, -, -, h' | h'⟩ := h <;> omega
  have hj : c * t' + j = 0 :=
    (mul_eq_zero.1 (show (q' : ℤ) * (c * t' + j) = 0 by linear_combination hwind)).resolve_left hq0
  have hc : c * (q' * u + ((α * m : ℕ) : ℤ) * t') = 1 := by
    push_cast at hD ⊢
    have h2 : 2 * (c * (q' * u + (α : ℤ) * m * t')) = 2 := by
      linear_combination hD + 2 * (α : ℤ) * m * hj
    omega
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hc with rfl | rfl <;>
    rcases hcfg with ⟨rfl, rfl, rfl, rfl | rfl⟩ | ⟨rfl, rfl, rfl, rfl | rfl⟩ |
      ⟨rfl, rfl, rfl, rfl | rfl⟩ <;> norm_num at * <;> omega

/-- **Coverage**: one of the neighbouring choices meets, or a slide does. -/
theorem sporadic_coverage {k' D : ℤ} (i : ℤ)
    (h : (k' = 3 ∧ (D = 2 ∨ D = -2)) ∨ (k' = 4 ∧ (D = 3 ∨ D = -3)) ∨
      (k' = 6 ∧ (D = 5 ∨ D = -5))) :
    (∃ i', (i' = i - 1 ∨ i' = i ∨ i' = i + 1) ∧ (k' ∣ i' ∨ k' ∣ i' + D)) ∨
      (k' = 6 ∧ D = 5 ∧ i % 6 = 4 ∧ k' ∣ i + 2) ∨
      (k' = 6 ∧ D = 5 ∧ i % 6 = 3 ∧ k' ∣ i - 2 + D) ∨
      (k' = 6 ∧ D = -5 ∧ i % 6 = 3 ∧ k' ∣ i + 2 + D) ∨
      (k' = 6 ∧ D = -5 ∧ i % 6 = 2 ∧ k' ∣ i - 2) := by
  have hmeet : ∀ i', (i' = i - 1 ∨ i' = i ∨ i' = i + 1) → (k' ∣ i' ∨ k' ∣ i' + D) →
      ∃ i', (i' = i - 1 ∨ i' = i ∨ i' = i + 1) ∧ (k' ∣ i' ∨ k' ∣ i' + D) :=
    fun i' h1 h2 => ⟨i', h1, h2⟩
  have hm := hmeet (i - 1) (Or.inl rfl)
  have h0 := hmeet i (Or.inr (Or.inl rfl))
  have hp := hmeet (i + 1) (Or.inr (Or.inr rfl))
  clear hmeet
  rcases h with ⟨rfl, hD⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
  · rcases (show i % 3 = 1 ∨ i % 3 = 0 ∨ i % 3 = 2 by omega) with h | h | h
    exacts [Or.inl (hm (Or.inl (by omega))), Or.inl (h0 (Or.inl (by omega))),
      Or.inl (hp (Or.inl (by omega)))]
  · rcases (show i % 4 = 1 ∨ i % 4 = 0 ∨ i % 4 = 3 ∨ i % 4 = 2 by omega) with h | h | h | h
    exacts [Or.inl (hm (Or.inl (by omega))), Or.inl (h0 (Or.inl (by omega))),
      Or.inl (hp (Or.inl (by omega))), Or.inl (hm (Or.inr (by omega)))]
  · rcases (show i % 4 = 1 ∨ i % 4 = 0 ∨ i % 4 = 3 ∨ i % 4 = 2 by omega) with h | h | h | h
    exacts [Or.inl (hm (Or.inl (by omega))), Or.inl (h0 (Or.inl (by omega))),
      Or.inl (hp (Or.inl (by omega))), Or.inl (hp (Or.inr (by omega)))]
  · rcases (show i % 6 = 1 ∨ i % 6 = 0 ∨ i % 6 = 5 ∨ i % 6 = 2 ∨ i % 6 = 4 ∨ i % 6 = 3 by omega)
      with h | h | h | h | h | h
    exacts [Or.inl (hm (Or.inl (by omega))), Or.inl (h0 (Or.inl (by omega))),
      Or.inl (hp (Or.inl (by omega))), Or.inl (hm (Or.inr (by omega))),
      Or.inr (Or.inl ⟨rfl, rfl, h, by omega⟩),
      Or.inr (Or.inr (Or.inl ⟨rfl, rfl, h, by omega⟩))]
  · rcases (show i % 6 = 1 ∨ i % 6 = 0 ∨ i % 6 = 5 ∨ i % 6 = 4 ∨ i % 6 = 3 ∨ i % 6 = 2 by omega)
      with h | h | h | h | h | h
    exacts [Or.inl (hm (Or.inl (by omega))), Or.inl (h0 (Or.inl (by omega))),
      Or.inl (hp (Or.inl (by omega))), Or.inl (hp (Or.inr (by omega))),
      Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, h, by omega⟩))),
      Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, h, by omega⟩)))]

/-- **The choice of caps**: `u` arcs along at the low saddle and `v` at the high one; a cap one
arc back is the slide, used in the last configuration only and against the neighbour on the other
side. -/
theorem sporadic_choice {k' D : ℤ} (i : ℤ)
    (h : (k' = 3 ∧ (D = 2 ∨ D = -2)) ∨ (k' = 4 ∧ (D = 3 ∨ D = -3)) ∨
      (k' = 6 ∧ (D = 5 ∨ D = -5))) :
    ∃ u v : ℤ, ((u = 0 ∧ v = 0) ∨ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
      (k' = 6 ∧ u = -1 ∧ v = 1) ∨ (k' = 6 ∧ u = 1 ∧ v = -1)) ∧
      (k' ∣ i + v - u ∨ k' ∣ i + v - u + D) := by
  rcases sporadic_coverage i h with ⟨i', hi, hd⟩ | ⟨hk, -, -, hd⟩ | ⟨hk, -, -, hd⟩ |
    ⟨hk, -, -, hd⟩ | ⟨hk, -, -, hd⟩
  · rcases hi with rfl | rfl | rfl
    · exact ⟨1, 0, by simp, by simpa using hd⟩
    · exact ⟨0, 0, by simp, by simpa using hd⟩
    · exact ⟨0, 1, by simp, by simpa using hd⟩
  · exact ⟨-1, 1, by simp [hk], Or.inl (by rwa [show i + 1 - -1 = i + 2 by ring])⟩
  · exact ⟨1, -1, by simp [hk], Or.inr (by rwa [show i + -1 - 1 + D = i - 2 + D by ring])⟩
  · exact ⟨-1, 1, by simp [hk], Or.inr (by rwa [show i + 1 - -1 + D = i + 2 + D by ring])⟩
  · exact ⟨1, -1, by simp [hk], Or.inl (by rwa [show i + -1 - 1 = i - 2 by ring])⟩

end Manifold3.SeifertIsotopy
