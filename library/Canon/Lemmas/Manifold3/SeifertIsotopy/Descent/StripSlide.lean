/-
A chord of a periodic strip slid to a spot.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.StripLevels
import Mathlib.Data.Set.Image
import Mathlib.Order.Interval.Set.UnorderedInterval

/-!
# Sliding a chord to a spot

Let a chord start on the left side less than one from a spot. Slid along the side to the spot it
keeps the order with the chords that do not start on the segment it passed, so with their ends
these are the ends of disjoint chords again.

## Main definitions

* `Manifold3.SeifertIsotopy.slide`

## Main results

* `Manifold3.SeifertIsotopy.IsStripRel.slide`

This file contains lemmas and auxiliary definitions only.
-/

open Set

namespace Manifold3.SeifertIsotopy

/-- The chord from `x` to `y` moved to the spot `n`, with the chords that start off the segment
between, and their translates. -/
def slide (S : Set (ℝ × ℝ)) (n : ℤ) (x y : ℝ) : Set (ℝ × ℝ) :=
  {p ∈ S | ∀ m : ℤ, p.1 + m ∈ uIcc (n : ℝ) x → p.1 + m = n} ∪
    range fun m : ℤ => ((n : ℝ) + m, y + m)

variable {S : Set (ℝ × ℝ)} {n : ℤ} {x y : ℝ}

/-- A chord from a gap is one of the old ones. -/
theorem mem_of_mem_slide {p : ℝ × ℝ} (hp : p ∈ slide S n x y) (hg : IsGap p.1) : p ∈ S := by
  rcases hp with hp | ⟨m, rfl⟩
  · exact hp.1
  · simp [IsGap, Int.floor_add_intCast] at hg

theorem mem_slide_self : ((n : ℝ), y) ∈ slide S n x y := .inr ⟨0, by simp⟩

/-- **A slid chord keeps the order.** -/
theorem IsStripRel.slide (hS : IsStripRel S) (h : (x, y) ∈ S) :
    IsStripRel (slide S n x y) where
  add_mem p hp j := by
    rcases hp with ⟨hp, havoid⟩ | ⟨m, rfl⟩
    · refine .inl ⟨hS.add_mem p hp j, fun m hm => ?_⟩
      have := havoid (j + m) (by push_cast; rw [← add_assoc]; exact hm)
      push_cast at this
      rw [← add_assoc] at this
      exact this
    · exact .inr ⟨m + j, by simp [add_assoc]⟩
  snd_le := by
    rintro p (⟨hp, hpa⟩ | ⟨i, rfl⟩) q (⟨hq, hqa⟩ | ⟨j, rfl⟩) hlt
    · exact hS.snd_le p hp q hq hlt
    · refine hS.snd_le p hp (x + j, y + j) (hS.add_mem _ h j) ?_
      by_contra hle
      dsimp only at hlt hle
      have := hpa (-j) (mem_uIcc.2 (.inr ⟨by push_cast; linarith, by push_cast; linarith⟩))
      push_cast at this
      linarith
    · refine hS.snd_le (x + i, y + i) (hS.add_mem _ h i) q hq ?_
      by_contra hle
      dsimp only at hlt hle
      have := hqa (-i) (mem_uIcc.2 (.inl ⟨by push_cast; linarith, by push_cast; linarith⟩))
      push_cast at this
      linarith
    · dsimp only at hlt ⊢
      linarith
  snd_eq p hp q hq hg he :=
    hS.snd_eq p (mem_of_mem_slide hp hg) q (mem_of_mem_slide hq (he ▸ hg)) hg he
  fst_eq := by
    rintro p (⟨hp, hpa⟩ | ⟨i, rfl⟩) q (⟨hq, hqa⟩ | ⟨j, rfl⟩) hg he
    · exact hS.fst_eq p hp q hq hg he
    · have e := hS.fst_eq p hp _ (hS.add_mem _ h j) hg he
      dsimp only at e he ⊢
      have := hpa (-j) (by rw [e]; push_cast; simp)
      push_cast at this
      linarith
    · have e := hS.fst_eq _ (hS.add_mem _ h i) q hq (by simpa using hg) he
      dsimp only at e he ⊢
      have := hqa (-i) (by rw [← e]; push_cast; simp)
      push_cast at this
      linarith
    · dsimp only at he ⊢
      linarith

end Manifold3.SeifertIsotopy
