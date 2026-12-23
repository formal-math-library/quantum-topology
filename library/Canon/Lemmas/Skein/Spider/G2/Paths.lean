/-
Weight paths of the seven-dimensional module of g2 and their local reductions.
-/
import Canon.Lemmas.Skein.Spider.G2.WeightPaths
import Mathlib.Tactic.FinCases

/-!
# Weight paths and their local reductions

A state is a label of the seven-dimensional module of `g₂`, and paths are the weight paths of
`Skein.G2.Fits`.  Twenty pairs of neighbours reduce to fewer states or to a pair that is lower in
the moment of the path.  These are all the pairs of states of an arc, a fork or an H-shaped piece
that growing webs needs, more than the leading reductions `Skein.G2.reductions`.

## Main definitions

* `Skein.G2Layers.pre`: the reductions of a pair of neighbours.
* `Skein.G2Layers.moment`: the measure that reductions of equal length lower.

## Main results

* `Skein.G2Layers.fits_pre`: reductions keep paths.
* `Skein.G2Layers.exists_pair_before`, `Skein.G2Layers.exists_pair_after`: reductions near a
  given state.
-/

namespace Skein.G2Layers

open G2 (Label wt Fits fits_append)
open QuantumGroup

/-- The reductions of a pair of neighbours: the states that an arc, a fork or an H-shaped piece
turns into the pair. -/
def pre : Label → Label → Option (List Label)
  | 0, 6 => some []
  | 0, 3 => some [0]
  | 0, 4 => some [1]
  | 0, 5 => some [2]
  | 1, 5 => some [3]
  | 1, 6 => some [4]
  | 2, 6 => some [5]
  | 3, 6 => some [6]
  | 0, 2 => some [2, 0]
  | 1, 2 => some [3, 0]
  | 1, 3 => some [4, 0]
  | 1, 4 => some [4, 1]
  | 2, 3 => some [5, 0]
  | 2, 4 => some [5, 1]
  | 2, 5 => some [5, 2]
  | 3, 3 => some [6, 0]
  | 3, 4 => some [6, 1]
  | 3, 5 => some [6, 2]
  | 4, 5 => some [6, 3]
  | 4, 6 => some [6, 4]
  | _, _ => none

/-- A pair reduces to at most two states. -/
theorem length_pre : ∀ {e f : Label} {l : List Label}, pre e f = some l → l.length ≤ 2 := by
  intro e f l h
  fin_cases e <;> fin_cases f <;> simp [pre] at h <;> subst h <;> decide

/-- A reduced pair is a path in the same situations as the pair. -/
theorem fits_pre {e f : Label} {l : List Label} (h : pre e f = some l) {w t : ℤ × ℤ} (hw : 0 ≤ w) :
    Fits w l t ↔ Fits w [e, f] t := by
  obtain ⟨w₁, w₂⟩ := w
  obtain ⟨t₁, t₂⟩ := t
  fin_cases e <;> fin_cases f <;> simp [pre] at h <;> subst h <;>
    simp [Fits, wt, G2Fundamental.weight, Prod.le_def, Prod.ext_iff, Fin.ext_iff] at hw ⊢ <;> omega

/-- Reductions near the highest states. -/
theorem isSome_pre_of_le_one : ∀ {x y : Label}, x ≤ 1 → 2 ≤ y → (pre x y).isSome := by
  decide

/-- Reductions near the lowest states. -/
theorem isSome_pre_of_le_five : ∀ {x y : Label}, x ≤ 4 → 5 ≤ y → (pre x y).isSome := by
  decide

/-- Before a state other than `0` and `1` two neighbours go from one of `0`, `1` to another. -/
theorem exists_pair_before {π : List Label} (hf : Fits 0 π 0) :
    ∀ {u : List Label} {e : Label} {v : List Label}, π = u ++ e :: v → 2 ≤ e →
      ∃ a x y c, π = a ++ x :: y :: c ∧ x ≤ 1 ∧ 2 ≤ y ∧ a.length < u.length := by
  intro u
  induction u using List.reverseRecOn with
  | nil =>
    rintro e v rfl he
    have h₁ := hf.1
    have h₃ := hf.2.1
    fin_cases e <;> simp [wt, G2Fundamental.weight, Prod.le_def] at he h₁ h₃
  | append_singleton u e₀ ih =>
    intro e v hπ he
    by_cases h₀ : e₀ ≤ 1
    · exact ⟨u, e₀, e, v, by simp [hπ], h₀, he, by simp⟩
    · obtain ⟨a, x, y, c, h, hx, hy, hl⟩ := ih (e := e₀) (v := e :: v) (by simp [hπ])
        (by simp only [Fin.le_def, Fin.val_one, Fin.val_two] at h₀ ⊢; omega)
      exact ⟨a, x, y, c, h, hx, hy, by simp; omega⟩

/-- After a state other than `5` and `6` two neighbours go from another to one of `5`, `6`. -/
theorem exists_pair_after {π : List Label} (hf : Fits 0 π 0) :
    ∀ {v : List Label} {u : List Label} {e : Label}, π = u ++ e :: v → e ≤ 4 →
      ∃ a x y c, π = a ++ x :: y :: c ∧ x ≤ 4 ∧ 5 ≤ y ∧ u.length ≤ a.length := by
  intro v
  induction v with
  | nil =>
    rintro u e rfl he
    obtain ⟨⟨w₁, w₂⟩, hu, h₁, h₃, h₂⟩ := fits_append.1 hf
    have hw := hu.nonneg le_rfl
    fin_cases e <;>
      simp [Fits, wt, G2Fundamental.weight, Prod.le_def, Prod.ext_iff] at he h₁ h₂ h₃ hw <;> omega
  | cons f v ih =>
    intro u e hπ he
    by_cases hf' : 5 ≤ f
    · exact ⟨u, e, f, v, by simp [hπ], he, hf', le_rfl⟩
    · obtain ⟨a, x, y, c, h, hx, hy, hl⟩ := ih (u := u ++ [e]) (e := f) (by simp [hπ])
        (by simp only [Fin.le_def] at hf' ⊢; simp at hf' ⊢; omega)
      exact ⟨a, x, y, c, h, hx, hy, by simp at hl; omega⟩

/-- A nonempty returning path has a reduction. -/
theorem exists_pre {π : List Label} (hπ : π ≠ []) (hf : Fits 0 π 0) :
    ∃ a e f c l, π = a ++ e :: f :: c ∧ pre e f = some l := by
  obtain _ | ⟨e, v⟩ := π
  · simp at hπ
  have he : e ≤ 4 := by
    have h₁ := hf.1
    have h₃ := hf.2.1
    fin_cases e <;> simp [wt, G2Fundamental.weight, Prod.le_def] at h₁ h₃ ⊢
  obtain ⟨a, x, y, c, h, hx, hy, -⟩ := exists_pair_after hf (u := []) rfl he
  obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 (isSome_pre_of_le_five hx hy)
  exact ⟨a, x, y, c, l, h, hl⟩

/-- The sum of the numbers of the states of all proper final segments. -/
def moment : List Label → ℕ
  | [] => 0
  | _ :: π => (π.map Fin.val).sum + moment π

/-- Labels in front of two lists with equal sums keep the order of their moments. -/
theorem moment_append_lt {b b' : List Label} (hs : (b.map Fin.val).sum = (b'.map Fin.val).sum)
    (h : moment b < moment b') (a : List Label) : moment (a ++ b) < moment (a ++ b') := by
  induction a with
  | nil => exact h
  | cons e a ih => simp [moment, hs, List.sum_append] at ih ⊢; omega

/-- A reduction to two states lowers the moment. -/
theorem moment_pre_lt {e f : Label} {l : List Label} (h : pre e f = some l) (hl : l.length = 2)
    (a c : List Label) : moment (a ++ l ++ c) < moment (a ++ [e, f] ++ c) := by
  rw [List.append_assoc, List.append_assoc]
  fin_cases e <;> fin_cases f <;> simp [pre] at h <;> subst h <;> simp at hl <;>
    exact moment_append_lt (by simp <;> first | done | omega) (by simp [moment]) a

end Skein.G2Layers
