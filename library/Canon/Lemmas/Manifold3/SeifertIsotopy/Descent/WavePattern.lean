/-
The levels along a straight wave.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.StripLevels
import Mathlib.Algebra.BigOperators.Intervals

/-!
# The levels along a straight wave

A straight wave crosses the strips of the two parts in turn, each at one of two adjacent levels,
the first from a spot at the lower and the last to a spot at the higher. Its rise tells by how
many the higher crossings exceed the lower ones in pairs. Above the mean two higher levels meet
at a common side, so two lower ones do not, and both levels of a part have the higher level of
the other before them; below the mean the lower one.

## Main definitions

* `Manifold3.SeifertIsotopy.IsStripPath`

## Main results

* `Manifold3.SeifertIsotopy.sub_eq_pairs`: the rise of a wave by its pairs.
* `Manifold3.SeifertIsotopy.IsStripPath.exists_pair`
* `Manifold3.SeifertIsotopy.IsStripPath.exists_witnesses`: the middle level.

This file contains lemmas and auxiliary definitions only.
-/
open Finset

namespace Manifold3.SeifertIsotopy

/-- The rise of a wave whose crossings are high where `f`, `g` hold and one lower elsewhere: the
pairs high in both less those low in both, beside the mean. -/
theorem sub_eq_pairs {N : ℕ} (h : ℕ → ℤ) (e j : ℤ) (f g : ℕ → Bool)
    (hf : ∀ i < N, h (2 * i + 1) = h (2 * i) + (bif f i then j else j - 1))
    (hg : ∀ i < N, h (2 * i + 2) = h (2 * i + 1) + (bif g i then e + 1 else e)) :
    h (2 * N) - h 0 = N * (e + j) + (((range N).filter fun i => f i ∧ g i).card : ℤ) -
      ((range N).filter fun i => f i = false ∧ g i = false).card := by
  induction N with
  | zero => simp
  | succ N ih =>
    have ihN := ih (fun i hi => hf i (hi.trans N.lt_succ_self)) fun i hi =>
      hg i (hi.trans N.lt_succ_self)
    have h1 := hf N N.lt_succ_self
    have h2 := hg N N.lt_succ_self
    rw [range_add_one, filter_insert, filter_insert]
    cases hfN : f N <;> cases hgN : g N <;>
      simp [hfN, hgN, card_insert_of_notMem, show 2 * (N + 1) = 2 * N + 2 by ring] at h1 h2 ⊢ <;>
      linarith

/-- A path of chords through `2 * N` strips in turn of `S` and of `T`, from a spot to a spot,
and between them through gaps. -/
structure IsStripPath (S T : Set (ℝ × ℝ)) (N : ℕ) (y : ℕ → ℝ) : Prop where
  /-- The chords in the strips of `S`. -/
  even_mem : ∀ i < N, (y (2 * i), y (2 * i + 1)) ∈ S
  /-- The chords in the strips of `T`. -/
  odd_mem : ∀ i < N, (y (2 * i + 1), y (2 * i + 2)) ∈ T
  /-- Between the ends it is in gaps. -/
  isGap : ∀ j, 0 < j → j < 2 * N → IsGap (y j)
  /-- It starts at a spot. -/
  not_isGap_zero : ¬IsGap (y 0)
  /-- It ends at a spot. -/
  not_isGap_last : ¬IsGap (y (2 * N))

namespace IsStripPath

variable {S T : Set (ℝ × ℝ)} {N : ℕ} {y : ℕ → ℝ} {s t : ℤ}

/-- The path run backwards through the mirrored strips. -/
theorem reverse (h : IsStripPath S T N y) :
    IsStripPath (Prod.swap ⁻¹' T) (Prod.swap ⁻¹' S) N fun j => y (2 * N - j) where
  even_mem i hi := by
    show (y (2 * N - (2 * i + 1)), y (2 * N - 2 * i)) ∈ T
    have := h.odd_mem (N - 1 - i) (by omega)
    rwa [show 2 * (N - 1 - i) + 1 = 2 * N - (2 * i + 1) by omega,
      show 2 * (N - 1 - i) + 2 = 2 * N - 2 * i by omega] at this
  odd_mem i hi := by
    show (y (2 * N - (2 * i + 2)), y (2 * N - (2 * i + 1))) ∈ S
    have := h.even_mem (N - 1 - i) (by omega)
    rwa [show 2 * (N - 1 - i) = 2 * N - (2 * i + 2) by omega,
      show 2 * N - (2 * i + 2) + 1 = 2 * N - (2 * i + 1) by omega] at this
  isGap j h0 h1 := h.isGap _ (by omega) (by omega)
  not_isGap_zero := by simpa using h.not_isGap_last
  not_isGap_last := by simpa using h.not_isGap_zero

/-- A step across the first strips has one of their two levels, the first the lower one. -/
theorem step_even (h : IsStripPath S T N y) (hS : IsStripRel S) (hs : HasLevel S s)
    (hs' : HasLevel S (s + 1)) {i : ℕ} (hi : i < N) :
    (⌊y (2 * i + 1)⌋ = ⌊y (2 * i)⌋ + s ∨ ⌊y (2 * i + 1)⌋ = ⌊y (2 * i)⌋ + (s + 1)) ∧
      (i = 0 → ⌊y (2 * i + 1)⌋ = ⌊y (2 * i)⌋ + s) := by
  rcases hS.cases_of_levels hs hs' (h.even_mem i hi) with ⟨g, -, e⟩ | ⟨-, -, e⟩ | ⟨g, -, e⟩ <;>
    simp only at e ⊢
  · exact ⟨e.imp_right fun e => by omega, fun h0 => absurd (by simpa [h0] using g) h.not_isGap_zero⟩
  · exact ⟨.inl e, fun _ => e⟩
  · exact ⟨.inr (by omega), fun h0 => absurd (by simpa [h0] using g) h.not_isGap_zero⟩

/-- A step across the second strips has one of their two levels, the last the higher one. -/
theorem step_odd (h : IsStripPath S T N y) (hT : IsStripRel T) (ht : HasLevel T t)
    (ht' : HasLevel T (t + 1)) {i : ℕ} (hi : i < N) :
    (⌊y (2 * i + 2)⌋ = ⌊y (2 * i + 1)⌋ + t ∨ ⌊y (2 * i + 2)⌋ = ⌊y (2 * i + 1)⌋ + (t + 1)) ∧
      (i + 1 = N → ⌊y (2 * i + 2)⌋ = ⌊y (2 * i + 1)⌋ + (t + 1)) := by
  have hlast : i + 1 = N → ¬IsGap (y (2 * i + 2)) := fun e => by
    rw [show 2 * i + 2 = 2 * N by omega]
    exact h.not_isGap_last
  rcases hT.cases_of_levels ht ht' (h.odd_mem i hi) with ⟨-, g, e⟩ | ⟨-, g, e⟩ | ⟨-, -, e⟩ <;>
    simp only at e ⊢
  · exact ⟨e.imp_right fun e => by omega, fun hN => absurd g (hlast hN)⟩
  · exact ⟨.inl e, fun hN => absurd g (hlast hN)⟩
  · exact ⟨.inr (by omega), fun _ => by omega⟩

/-- **A rise off the mean has a pair**: above it two higher levels, the second strip first, and
below it two lower ones. -/
theorem exists_pair (h : IsStripPath S T N y) (hN : 0 < N) (hS : IsStripRel S) (hs : HasLevel S s)
    (hs' : HasLevel S (s + 1)) (hT : IsStripRel T) (ht : HasLevel T t) (ht' : HasLevel T (t + 1)) :
    (⌊y 0⌋ + N * (s + t + 1) < ⌊y (2 * N)⌋ → ∃ i, i + 1 < N ∧
        ⌊y (2 * i + 2)⌋ = ⌊y (2 * i + 1)⌋ + (t + 1) ∧
        ⌊y (2 * i + 3)⌋ = ⌊y (2 * i + 2)⌋ + (s + 1)) ∧
      (⌊y (2 * N)⌋ < ⌊y 0⌋ + N * (s + t + 1) → ∃ i, i + 1 < N ∧
        ⌊y (2 * i + 2)⌋ = ⌊y (2 * i + 1)⌋ + t ∧ ⌊y (2 * i + 3)⌋ = ⌊y (2 * i + 2)⌋ + s) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  set f : ℕ → Bool := fun i => decide (⌊y (2 * i + 2)⌋ = ⌊y (2 * i + 1)⌋ + (t + 1))
  set g : ℕ → Bool := fun i => decide (⌊y (2 * i + 3)⌋ = ⌊y (2 * i + 2)⌋ + (s + 1))
  have hf : ∀ i < n, f i = false → ⌊y (2 * i + 2)⌋ = ⌊y (2 * i + 1)⌋ + t := fun i hi e =>
    (h.step_odd hT ht ht' (show i < n + 1 by omega)).1.resolve_right (by simpa [f] using e)
  have hg : ∀ i < n, g i = false → ⌊y (2 * i + 3)⌋ = ⌊y (2 * i + 2)⌋ + s := fun i hi e =>
    (h.step_even hS hs hs' (show i + 1 < n + 1 by omega)).1.resolve_right (by
      simpa [g, mul_add] using e)
  have key := sub_eq_pairs (N := n) (fun j => ⌊y (j + 1)⌋) s (t + 1) f g
    (fun i hi => by
      cases hfi : f i
      · simp [hf i hi hfi]
      · simpa [f] using hfi)
    (fun i hi => by
      cases hgi : g i
      · simp [hg i hi hgi]
      · simpa [g] using hgi)
  have h0 := (h.step_even hS hs hs' (show 0 < n + 1 by omega)).2 rfl
  have h1 := (h.step_odd hT ht ht' (show n < n + 1 by omega)).2 rfl
  simp only [mul_zero, zero_add] at h0 key
  rw [show 2 * n + 2 = 2 * (n + 1) by ring] at h1
  push_cast
  constructor
  · intro hlt
    obtain ⟨i, hi⟩ := card_pos.1 (show 0 < ((range n).filter fun i => f i ∧ g i).card by nlinarith)
    simp only [mem_filter, mem_range, f, g, decide_eq_true_eq] at hi
    exact ⟨i, by omega, hi.2⟩
  · intro hlt
    obtain ⟨i, hi⟩ := card_pos.1
      (show 0 < ((range n).filter fun i => f i = false ∧ g i = false).card by nlinarith)
    simp only [mem_filter, mem_range] at hi
    exact ⟨i, by omega, hf i hi.1 hi.2.1, hg i hi.1 hi.2.2⟩

/-- **Above the mean two lower levels do not meet**, in that order. -/
theorem false_of_low_low (h : IsStripPath S T N y) (hN : 0 < N) (hS : IsStripRel S)
    (hs : HasLevel S s) (hs' : HasLevel S (s + 1)) (hT : IsStripRel T) (ht : HasLevel T t)
    (ht' : HasLevel T (t + 1)) (hrise : ⌊y 0⌋ + N * (s + t + 1) < ⌊y (2 * N)⌋) {x' y' z' : ℝ}
    (h₁ : (x', y') ∈ T) (h₂ : (y', z') ∈ S) (hx : ⌊y'⌋ = ⌊x'⌋ + t) (hz : ⌊z'⌋ = ⌊y'⌋ + s) :
    False := by
  obtain ⟨i, hi, e₁, e₂⟩ := (h.exists_pair hN hS hs hs' hT ht ht').1 hrise
  exact hT.false_of_high_high_of_low_low hS (h.odd_mem i (by omega))
    (h.even_mem (i + 1) (by omega)) h₁ h₂ (h.isGap _ (by omega) (by omega))
    (show ⌊y'⌋ - ⌊x'⌋ < ⌊y (2 * i + 2)⌋ - ⌊y (2 * i + 1)⌋ by omega)
    (show ⌊z'⌋ - ⌊y'⌋ < ⌊y (2 * (i + 1) + 1)⌋ - ⌊y (2 * (i + 1))⌋ by
      rw [show 2 * (i + 1) + 1 = 2 * i + 3 by ring, show 2 * (i + 1) = 2 * i + 2 by ring]
      omega)

/-- **Below the mean two higher levels do not meet**, in that order. -/
theorem false_of_high_high (h : IsStripPath S T N y) (hN : 0 < N) (hS : IsStripRel S)
    (hs : HasLevel S s) (hs' : HasLevel S (s + 1)) (hT : IsStripRel T) (ht : HasLevel T t)
    (ht' : HasLevel T (t + 1)) (hrise : ⌊y (2 * N)⌋ < ⌊y 0⌋ + N * (s + t + 1)) {x' y' z' : ℝ}
    (h₁ : (x', y') ∈ T) (h₂ : (y', z') ∈ S) (hy : IsGap y') (hx : ⌊y'⌋ = ⌊x'⌋ + (t + 1))
    (hz : ⌊z'⌋ = ⌊y'⌋ + (s + 1)) : False := by
  obtain ⟨i, hi, e₁, e₂⟩ := (h.exists_pair hN hS hs hs' hT ht ht').2 hrise
  exact hT.false_of_high_high_of_low_low hS h₁ h₂ (h.odd_mem i (by omega))
    (h.even_mem (i + 1) (by omega)) hy
    (show ⌊y (2 * i + 2)⌋ - ⌊y (2 * i + 1)⌋ < ⌊y'⌋ - ⌊x'⌋ by omega)
    (show ⌊y (2 * (i + 1) + 1)⌋ - ⌊y (2 * (i + 1))⌋ < ⌊z'⌋ - ⌊y'⌋ by
      rw [show 2 * (i + 1) + 1 = 2 * i + 3 by ring, show 2 * (i + 1) = 2 * i + 2 by ring]
      omega)

/-- **The middle level.** Where both levels of `S` occur between the ends, both have before them
the only level `l` of `T`, or of two the higher one above the mean, the lower one below. -/
theorem exists_witnesses (h : IsStripPath S T N y) (hS : IsStripRel S) (hT : IsStripRel T)
    (hlow : ∃ i, i + 1 < N ∧ ⌊y (2 * i + 3)⌋ = ⌊y (2 * i + 2)⌋ + s)
    (hhigh : ∃ i, i + 1 < N ∧ ⌊y (2 * i + 3)⌋ = ⌊y (2 * i + 2)⌋ + (s + 1)) {l : ℤ}
    (hl : (∀ p ∈ T, IsGap p.1 → IsGap p.2 → ⌊p.2⌋ = ⌊p.1⌋ + l) ∨
      HasLevel T t ∧ HasLevel T (t + 1) ∧
        (l = t + 1 ∧ ⌊y 0⌋ + N * (s + t + 1) < ⌊y (2 * N)⌋ ∨
          l = t ∧ ⌊y (2 * N)⌋ < ⌊y 0⌋ + N * (s + t + 1))) :
    (∃ a b c, (a, b) ∈ T ∧ (b, c) ∈ S ∧ IsGap a ∧ IsGap b ∧ IsGap c ∧ ⌊b⌋ = ⌊a⌋ + l ∧
        ⌊c⌋ = ⌊b⌋ + s) ∧
      ∃ a b c, (a, b) ∈ T ∧ (b, c) ∈ S ∧ IsGap a ∧ IsGap b ∧ IsGap c ∧ ⌊b⌋ = ⌊a⌋ + l ∧
        ⌊c⌋ = ⌊b⌋ + (s + 1) := by
  have hgaps : ∀ i, i + 1 < N → (y (2 * i + 1), y (2 * i + 2)) ∈ T ∧
      (y (2 * i + 2), y (2 * i + 3)) ∈ S ∧
      IsGap (y (2 * i + 1)) ∧ IsGap (y (2 * i + 2)) ∧ IsGap (y (2 * i + 3)) := fun i hi =>
    ⟨h.odd_mem i (by omega), by simpa [mul_add] using h.even_mem (i + 1) hi,
      h.isGap _ (by omega) (by omega), h.isGap _ (by omega) (by omega),
      h.isGap _ (by omega) (by omega)⟩
  obtain ⟨i₀, hi₀, e₀⟩ := hlow
  obtain ⟨i₁, hi₁, e₁⟩ := hhigh
  suffices H : (∃ i, i + 1 < N ∧ ⌊y (2 * i + 2)⌋ = ⌊y (2 * i + 1)⌋ + l ∧
      ⌊y (2 * i + 3)⌋ = ⌊y (2 * i + 2)⌋ + s) ∧ ∃ i, i + 1 < N ∧
      ⌊y (2 * i + 2)⌋ = ⌊y (2 * i + 1)⌋ + l ∧
      ⌊y (2 * i + 3)⌋ = ⌊y (2 * i + 2)⌋ + (s + 1) by
    obtain ⟨⟨i, hi, e, e'⟩, j, hj, f, f'⟩ := H
    obtain ⟨a1, a2, a3, a4, a5⟩ := hgaps i hi
    obtain ⟨b1, b2, b3, b4, b5⟩ := hgaps j hj
    exact ⟨⟨_, _, _, a1, a2, a3, a4, a5, e, e'⟩, _, _, _, b1, b2, b3, b4, b5, f, f'⟩
  rcases hl with hone | ⟨ht, ht', hl⟩
  · obtain ⟨a1, -, a3, a4, -⟩ := hgaps i₀ hi₀
    obtain ⟨b1, -, b3, b4, -⟩ := hgaps i₁ hi₁
    exact ⟨⟨i₀, hi₀, hone _ a1 a3 a4, e₀⟩, i₁, hi₁, hone _ b1 b3 b4, e₁⟩
  have hN : 0 < N := by omega
  have hs : HasLevel S s := ⟨_, (hgaps i₀ hi₀).2.1, (hgaps i₀ hi₀).2.2.2.1, (hgaps i₀ hi₀).2.2.2.2, e₀⟩
  have hs' : HasLevel S (s + 1) :=
    ⟨_, (hgaps i₁ hi₁).2.1, (hgaps i₁ hi₁).2.2.2.1, (hgaps i₁ hi₁).2.2.2.2, e₁⟩
  rcases hl with ⟨rfl, hr⟩ | ⟨rfl, hr⟩
  · refine ⟨⟨i₀, hi₀, (h.step_odd hT ht ht' (show i₀ < N by omega)).1.resolve_left fun e => ?_,
      e₀⟩, (h.exists_pair hN hS hs hs' hT ht ht').1 hr⟩
    obtain ⟨a1, a2, -⟩ := hgaps i₀ hi₀
    exact h.false_of_low_low hN hS hs hs' hT ht ht' hr a1 a2 e e₀
  · refine ⟨(h.exists_pair hN hS hs hs' hT ht ht').2 hr,
      i₁, hi₁, (h.step_odd hT ht ht' (show i₁ < N by omega)).1.resolve_right fun e => ?_, e₁⟩
    obtain ⟨a1, a2, -, a4, -⟩ := hgaps i₁ hi₁
    exact h.false_of_high_high hN hS hs hs' hT ht ht' hr a1 a2 a4 e e₁

end IsStripPath

end Manifold3.SeifertIsotopy
